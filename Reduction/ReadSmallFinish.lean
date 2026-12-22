import Reduction.ReadSmall
import Reduction.Fixing
import Reduction.Exposure

/-!
# Small support in an arbitrary permutation group

We keep the original three-letter law and enlarge its support as necessary.
The potential m^20 R pays for the factor eight in a step with support ratio
at most 9/10. The terminal step permits a transposition as input. Only the
final decomposition into three-cycles uses that its target is even.
-/

noncomputable section
open Real Vtlean.NonVN Equiv Equiv.Perm
namespace Babai.Alt.Reading

private lemma shrink_twenty {m t : ℕ} (h : 10*t ≤ 9*m) :
    8 * (t : ℝ)^20 ≤ (m : ℝ)^20 := by
  have h' : 10*(t : ℝ) ≤ 9*(m : ℝ) := by exact_mod_cast h
  have hbound : (t : ℝ) ≤ 9/10*(m : ℝ) := by linarith only [h']
  have p := pow_le_pow_left₀ (Nat.cast_nonneg t) hbound 20
  rw [mul_pow] at p
  linarith only [p, pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 20]

variable {n k : ℕ} {S : Finset (Perm (Fin n))} {r s : ℝ} {w : Perm (Fin n)}

/-- At the original radius r, a word of support m yields a three-cycle
within m^20 r. Neither the word nor the relabellings must be even. -/
theorem small_cycle (hn : 10000 ≤ n) (hr : 0 ≤ r)
    (μ : Law (ball S r)) (mix : μ.Mixes (Tuples n 3) (precision n 3))
    (hw : w ∈ ball S r) (hne : w ≠ 1) (hs : 4*w.support.card ≤ n) :
    ∃ u ∈ ball S ((w.support.card : ℝ)^20*r), u.support.card = 3 := by
  suffices aux : ∀ v : Perm (Fin n), ∀ R : ℝ, r ≤ R → v ∈ ball S R → v ≠ 1 →
      4*v.support.card ≤ n →
      ∃ u ∈ ball S ((v.support.card : ℝ)^20*R), u.support.card = 3 from
    aux w r le_rfl hw hne hs
  intro v
  induction v using WellFounded.induction
      (measure (fun v : Perm (Fin n) => v.support.card)).wf with
  | h v ih =>
    intro R up hv ne size
    have hR := hr.trans up
    have h2 := two_le_card_support_of_ne_one (f:=v) ne
    obtain ⟨u,hu,h⟩ := small_step hn hR (μ.enlarge (ball_mono up))
      (mix.enlarge (ball_mono up)) hv ne size
    rcases h with h3 | ⟨u_ne,shrink⟩
    · have base : (8 : ℝ) ≤ (v.support.card : ℝ)^20 :=
        (show (8 : ℝ) ≤ 2^20 by norm_num).trans
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by exact_mod_cast h2) _)
      exact ⟨u,ball_mono (mul_le_mul_of_nonneg_right base hR) hu,h3⟩
    have lt : u.support.card < v.support.card := by omega
    obtain ⟨z,hz,h3⟩ := ih u lt (8*R) (by linarith) hu u_ne (by omega)
    refine ⟨z,ball_mono ?_ hz,h3⟩
    linarith only [mul_le_mul_of_nonneg_right (shrink_twenty shrink) hR]

private lemma short_cycle_form (hw : w.support.card = 3) :
    ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ w = swap x y * swap y z := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < w.support.card by omega)
  have ht := card_support_eq_three_iff.mp hw
  have hn := ht.nodup_iff_mem_support.mpr hx
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at hn
  exact ⟨x,_,_,hn.1.1,hn.1.2,hn.2,ht.eq_swap_mul_swap_iff_mem_support.mpr hx⟩

private lemma relabel_cycle (hn : 2 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (μ : Law (ball S r)) (mix : μ.Mixes (Tuples n 3) (precision n 3))
    (hw : w ∈ ball S s) (hc : w.support.card = 3)
    (v : A n) (hv : (moved v).card = 3) : v.val ∈ ball S (s + 2*r) := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := short_cycle_form hc
  obtain ⟨x,y,z,hxy,hxz,hyz,he'⟩ := cycle_form hv
  obtain ⟨u,hu,e⟩ := mix.transport (precision_lt (by decide) hn)
    (triple a b c hab hac hbc) (triple x y z hxy hxz hyz)
  have ha : u a = x := congrArg (fun p : Tuples n 3 => p 0) e
  have hb : u b = y := congrArg (fun p : Tuples n 3 => p 1) e
  have hc' : u c = z := congrArg (fun p : Tuples n 3 => p 2) e
  have h : v.val = u*w*u⁻¹ := by
    rw [he,he',←mul_assoc,mul_swap_eq_swap_mul u,ha,hb,
      mul_assoc (swap x y),mul_swap_eq_swap_mul u,hb,hc']
    group
  rw [h,show s+2*r=r+s+r by ring]
  exact mem_ball_mul (add_nonneg hr hs) hr (mem_ball_mul hr hs hu hw) (mem_ball_inv hu)

/-- Peeling off one three-cycle lowers support. Membership throughout
is in the ambient permutation ball, even for an odd generator. -/
private lemma even_product (hr : 0 ≤ r)
    (cycles : ∀ a : A n, (moved a).card = 3 → a.val ∈ ball S r)
    (v : A n) : v.val ∈ ball S ((moved v).card * r) := by
  induction v using WellFounded.induction (measure (fun v : A n => (moved v).card)).wf with
  | h v ih =>
    by_cases hv : v = 1
    · rw [hv]; exact one_ball _ _
    obtain ⟨a,ha,hs⟩ := peel_cycle hv
    have hsm : ((moved (a⁻¹*v)).card:ℝ)+1 ≤ (moved v).card := by exact_mod_cast hs
    have hle : r + (moved (a⁻¹*v)).card * r ≤ (moved v).card * r := by
      linarith only [mul_le_mul_of_nonneg_right hsm hr]
    have hmem := ball_mono hle (mem_ball_mul hr (by positivity) (cycles _ ha) (ih (a⁻¹*v) hs))
    have e : a.val * (a⁻¹*v).val = v.val :=
      congrArg (fun g : A n => g.val) (mul_inv_cancel_left a v)
    rwa [e] at hmem

/-- Lemma 2.2 as containment, for any finite set of permutations.
No generation or transitivity assumption beyond the three-letter law. -/
theorem small_finish (hn : 10000 ≤ n) (hr : 0 ≤ r)
    (μ : Law (ball S r)) (mix : μ.Mixes (Tuples n 3) (precision n 3))
    (hw : w ∈ ball S r) (hne : w ≠ 1) (hs : 4*w.support.card ≤ n) :
    ∀ v : A n, v.val ∈ ball S ((n:ℝ)^21*r) := by
  obtain ⟨u,hu,h3⟩ := small_cycle hn hr μ mix hw hne hs
  have all := relabel_cycle (by omega : 2 ≤ n) hr (by positivity) μ mix hu h3
  have h2 := two_le_card_support_of_ne_one (f:=w) hne
  have h1 : 1 ≤ (w.support.card:ℝ) := Nat.one_le_cast.mpr (by omega)
  have cost : (w.support.card:ℝ)^20 + 2 ≤ (n:ℝ)^20 := by
    have p := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 4*w.support.card)
      (by exact_mod_cast hs : 4*(w.support.card:ℝ) ≤ n) 20
    rw [mul_pow] at p
    linarith only [p,one_le_pow₀ (n:=20) h1]
  have len : (w.support.card:ℝ)^20*r + 2*r ≤ (n:ℝ)^20*r := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right cost hr
  intro v
  refine ball_mono ?_ (even_product (by positivity) all v)
  calc
    _ ≤ (n:ℝ)*((n:ℝ)^20*r) :=
      mul_le_mul (Nat.cast_le.mpr (support_bound v)) len (by positivity) (by positivity)
    _ = _ := by ring

/-- The same uniform law works exactly at every level with two letters left. -/
theorem small_finish_law (hn : 10000 ≤ n) (hr : 0 ≤ r)
    (μ : Law (ball S r)) (mix : μ.Mixes (Tuples n 3) (precision n 3))
    (hw : w ∈ ball S r) (hne : w ≠ 1) (hs : 4*w.support.card ≤ n) :
    ∃ ν : Law (ball S ((n:ℝ)^21*r)), ∀ k, k+2 ≤ n → ν.Mixes (Tuples n k) 0 := by
  have cover := small_finish hn hr μ mix hw hne hs
  let ν := (Law.uniform (Finset.univ_nonempty : (Finset.univ : Finset (A n)).Nonempty)).push
    (fun g : A n => g.val) (fun g _ => cover g)
  refine ⟨ν,?_⟩
  intro k hk f _ x
  have tr := transitive hk
  change |unif (fun g : A n => f (g • x)) - unif f| ≤ 0 * unif f
  erw [@unif_orbit (A n) (Tuples n k) _ _ _ _ tr f x,sub_self,abs_zero,zero_mul]


/-- Passing to the image of a marking commutes with taking its word ball. -/
private lemma ball_image_word {G K : Type*} [Group G] [Group K] {T : Finset G}
    (φ : G →* K) (hr : 0 ≤ r) {z : K} :
    z ∈ ball (markImage φ T) r ↔ ∃ x ∈ ball T r, φ x = z := by
  constructor
  · intro hz
    obtain ⟨l,hletters,len,rfl⟩ := (mem_ball_iff hr).mp hz
    suffices lift : ∃ x ∈ ball T (l.length:ℝ), φ x = l.prod by
      obtain ⟨x,hx,e⟩ := lift
      exact ⟨x,ball_mono len hx,e⟩
    clear len hz
    induction l with
    | nil => exact ⟨1,one_ball _ _,map_one φ⟩
    | cons g l ih =>
      rw [List.forall_mem_cons] at hletters
      obtain ⟨a,ha,ea⟩ : ∃ a ∈ ball T 1, φ a = g := by
        rcases hletters.1 with hg | hg
        · obtain ⟨a,ha,e⟩ := (mem_markImage φ g).mp hg
          exact ⟨a,subset_ball le_rfl ha,e⟩
        obtain ⟨a,ha,e⟩ := (mem_markImage φ g⁻¹).mp hg
        exact ⟨a⁻¹,mem_ball_inv (subset_ball le_rfl ha),by rw [map_inv,e,inv_inv]⟩
      obtain ⟨x,hx,ex⟩ := ih hletters.2
      rw [List.length_cons,Nat.cast_succ,add_comm]
      exact ⟨a*x,mem_ball_mul zero_le_one (Nat.cast_nonneg _) ha hx,
        by rw [map_mul,ea,ex,List.prod_cons]⟩
  · rintro ⟨x,hx,rfl⟩
    have h := Vtlean.NonVN.transport (S:=T) (T:=markImage φ T) φ
      (r:=1) zero_le_one hr (fun a ha =>
        subset_ball le_rfl ((mem_markImage φ _).mpr ⟨a,ha,rfl⟩)) hx
    rwa [one_mul] at h

/-- The generators of the subgroup need not be even. Each even permutation
lifts to a word of the stated length in those generators. -/
theorem small_subgroup {H : Subgroup (Perm (Fin n))} {T : Finset H} {u : H}
    (hn : 10000 ≤ n) (hr : 0 ≤ r)
    (μ : Law (ball T r)) (mix : μ.Mixes (Tuples n 3) (precision n 3))
    (hu : u ∈ ball T r) (hne : u ≠ 1) (hs : 4*u.val.support.card ≤ n) :
    ∀ v : A n, ∃ x ∈ ball T ((n:ℝ)^21*r), x.val = v.val := by
  have embed (x : H) (hx : x ∈ ball T r) : x.val ∈ ball (markImage H.subtype T) r :=
    (ball_image_word H.subtype hr).mpr ⟨x,hx,rfl⟩
  let ν := μ.push H.subtype embed
  have mix' : ν.Mixes (Tuples n 3) (precision n 3) := fun f hf x => mix f hf x
  have cover := small_finish hn hr ν mix' (embed u hu) (fun h => hne (Subtype.ext h)) hs
  intro v
  exact (ball_image_word H.subtype (by positivity : 0 ≤ (n:ℝ)^21*r)).mp (cover v)

/-- Choose a short lift of every even permutation and push forward the
uniform distribution. The same distribution works for all the levels. -/
theorem small_subgroup_law {H : Subgroup (Perm (Fin n))} {T : Finset H} {u : H}
    (hn : 10000 ≤ n) (hr : 0 ≤ r)
    (μ : Law (ball T r)) (mix : μ.Mixes (Tuples n 3) (precision n 3))
    (hu : u ∈ ball T r) (hne : u ≠ 1) (hs : 4*u.val.support.card ≤ n) :
    ∃ ν : Law (ball T ((n:ℝ)^21*r)), ∀ k, k+2 ≤ n → ν.Mixes (Tuples n k) 0 := by
  choose lift mem eq using small_subgroup hn hr μ mix hu hne hs
  let ν := (Law.uniform (Finset.univ_nonempty : (Finset.univ : Finset (A n)).Nonempty)).push
    lift (fun g _ => mem g)
  refine ⟨ν,?_⟩
  intro k hk f _ x
  have tr := transitive hk
  change |unif (fun g : A n => f ((lift g).val • x)) - unif f| ≤ 0 * unif f
  have e : (fun g : A n => f ((lift g).val • x)) = (fun g : A n => f (g • x)) := by
    funext g
    exact congrArg (fun q : Perm (Fin n) => f (q • x)) (eq g)
  erw [e,@unif_orbit (A n) (Tuples n k) _ _ _ _ tr f x,sub_self,abs_zero,zero_mul]

/-- The opening induction may use this without a closure hypothesis. -/
theorem small_level {T : Finset (A n)} {u : A n}
    (hn : 10000 ≤ n) (hr : 0 ≤ r) (lev : Level T r 3)
    (hu : u ∈ ball T r) (hne : u ≠ 1) (hs : 4*(moved u).card ≤ n)
    (hk : k+2 ≤ n) : Level T ((n:ℝ)^21*r) k := by
  obtain ⟨_,μ,mix⟩ := lev
  obtain ⟨ν,hν⟩ := small_subgroup_law hn hr μ mix hu hne hs
  exact ⟨hk,ν,(hν k hk).weaken (by unfold precision; positivity)⟩

/-- A diameter conclusion is separate and here is stated for generators
of A n. In a general subgroup the useful conclusion is containment. -/
theorem small_alt_diameter {T : Finset (A n)} {u : A n}
    (hn : 10000 ≤ n) (hr : 0 ≤ r) (lev : Level T r 3)
    (gen : Subgroup.closure (T : Set (A n)) = ⊤)
    (hu : u ∈ ball T r) (hne : u ≠ 1) (hs : 4*(moved u).card ≤ n) :
    diam T ≤ (n:ℝ)^21*r := by
  let := simple (n:=n) (by omega)
  obtain ⟨_,μ,mix⟩ := lev
  have cover := small_subgroup hn hr μ mix hu hne hs
  apply (Vtlean.FiniteSimple.diam_le_iff gen (by positivity : 0 ≤ (n:ℝ)^21*r)).mpr
  intro v
  obtain ⟨x,hx,e⟩ := cover v
  exact (Subtype.ext e : x = v) ▸ hx

#print axioms small_finish
#print axioms small_finish_law
#print axioms small_subgroup
#print axioms small_subgroup_law
#print axioms small_level
#print axioms small_alt_diameter

end Babai.Alt.Reading
end
