import EdgeSetup

/-!
Pack the partially decoded records at the success probability supplied
by the decoder. The counting argument follows Improved.Lucky and
Faster.Commute, with the telescope from TrimFlexList.
-/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code Diameter250.XIII
namespace Diameter250.Faster.Independent.EdgeList
open EdgeSetup

section
open Finset
variable {n : ℕ} {G I H : Type*} {B : Finset G} {μ : Babai.Law B}

private lemma charge_pos (hn : Room n) : 0 < charge n := rpow_pos_of_pos hn.pos _

private lemma edge_gain (hn : Room n) {l : ℕ} (h : n ≤ 100000000*l) :
    (n:ℝ)^(902/1000:ℝ)+1 ≤ (l:ℝ)*(charge n)⁻¹ := by
  have hp := hn.pos
  have h1 : 1 ≤ (n:ℝ)^(902/1000:ℝ) := one_le_rpow hn.one.le (by norm_num)
  have hb : 200000000 ≤ log (n:ℝ)^10 := le_trans (by linarith only [hn.long])
    (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide))
  have a : (n:ℝ) ≤ 100000000*l := by exact_mod_cast h
  rw [←div_eq_mul_inv,le_div_iff₀ (charge_pos hn)]
  apply (mul_le_mul_of_nonneg_right (show (n:ℝ)^(902/1000:ℝ)+1 ≤
    2*(n:ℝ)^(902/1000:ℝ) by linarith only [h1]) (charge_pos hn).le).trans
  unfold charge
  rw [mul_assoc,←rpow_add hp]
  have b := (mul_le_mul_of_nonneg_right hb (rpow_pos_of_pos hp
    (902/1000+975/10000)).le).trans ((hn.power (y:=1) (by norm_num)).trans (rpow_one _).le)
  linarith only [a,b]

theorem list_code (hn : Room n) (T : Finset I) (D : Finset H) (X : Finset (Fin n))
    (hx : n ≤ 100000000*X.card) (E : G → I → H) (P : I → Fin n → G → Prop)
    (hp : ∀ t ∈ T, ∀ i ∈ X, (charge n)⁻¹ ≤ μ.prob (P t i))
    (hm : ∀ g ∈ B, ∀ t ∈ T, E g t ∈ D)
    (hi : ∀ g ∈ B, ∀ t ∈ T, ∀ u ∈ T, E g t = E g u → t ≠ u →
      ∑ i, bit (P t i g ∧ P u i g) ≤ (n:ℝ)^(804/1000:ℝ)) :
    T.card ≤ n^2*D.card := by
  classical
  let c := (n:ℝ)^(902/1000:ℝ)
  have a : (n:ℝ)*(n:ℝ)^(804/1000:ℝ) ≤ c^2 := by
    unfold c
    rw [←rpow_mul_natCast hn.pos.le,mul_comm,←rpow_add_one hn.pos.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  let A (t : I) (g : G) := ∑ i, bit (P t i g)
  have low (t : I) (ht : t ∈ T) : c+1 ≤ μ.mean (A t) := by
    apply (edge_gain hn hx).trans
    unfold A
    rw [μ.linear_sum univ (fun i g => bit (P t i g))]
    change _ ≤ ∑ i, μ.prob (P t i)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ X)
      (fun i _ _ => μ.prob_nonneg (P t i)))
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (hp t ht)
  have up : μ.mean (fun g => ∑ t ∈ T, A t g) ≤ T.card*c + D.card*(n:ℝ)^2 := by
    apply μ.cap
    intro g hg
    exact pack_records (P:=fun t i => P t i g) (E g) (hm g hg)
      (by positivity) (one_le_rpow hn.one.le (by norm_num)) a (hi g hg)
  rw [μ.linear_sum T A] at up
  have v := (sum_le_sum low).trans up
  rw [sum_const,nsmul_eq_mul] at v
  exact_mod_cast (show (T.card:ℝ) ≤ (n:ℝ)^2*D.card by linarith only [v])

end

section
open Finset Equiv Equiv.Perm Classical
variable {n N m k q : ℕ} {w : A n} {S B : Finset (A n)}
    {μ : Babai.Law B} {r s t R : ℝ}

/-- A uniform reading estimate on a positive proportion of the letters. -/
def Certificate (μ : Babai.Law B) (w : A n) (m : ℕ) : Prop :=
  ∃ k M q : ℕ, n ≤ 100000000*(goodLetters w k).card ∧
    ∀ {U : Finset (A n)} {a b u : A n} {x : Fin n},
      (∀ d ∈ U, d*w = w*d) → a ∈ U → b ∈ U → (fixed u).card = m →
      k ≤ period w x → (charge n)⁻¹ ≤
        (μ.independent μ).prob (fun p => Readable U w M k q a b u p x)

private lemma record_bound {a b u W V : A n}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hR : 12*s + 2*t + 4*r ≤ R)
    (ha : a ∈ ball S (6*s)) (hb : b ∈ ball S (6*s))
    (hu : u ∈ ball S (r+2*t)) (hW : W ∈ ball S r) (hV : V ∈ ball S r) :
    word a b u W V ∈ ball S R := by
  refine ball_mono hR ?_
  rw [show 12*s + 2*t + 4*r = 6*s + (r+6*s) + (r+2*t+2*r) by ring]
  exact mem_ball_mul (by positivity) (by positivity)
    (mem_ball_mul (by positivity) (by positivity) ha (mem_ball_mul hr (by positivity) hV hb))
    (conjugate_length (by positivity) hr hu hW)

private lemma decode_card {U F : Finset (A n)}
    (hn : Room n) (ch : Certificate μ w m) (hB : B ⊆ ball S r)
    (hiso : Tight S (12*s)) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hR : 12*s + 2*t + 4*r ≤ R)
    (hU : U ⊆ ball S (6*s)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (r+2*t)) (hf : ∀ u ∈ F, (fixed u).card = m) :
    U.card * (U.card * F.card) ≤ n^2 * (ball S R).card := by
  obtain ⟨k,M,q,hg,read⟩ := ch
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) x p :=
    Readable U w M k q d.1 d.2.1 d.2.2 p x
  rw [← card_product, ← card_product]
  refine list_code (μ:=μ.independent μ) hn X _ (goodLetters w k) hg E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx x hx'
    simp only [X,mem_product] at hx
    simp only [goodLetters,mem_sdiff,shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx'
    exact read hc hx.1 hx.2.1 (hf u hx.2.2) hx'
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact record_bound hr hs ht hR (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact Diameter250.Code.recover hiso hs hU hx.1 hx.2.1 hy.1 hy.2.1

private lemma log_count {x y a b d c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (h : x^2 * b ≤ (y*c) * (d^2*a)) :
    2*log x ≤ log y + log a - log b + (2*log d + log c) := by
  have e := Real.log_le_log (mul_pos (pow_pos hx 2) hb) h
  rw [log_mul (pow_pos hx 2).ne' hb.ne', log_pow,
    log_mul (mul_pos hy hc).ne' (mul_pos (pow_pos hd 2) ha).ne',
    log_mul hy.ne' hc.ne', log_mul (pow_pos hd 2).ne' ha.ne', log_pow,
    Nat.cast_ofNat] at e
  linarith only [e]

/-- The larger centraliser is charged once through the conjugate count.
The two factors on the left both come from the smaller centraliser. -/
theorem commuter_step (hn : Room n) (f : Palette w N m) (up : N ≤ n^3)
    (pw : ShortPowers S r w N) (ch : Certificate μ w m) (hB : B ⊆ ball S r)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (hR : 12*s + 2*t + 4*r ≤ R)
    (sep : Tight S (14*t)) :
    2*cent S w s ≤ cent S w t + volume S R - volume S t + (2*log n + log (rootFactor n : ℝ)) := by
  have s0 := hr.trans hrs
  have t0 := s0.trans hst
  have pr : Prepared S t w N :=
    ⟨hn,t0,sep,f.balanced,up,pw.mono (hrs.trans hst)⟩
  obtain ⟨j,hj,hj',he⟩ := f.witness
  let U := commuters S (6*s) w
  let F := conjugates S t (w^j)
  have hU : U ⊆ ball S (6*s) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ v ∈ U, v*w = w*v := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (r+2*t) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact conjugate_length hr t0 (pw j hj hj') hz
  have hf : ∀ v ∈ F, (fixed v).card = m := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact (fixed_conjugate z _).trans he
  have decode := decode_card hn ch hB (sep.mono (by linarith : 12*s ≤ 14*t))
    hr s0 t0 hR hU hc hF hf
  have count : U.card^2 * (ball S t).card ≤
      ((commuters S (6*t) w).card * rootFactor n) * (n^2 * (ball S R).card) := by
    calc
      _ ≤ U.card^2 * ((commuters S (6*t) w).card * (rootFactor n * F.card)) :=
        Nat.mul_le_mul_left _ (pr.conjugates_bound hj hj')
      _ = ((commuters S (6*t) w).card * rootFactor n) * (U.card * (U.card * F.card)) := by
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ decode
  have root : 0 < (rootFactor n : ℝ) := by
    have np : 0 < n := Nat.cast_pos.mp hn.pos
    unfold rootFactor
    positivity
  refine log_count (commuter_pos S w s) (commuter_pos S w t)
    (Vtlean.NonVN.card_pos S R) (Vtlean.NonVN.card_pos S t) hn.pos root ?_
  exact_mod_cast count

end

variable {n m b d l N : ℕ} {S : Finset (A n)} {r : ℝ} {u : A n}

private theorem fees (hn : Room n) (low : (start n:ℝ) ≤ volume S r) :
    log (rootFactor n:ℝ) + (2*log n + log (rootFactor n:ℝ)) ≤
      26/1000000 * volume S r := by
  have root : log (rootFactor n:ℝ) ≤ 12*log (n:ℝ)^2 + 2*log (n:ℝ) := by
    have lp := hn.plus
    have c := Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log (n:ℝ))
    unfold rootFactor
    push_cast
    rw [Real.log_pow,Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right c.le lp.le]
  have base : (1000 * log (n:ℝ))^2 ≤ volume S r := (Nat.le_ceil _).trans low
  linarith only [base,root,hn.plus,mul_le_mul_of_nonneg_right hn.L hn.plus.le]

private lemma commuter_mono {s t : ℝ} {w : A n} (hst : s ≤ t) :
    (commuters S (6*s) w).card ≤ (commuters S (6*t) w).card := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨len,comm⟩ := mem_commuters.mp ha
  exact mem_commuters.mpr
    ⟨ball_mono (mul_le_mul_of_nonneg_left hst (by norm_num)) len,comm⟩

theorem long_list (f : Palette (u^b) N m) (hn : Room n) (up : N ≤ n^3)
    (ch : ∀ {μ : Babai.Law (ball S r)}, Mask μ → Certificate μ (u^b) m)
    (hr : 0 ≤ r)
    (pw : ShortPowers S r (u^b) N) (h : Level S r (start n))
    (sep : Tight S (14*stage r 219)) (cost : Calm S r)
    (T : Fin l → Fin n) (hd : 0 < d) (hd' : d ≤ n) :
    ((listImages S r T (colour u d)).card:ℝ) ≤ exp (598/100000*volume S r) := by
  let w := u^b
  let D := listImages S r T (colour u d)
  by_cases empty : D.card = 0
  · change (D.card:ℝ) ≤ _
    rw [empty,Nat.cast_zero]
    exact (exp_pos _).le
  have dp : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
  change (D.card:ℝ) ≤ _
  rw [← Real.log_le_iff_le_exp dp]
  have inner (i : ℕ) : r ≤ innerStage r i := by
    have a := (stage_start hr).trans (innerStage_mono hr (Nat.zero_le i))
    linarith only [a,hr]
  have incl (i : ℕ) : innerStage r i ≤ stage r i := by
    linarith only [stage_add r i,hr]
  have large (i : ℕ) : r ≤ stage r i := (inner i).trans (incl i)
  have sep' (i : ℕ) (hi : i ≤ 219) : Tight S (14*stage r i) :=
    sep.mono (mul_le_mul_of_nonneg_left (stage_mono hr hi) (by norm_num))
  have sub : colour u d ⊆ fixed (w^d) := by
    unfold w
    rw [← pow_mul,mul_comm b d]
    exact colour_fixed (dvd_mul_right d b)
  have dn := hd'.trans f.enough
  have vol := h.size
  obtain ⟨hkn,μ,hm⟩ := h
  have np := hn.pos
  have he : precision n (start n) ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by positivity)
      (le_self_pow₀ hn.one.le (by have := hn.start_low;omega : 10*start n ≠ 0))
  have cert : Certificate μ w m := ch (spread_of_mix (hm.weaken he) hkn)
  let E := fun i => volume S (stage r i)
  let H := fun i => log (stabCount S (innerStage r i) T:ℝ)
  let C := fun i => cent S w (stage r i)
  let O := (reachable S T r).card
  have init := (ball_le_stab_mul S hr T).trans
    (Nat.mul_le_mul_right O (stabCount_mono S T (stage_start hr)))
  have pos (i : ℕ) : 0 < (stabCount S (innerStage r i) T:ℝ) :=
    Nat.cast_pos.mpr (stabCount_pos _ _ _)
  have op : 0 < (O:ℝ) := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨T,mem_reachable.mpr ⟨1,one_ball S r,one_smul _ _⟩⟩
  have root : 0 < (rootFactor n:ℝ) := by
    have np := hn.pos
    unfold rootFactor
    push_cast
    positivity
  refine telescope (E:=E) (H:=H) (C:=C) (O:=log (O:ℝ)) (U:=volume S r)
    (A:=log (rootFactor n:ℝ)) (B:=2*log n + log (rootFactor n:ℝ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (volume_nonneg S r) (fees hn vol)
  · have a := Real.log_le_log (Vtlean.NonVN.card_pos S r) (Nat.cast_le.mpr init)
    rw [Nat.cast_mul, Real.log_mul (pos 0).ne' op.ne'] at a
    exact a
  · intro i _
    have a := stab_mul_le_ball S hr (hr.trans (inner i)) T
    rw [stage_add r i] at a
    unfold H E volume
    rw [← Real.log_mul (pos i).ne' op.ne']
    exact Real.log_le_log (mul_pos (pos i) op) (by exact_mod_cast a)
  · intro i hi
    have pr : Prepared S (innerStage r i) w N :=
      ⟨hn,hr.trans (inner i),
        (sep' i (by omega)).mono (mul_le_mul_of_nonneg_left (incl i) (by norm_num)),
        f.balanced,up,pw.mono (inner i)⟩
    have a := stab_step pr hr (inner i) T (D:=D) hd dn (pw d hd dn)
      (Finset.filter_subset _ _) (fun _ hy =>
        funext fun k => mem_fixed.mp (sub ((Finset.mem_filter.mp hy).2 k)))
    have b' := a.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (stabCount_mono S T (stage_step hr i))
        (commuter_mono (S:=S) (w:=w) (incl i))))
    unfold H C cent
    have cp := commuter_pos S w (stage r i)
    rw [← Real.log_mul (pos i).ne' dp.ne', ← Real.log_mul (pos (i+1)).ne' cp.ne',
      ← Real.log_mul (mul_pos (pos (i+1)) cp).ne' root.ne']
    exact Real.log_le_log (mul_pos (pos i) dp) (by exact_mod_cast b')
  · intro i hi
    exact commuter_step hn f up pw cert (fun _ h => h) hr (large i)
      (stage_mono hr (show i ≤ i+12 by omega)) (stage_far hr i) (sep' _ (by omega))
  · intro i _ hi
    have a := commuter_step hn f up pw cert (fun _ h => h) hr (large i)
      le_rfl (stage_near hr i) (sep' i (by omega))
    unfold C E
    linarith only [a]
  · exact fun _ _ ij => volume_le (ball_mono (stage_mono hr ij))
  · exact fun i => volume_le (ball_mono (large i))
  exact stage_cost cost

end Diameter250.Faster.Independent.EdgeList
end
