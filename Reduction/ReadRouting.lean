import Reduction.ReadLadder

/-! Prescribe a tuple and keep all the other source letters
in a specified dense set. Only the case of one prescription uses a law.
The recursion uses actual words for the three subproblems. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Blocks Paths Nest

variable {n b j d i l : ℕ} {S : Finset (A n)} {R r q : ℝ}
  {D P Q P' F W : Finset (Fin n)}

/-- The extra letters have no prescribed order. Their number, together
with the length of the prescribed tuple, never exceeds the original j. -/
def Places (S : Finset (A n)) (R q : ℝ) (j : ℕ) (D P : Finset (Fin n)) (b : ℕ) : Prop :=
  ∀ X Y : Tuples n b, inside X D → inside Y D →
  ∀ E : Finset (Fin n), E ⊆ D → (∀ x ∈ E, ∀ i, x ≠ X i) → b + E.card ≤ j →
  ∀ W : Finset (Fin n), DenseSet W q →
    ∃ g ∈ target S R P X Y, ∀ x ∈ E, g.val x ∈ W

private lemma extra_cost (t : Size n q) (hw : DenseSet W q) (m : ℕ)
    (small : (m:ℝ) ≤ 2*q) : (m:ℝ) * price q 1 Wᶜ < 1 := by
  have qp := t.pos
  have c := price_lost t hw 1
  rw [Nat.cast_one, one_pow, mul_one] at c
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)) ?_
  field_simp
  linarith only [small, t.step (by decide : 1 < 6), qp, pow_one q]

lemma PairPhase.one_letter (a : PairPhase S R q D P) (t : Size n q)
    (small : (j:ℝ) ≤ 2*q) : Places S R q j D P 1 := by
  obtain ⟨_, B, μ, k, hb, fixedB⟩ := a
  intro X Y hx hy E he off count W hw
  obtain ⟨p, c⟩ := k.trim t (hx 0) (hy 0)
  let ν := μ.givenEvent p
  have bad : ν.prob (fun g => ∃ x ∈ E, g.val x ∈ Wᶜ) < 1 :=
    lt_of_le_of_lt (ν.union_bound (P:=fun g => ∃ x ∈ E, g.val x ∈ Wᶜ) E (fun x g => g.val x ∈ Wᶜ)
      (fun _ _ e => e) (fun x h => μ.cond_cap p (c x (he h) (off x h 0) Wᶜ)))
      (extra_cost t hw _ ((Nat.cast_le.mpr (by omega : E.card ≤ j)).trans small))
  obtain ⟨g,hg,ok⟩ := ν.avoid bad
  obtain ⟨gb,gy⟩ := mem_filter.mp hg
  refine ⟨g,target_mem.mpr ⟨hb gb,fun x h => mem_fixed.mpr (fixedB _ gb _ h),?_⟩,
    fun x h => Classical.byContradiction fun e => ok ⟨x,h,mem_compl.mpr e⟩⟩
  apply Function.Embedding.ext
  intro a
  rw [Subsingleton.elim a (0 : Fin 1)]
  exact gy

/-- Both halves have b entries. The two prefix moves are made at
this stage and the suffix move is made at the next stage. -/
lemma Places.double (hr : 0 ≤ R) (a : Places S R q j D P b)
    (next : Places S R q j Q P' b) (dense : DenseSet Q q)
    {Z : Tuples n b} (hz : inside Z D) (keep : P ∪ labels Z ⊆ P') :
    Places S (R + R + R) q j D P (b+b) := by
  intro X Y hx hy E he off count W hw
  obtain ⟨I,T,e⟩ : ∃ I T, cut b b X = (I,T) := ⟨_,_,rfl⟩
  obtain ⟨J,T',f⟩ : ∃ J T', cut b b Y = (J,T') := ⟨_,_,rfl⟩
  obtain ⟨ai,at',ap,avoidX⟩ := split_tuple e hx
  obtain ⟨aj,at'',aq,_⟩ := split_tuple f hy
  have sub : labels T ∪ E ⊆ D := by
    refine union_subset ?_ he
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact at' i
  have free : ∀ x ∈ labels T ∪ E, ∀ i, x ≠ I i := by
    intro x h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact fun i => (ap i j).symm
    exact (avoidX x (off x h)).1
  have size : b + (labels T ∪ E).card ≤ j := by
    have ac := card_union_le (labels T) E
    rw [labels_card] at ac
    omega
  obtain ⟨u,hu,tu⟩ := a I Z ai hz _ sub free size Q dense
  have sub' : labels T' ⊆ D := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact at'' i
  have free' : ∀ x ∈ labels T', ∀ i, x ≠ J i := by
    intro x h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact fun i => (aq i j).symm
  obtain ⟨w,hw',tw⟩ := a J Z aj hz _ sub' free' (by rw [labels_card]; omega) Q dense
  have uq : inside (u • T) Q := fun _ => tu _ (mem_union_left _ labels_mem)
  have wq : inside (w • T') Q := fun _ => tw _ labels_mem
  have moved : E.image u.val ⊆ Q := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact tu _ (mem_union_right _ hy)
  have separate : ∀ x ∈ E.image u.val, ∀ i, x ≠ (u • T) i := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact fun i => u.val.injective.ne ((avoidX y (off y hy)).2 i)
  have c : b + (E.image u.val).card ≤ j := by
    rw [card_image_of_injective _ u.val.injective]
    omega
  have transport : DenseSet (Many.back W w.val.symm) q := by
    rw [DenseSet, Many.back_card]
    exact hw
  obtain ⟨v,hv,tv⟩ := next _ _ uq wq _ moved separate c _ transport
  obtain ⟨vb,vf,ve⟩ := target_mem.mp hv
  have localFix : v ∈ target S R (P ∪ labels Z) (u • T) (w • T') :=
    target_mem.mpr ⟨vb,keep.trans vf,ve⟩
  refine ⟨glue u w v, target_glue e f hu hw' localFix hr hr, ?_⟩
  intro x h
  have out := Many.back_mem.mp (tv (u.val x) (mem_image_of_mem u.val h))
  exact out

variable {O A₀ : ℕ → Finset (Fin n)} {Z : ℕ → Tuples n j}

theorem Ladder.places (a : Ladder S R q j O A₀ Z d) (t : Size n q)
    (hr : 0 ≤ R) (small : (j:ℝ) ≤ 2*q) (len : 2^l ≤ j) (depth : i+l ≤ d) :
    Places S ((3:ℝ)^l * R) q j (O i) (A₀ i) (2^l) := by
  induction l generalizing i with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact (a.stage i (by omega)).one_letter t small
  | succ l ih =>
    rw [pow_succ, mul_two] at len
    have cutLen : 2^l ≤ j := by omega
    let T : Tuples n (2^l) := face (Fin.castLEEmb cutLen) (Z i)
    have sub : labels T ⊆ labels (Z i) := by
      intro x h
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact labels_mem (X:=Z i) (i:=Fin.castLEEmb cutLen k)
    have before : i < d := by omega
    have live : inside T (O i) := fun _ => a.pins i before (sub labels_mem)
    have keep : A₀ i ∪ labels T ⊆ A₀ (i+1) := by
      intro x hx
      apply a.more i before
      rcases mem_union.mp hx with h|h
      · exact mem_union_left _ h
      exact mem_union_right _ (sub h)
    rw [pow_succ (2:ℕ), mul_two, pow_succ (3:ℝ),
      show (3:ℝ)^l * 3 * R = 3^l * R + 3^l * R + 3^l * R by ring]
    exact Places.double (by positivity) (ih (i:=i) cutLen (by omega))
      (ih (i:=i+1) cutLen (by omega)) (a.stage (i+1) before).1 live keep

theorem Ladder.transport (a : Ladder S R q j O A₀ Z d) (t : Size n q)
    (hr : 0 ≤ R) (small : (j:ℝ) ≤ 2*q) (len : 2^d = j) (all : O 0 = univ) :
    ∀ X Y : Tuples n j, Joins S ((3:ℝ)^d * R) X Y := by
  have p := a.places (i:=0) (l:=d) t hr small len.le (by omega)
  have full := (a.stage 0 (by omega)).1
  rw [len,all] at p
  rw [all] at full
  intro X Y
  obtain ⟨v,hv,_⟩ := p X Y (fun _ => mem_univ _) (fun _ => mem_univ _)
    ∅ (empty_subset _) (by simp) (by simp) univ full
  obtain ⟨b,_,e⟩ := target_mem.mp hv
  exact ⟨v,b,e⟩

private lemma depth_bound (d : ℕ) : 2*d ≤ (2:ℕ)^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ]
    by_cases h : d = 0
    · subst d; norm_num
    omega

private lemma route_scale (t : Size n q) :
    ∃ d : ℕ, q ≤ (2:ℝ)^d ∧ (2:ℝ)^d ≤ 2*q := by
  obtain ⟨d,low,high⟩ := exists_nat_pow_near t.one (by norm_num : (1:ℝ) < 2)
  rcases low.eq_or_lt with eq|lt
  · exact ⟨d,eq.ge,by linarith only [t.pos,eq]⟩
  refine ⟨d+1,high.le,?_⟩
  rw [pow_succ]
  linarith only [lt]

private lemma route_room (t : Size n q) (small : (j:ℝ) ≤ 2*q) : j+2 ≤ n := by
  have big := (t.step (by decide : 1 < 1000)).trans_eq t.total
  rw [pow_one] at big
  have c : (j:ℝ)+2 ≤ n := by linarith only [big,t.big,small]
  exact_mod_cast c

private lemma route_length (t : Size n q) (hr : 0 ≤ r) (small : (2:ℝ)^d ≤ 2*q) :
    (3:ℝ)^d * (((2:ℝ)^(d+1)-1)*r) ≤ (n:ℝ)^4*r := by
  have h : (2:ℝ)^d ≤ n := by
    have big := (t.step (by decide : 1 < 1000)).trans_eq t.total
    rw [pow_one] at big
    linarith only [big,t.big,small]
  have h3 : (3:ℝ)^d ≤ (n:ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
    rw [← pow_mul, mul_comm d 2, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have h2 : (2:ℝ)^(d+1)-1 ≤ (n:ℝ)^2 := by
    rw [pow_succ]
    linarith only [h,sq_nonneg ((n:ℝ)-1)]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hr
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
  ring

/-- At the least power of two above the target, the three-branch
recursion and all the conjugators together cost at most n^4 r. -/
theorem power_transport (t : Size n q) (orig : PairPhase S r q W F)
    (hr : 0 ≤ r) (f : q^630 ≤ (F.card:ℝ)) (level : Level S r (start n)) :
    ∃ d : ℕ, q ≤ (2:ℝ)^d ∧ (2:ℝ)^d ≤ 2*q ∧
      ∀ X Y : Tuples n (2^d), Joins S ((n:ℝ)^4*r) X Y := by
  obtain ⟨d,lo,hi⟩ := route_scale t
  have dj : (d:ℝ) ≤ q := by
    have c : (2:ℝ)*d ≤ 2^d := by exact_mod_cast depth_bound d
    linarith only [c, hi]
  have small : ((2^d:ℕ):ℝ) ≤ 2*q := by exact_mod_cast hi
  obtain ⟨D,P,Z,all,_,a⟩ := ladder t orig hr f level dj small
  have pos : 0 ≤ ((2:ℝ)^(d+1)-1)*r :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hr
  refine ⟨d,lo,hi,fun X Y => ?_⟩
  exact (a.transport t pos small rfl all X Y).mono (route_length t hr hi)

private lemma transport_size (room : j+2 ≤ n)
    (move : ∀ X Y : Tuples n j, Joins S R X Y) : (j:ℝ) ≤ volume S R := by
  let X : Tuples n j := Fin.castLEEmb (by omega)
  have full : univ ⊆ reachable S X R := by
    intro Y _
    obtain ⟨g,hg,e⟩ := move X Y
    exact mem_reachable.mpr ⟨g,hg,e⟩
  have count := (card_le_card full).trans
    (show (reachable S X R).card ≤ (ball S R).card from
      @card_image_le _ _ _ _ (fun _ _ => Classical.propDecidable _))
  rw [card_univ,tuple_card] at count
  have three : (3:ℝ)^j ≤ (ball S R).card := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 3 ≤ n+1-j) j).trans
      ((Nat.pow_sub_le_descFactorial n j).trans count)
  have c := log_le_log (by positivity) three
  rw [Real.log_pow] at c
  exact (le_mul_of_one_le_right (Nat.cast_nonneg j) log_three).trans c

theorem power_volume (t : Size n q) (orig : PairPhase S r q W F)
    (hr : 0 ≤ r) (f : q^630 ≤ (F.card:ℝ)) (level : Level S r (start n)) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^4*r) := by
  obtain ⟨d,lo,hi,m⟩ := power_transport t orig hr f level
  have small : ((2^d:ℕ):ℝ) ≤ 2*q := by exact_mod_cast hi
  have hq : (n:ℝ)^(1/1000:ℝ) = q := by
    rw [← t.total, ← Real.rpow_natCast_mul t.pos.le]
    norm_num
  rw [hq]
  exact (show q ≤ ((2^d:ℕ):ℝ) by exact_mod_cast lo).trans (transport_size (route_room t small) m)

/-- Convert a doubly transitive orbit and fixed letters into volume,
including the pair walk in the original generators. -/
theorem double_volume (t : Size n q) (hr : 0 ≤ r) {s : ℝ} (rs : r ≤ s)
    {B : Finset (A n)} {x : Fin n} (short : B ⊆ ball S s)
    (fix : fixes B F) (many : q^630 ≤ (F.card:ℝ))
    (dense : DenseSet (orb (gen B) x) q) (trans : double (gen B) x)
    (level : Level S r (start n)) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^17*s) := by
  have hs := hr.trans rs
  have a := pairPhase_of_double t hs short fix dense trans
  have bound : r ≤ (n:ℝ)^13*s :=
    rs.trans (le_mul_of_one_le_left hs (one_le_pow₀ t.large.one.le))
  have h := power_volume t a (by positivity) many (level.radius bound)
  rwa [show (n:ℝ)^17*s = (n:ℝ)^4*((n:ℝ)^13*s) by ring]

end Babai.Alt.Reading
end
