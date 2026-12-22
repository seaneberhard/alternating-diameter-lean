import Reduction.Routes

/-! §6. Prepare all intermediate lists before routing. Use the inverse of
a sampled word as the conjugator, so the new orbit is a preimage. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Blocks Nest Paths
variable {n j d : ℕ} {S B : Finset (A n)} {F D W P : Finset (Fin n)}
    {x : Fin n} {r s R q : ℝ} {μ : Law B}

def PairPhase (S : Finset (A n)) (R q : ℝ) (D P : Finset (Fin n)) : Prop :=
  DenseSet D q ∧ ∃ (B : Finset (A n)) (μ : Law B),
    Kernel μ D q ∧ B ⊆ ball S R ∧ fixes B P

structure Ladder (S : Finset (A n)) (R q : ℝ) (j : ℕ)
    (D P : ℕ → Finset (Fin n)) (Z : ℕ → Tuples n j) (d : ℕ) : Prop where
  stage : ∀ i, i ≤ d → PairPhase S R q (D i) (P i)
  pins : ∀ i, i < d → labels (Z i) ⊆ D i
  more : ∀ i, i < d → P i ∪ labels (Z i) ⊆ P (i+1)

lemma pairPhase_of_double (t : Size n q) (hs : 0 ≤ s) (short : B ⊆ ball S s)
    (fix : fixes B F) (dense : DenseSet (orb (gen B) x) q) (trans : double (gen B) x) :
    PairPhase S ((n:ℝ)^13*s) q (orb (gen B) x) F := by
  obtain ⟨ν,u⟩ := double_kernel t trans dense
  exact ⟨dense,_,ν,u,subball_short (by have := t.large.size; omega) hs short,
    fun _ m _ hx => fix.gen (subball_mem m) hx⟩

lemma PairPhase.mono (a : PairPhase S s q D P) (hs : s ≤ R) : PairPhase S R q D P := by
  obtain ⟨d,C,ν,u,b,f⟩ := a
  exact ⟨d,C,ν,u,b.trans (ball_mono hs),f⟩

private lemma first_pair (t : Size n q) (level : Level S r (start n)) :
    PairPhase S r q univ ∅ := by
  obtain ⟨h,ν,a⟩ := level
  refine ⟨?_,_,ν,t.exact_kernel a h (by have := t.large.start_low; omega),Subset.rfl,
    fun _ _ _ e => False.elim (notMem_empty _ e)⟩
  unfold DenseSet
  rw [card_univ,Fintype.card_fin]
  linarith only [mul_pos (inv_pos.mpr (pow_pos t.pos 6)) t.large.pos]

private lemma ladder_shift (a : PairPhase S r q W F) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {v : A n} (hv : v ∈ ball S s) (keep : P ⊆ Many.back F v.val) :
    PairPhase S (r+2*s) q (Many.back W v.val) P := by
  obtain ⟨dense,C,ν,k,short,f⟩ := a
  refine ⟨by unfold DenseSet; rw [Many.back_card]; exact dense,
    Blocks.shifted C v,resample ν v,k.shift _,?_,?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    exact back_length hs hr hv (short hu)
  intro g hg z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
  exact back_at.mpr (f _ hu _ (Many.back_mem.mp (keep hz)))

/-- A one-letter marginal suffices for the loss of usable fixed letters. -/
private lemma ladder_loss (t : Size n q) (k : Kernel μ D q) (hw : DenseSet W q)
    (f : q^630 ≤ (F.card:ℝ)) :
    μ.prob (fun v => ¬((leftOut F D W v).card:ℝ) ≤ allowance F q) ≤ 1/100 := by
  have bound (x : Fin n) (hx : x ∈ F ∩ D) :
      μ.prob (fun v => v.val x ∉ W) ≤ 4*(q^6)⁻¹ := by
    have np := t.large.pos
    refine (μ.prob_mono (Q:=fun v => v.val x ∈ Wᶜ)
      (fun _ _ e => mem_compl.mpr e)).trans ((k.chance t (mem_inter.mp hx).2 _).trans ?_)
    refine (mul_le_mul_of_nonneg_right hw.lost (by positivity : 0 ≤ 4/(n:ℝ))).trans ?_
    field_simp <;> ring_nf <;> exact le_rfl
  have m := μ.markov (P:=fun v => ¬((leftOut F D W v).card:ℝ) ≤ allowance F q)
    (r:=allowance F q) (f:=fun v => ((leftOut F D W v).card:ℝ))
    (fun _ _ => by positivity) (fun _ _ h => (lt_of_not_ge h).le)
  unfold leftOut at m
  rw [μ.mean_count (F ∩ D) (fun x v => v.val x ∉ W)] at m
  have p := t.pos
  have z := (pow_pos p _).trans_le f
  have a : 0 < allowance F q := by unfold allowance; positivity
  apply le_of_mul_le_mul_left _ a
  apply m.trans
  apply le_trans (sum_le_card_nsmul _ _ _ bound)
  rw [nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card inter_subset_left)) (by positivity))
  unfold allowance
  field_simp
  linarith only [t.sliver (by decide : 0 < 4)]

/-- At least half of F remains. The overlap has mean scale at least |F|²/(4n). -/
private lemma ladder_gain (t : Size n q) (k : Kernel μ D q) (e : Reserve q F D d)
    (f : q^630 ≤ (F.card:ℝ)) (jq : (j:ℝ) ≤ 2*q) :
    (j:ℝ) ≤ (F.card:ℝ)^2/(8*n) ∧
    μ.prob (fun v => ¬ (F.card:ℝ)^2/(8*n) ≤
      ((intersect (F ∩ D) (F ∩ D) v).card:ℝ)) ≤ 1/100 := by
  have np := t.large.pos
  have dp : 0 < (D.card:ℝ) := by linarith only [np,k.large]
  have dn : (D.card:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using card_le_univ D)
  have half := e.mono (Nat.zero_le _)
  unfold Reserve at half
  rw [Nat.cast_zero,zero_mul,add_zero] at half
  have floorBound : q^260 ≤ (F.card:ℝ)^2/n := by
    rw [le_div_iff₀ np,← t.total,← pow_add]
    exact (show q^(260+1000) = (q^630)^2 by rw [← pow_mul]).le.trans
      (pow_le_pow_left₀ (pow_nonneg t.pos.le _) f _)
  have huge : q^14 ≤ (F.card:ℝ)^2/(8*n) := by
    rw [mul_comm (8:ℝ),← div_div]
    linarith only [floorBound,t.step (by decide : 14 < 260),pow_pos t.pos 14]
  have available : (F.card:ℝ)^2/(8*n) ≤
      ((F ∩ D).card:ℝ)*((F ∩ D).card/(D.card:ℝ))/2 := by
    rw [mul_comm (8:ℝ),← div_div,← mul_div_assoc,← sq]
    have h := div_le_div_of_nonneg_left (sq_nonneg ((F ∩ D).card:ℝ)) dp dn
    refine le_trans ?_ (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
    rw [div_right_comm,div_right_comm _ (n:ℝ) 2]
    apply div_le_div_of_nonneg_right _ np.le
    linarith only [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (F.card:ℝ)/2) half 2]
  refine ⟨jq.trans ((show 2*q ≤ q^14 by
    have a := t.step (by decide : 1 < 14)
    rw [pow_one] at a
    linarith only [a,t.pos]).trans huge),?_⟩
  have low := huge.trans available
  have large := low.trans (half_le_self (by positivity))
  refine le_trans ?_ (k.typical t (inter_subset_right (s₁:=F)) (inter_subset_right (s₁:=F)) large)
  apply μ.prob_mono
  intro v _ h
  apply le_trans _ (neg_le_abs _)
  linarith only [available,not_le.mp h,low,pow_pos t.pos 14]

theorem ladder_step (t : Size n q) (orig : PairPhase S r q W F) (hr : 0 ≤ r)
    (f : q^630 ≤ (F.card:ℝ)) (a : PairPhase S s q D P) (hs : 0 ≤ s) (sub : P ⊆ F)
    (e : Reserve q F D (d+1)) (jq : (j:ℝ) ≤ 2*q) :
    ∃ (Q : Finset (Fin n)) (Z : Tuples n j), labels Z ⊆ D ∧ P ∪ labels Z ⊆ F ∧
      PairPhase S (r+2*s) q Q (P ∪ labels Z) ∧ Reserve q F Q d := by
  obtain ⟨_,C,ν,k,b,fix⟩ := a
  obtain ⟨enough,gain⟩ := ladder_gain t k e f jq
  have loss := ladder_loss t k orig.1 f
  obtain ⟨v,hv,hit,lost⟩ := ν.avoid_two gain loss (by norm_num)
  obtain ⟨Z,hZ⟩ := pin_in _ (Nat.cast_le (α:=ℝ) |>.mp (enough.trans (not_not.mp hit)))
  have mine : labels Z ⊆ F ∩ D := fun _ h => (mem_intersect.mp (hZ h)).1
  refine ⟨Many.back W v.val,Z,mine.trans inter_subset_right,
    union_subset sub (mine.trans inter_subset_left),?_,e.next (Nat.lt_succ_self _) (not_not.mp lost)⟩
  refine ladder_shift orig hr hs (b hv) ?_
  intro z hz
  rw [Many.back_mem]
  rcases mem_union.mp hz with old|new
  · rw [fix _ hv _ old]
    exact sub old
  exact (mem_inter.mp (mem_intersect.mp (hZ new)).2).1

private def prepend {α : Type} (x : α) (xs : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => xs i

private theorem build_ladder (t : Size n q) (orig : PairPhase S r q W F) (hr : 0 ≤ r)
    (f : q^630 ≤ (F.card:ℝ)) (jq : (j:ℝ) ≤ 2*q)
    (a : PairPhase S s q D P) (hs : 0 ≤ s) (sub : P ⊆ F)
    (e : Reserve q F D d) (cost : (2:ℝ)^d * (s+r) - r ≤ R) :
    ∃ (U V : ℕ → Finset (Fin n)) (Z : ℕ → Tuples n j), U 0 = D ∧ V 0 = P ∧
      Ladder S R q j U V Z d := by
  induction d generalizing s D P with
  | zero =>
    have jn : j ≤ n := by
      apply Nat.cast_le (α:=ℝ) |>.mp
      have u := t.step (by decide : 1 < 1000)
      rw [pow_one,t.total] at u
      linarith only [u,jq,t.pos]
    refine ⟨fun _ => D,fun _ => P,fun _ => Fin.castLEEmb jn,rfl,rfl,
      fun _ _ => a.mono ?_,fun _ h => by omega,fun _ h => by omega⟩
    simpa using cost
  | succ d ih =>
    obtain ⟨Q,Z,hz,more,nextPhase,rest⟩ := ladder_step t orig hr f a hs sub e jq
    have nextCost : (2:ℝ)^d * ((r+2*s)+r) - r ≤ R := by
      rw [pow_succ] at cost
      linarith only [cost]
    obtain ⟨U,V,T,hu,hv,l⟩ := ih nextPhase (by positivity) more rest nextCost
    refine ⟨prepend D U,prepend P V,prepend Z T,rfl,rfl,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        apply a.mono
        have z : 1 ≤ (2:ℝ)^(d+1) := one_le_pow₀ (by norm_num)
        linarith only [cost,le_mul_of_one_le_left (add_nonneg hs hr) z]
      | succ i => exact l.stage i (by omega)
    · intro i hi
      cases i with
      | zero => exact hz
      | succ i => exact l.pins i (by omega)
    intro i hi
    cases i with
    | zero => exact hv.ge
    | succ i => exact l.more i (by omega)

/-- All intermediate lists can be fixed before the source and target are given.
The radius obeys s ↦ r + 2s from an initial radius r. -/
theorem ladder (t : Size n q) (orig : PairPhase S r q W F) (hr : 0 ≤ r)
    (f : q^630 ≤ (F.card:ℝ)) (level : Level S r (start n))
    (dj : (d:ℝ) ≤ q) (jq : (j:ℝ) ≤ 2*q) :
    ∃ (D P : ℕ → Finset (Fin n)) (Z : ℕ → Tuples n j), D 0 = univ ∧ P 0 = ∅ ∧
      Ladder S (((2:ℝ)^(d+1)-1)*r) q j D P Z d := by
  refine build_ladder t orig hr f jq (first_pair t level) hr (empty_subset _)
    (reserve_full t dj) ?_
  exact le_of_eq (by ring)

end Babai.Alt.Reading
end
