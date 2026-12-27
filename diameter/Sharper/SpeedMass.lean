import SpeedTable

/-! Use any selected family of short words, including a sparse one.
The weight and packing arguments are adapted from Faster/CollisionMass
and Faster/PairReach at c477f55. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster.Independent.SpeedMass
open Classical

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [MulAction G X]

omit [Fintype X] in
/-- Count ordered pairs of words in the same fibre of the orbit map. -/
private lemma collision_lower (S : Finset G) (r : ℝ) {B : Finset G} (sub : B ⊆ ball S r) (x : X) :
    (B.card : ℝ)^2 ≤
      (∑ a ∈ B, ∑ b ∈ B, if a • x = b • x then (1:ℝ) else 0) *
        ((reachable S x r).card : ℝ) := by
  let R := reachable S x r
  let f : G → X := fun a => a • x
  let m : X → ℝ := fun y => ((B.filter fun a => f a = y).card : ℝ)
  have maps : ∀ a ∈ B, f a ∈ R := fun a ha => mem_reachable.mpr ⟨a,sub ha,rfl⟩
  have total : ∑ y ∈ R, m y = (B.card:ℝ) := by
    simpa only [m,sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))
  have pairs : (∑ y ∈ R, m y ^ 2) =
      ∑ a ∈ B, ∑ b ∈ B, if f a = f b then (1:ℝ) else 0 := by
    calc
      _ = ∑ a ∈ B, m (f a) := by
        simpa only [m,sum_const,nsmul_eq_mul,sq] using sum_fiberwise_of_maps_to' maps m
      _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        have e : (B.filter fun b => f b = f a) = (B.filter fun b => f a = f b) := by
          ext b
          rw [mem_filter,mem_filter]
          exact and_congr_right fun _ => eq_comm
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact congrArg (fun T : Finset G => (T.card:ℝ)) e
  have cs := sum_mul_sq_le_sq_mul_sq R m (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,total,pairs] at cs
  exact cs

/-- The collision probability at each point bounds its reciprocal reachable
set size. Its total is the mean number of agreements of two independent words. -/
theorem collision_mass_nonneg (S : Finset G) (r : ℝ) {B : Finset G} (sub : B ⊆ ball S r) (hb : B.Nonempty) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧
      (∀ x, 1 ≤ w x * ((reachable S x r).card : ℝ)) ∧
      (∑ x, w x) * (B.card : ℝ)^2 =
        ∑ a ∈ B, ∑ b ∈ B,
          (((univ : Finset X).filter fun x => a • x = b • x).card : ℝ) := by
  let C : X → ℝ := fun x =>
    ∑ a ∈ B, ∑ b ∈ B, if a • x = b • x then (1:ℝ) else 0
  have hp : 0 < (B.card : ℝ)^2 := pow_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hb)) 2
  refine ⟨fun x => C x / (B.card : ℝ)^2,?_,?_,?_⟩
  · intro x
    apply div_nonneg _ hp.le
    unfold C
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  · intro x
    rw [div_mul_eq_mul_div,one_le_div hp]
    exact collision_lower S r sub x
  · have cancel (x : X) :
        C x / (B.card : ℝ)^2 * (B.card : ℝ)^2 = C x :=
      div_mul_cancel₀ _ hp.ne'
    rw [sum_mul]
    simp_rw [cancel]
    unfold C
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]


private lemma pair_space_count {n L : ℕ} (hn : Room n) (low : 4*log (n:ℝ) ≤ L) :
    (Fintype.card (Tuples n 2):ℝ) ≤ 2^L := by
  have card : (Fintype.card (Tuples n 2):ℝ) ≤ (n:ℝ)^2 := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n 2
  apply card.trans
  rw [← Real.log_le_log_iff (pow_pos hn.pos _) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith only [low, mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) L)]

private lemma pair_radius {n L : ℕ} {W : ℝ} (hn : Room n)
    (lim : (L:ℝ) < 4*log (n:ℝ)+1)
    (total : W ≤ 2*(n:ℝ)^(1608/1000:ℝ)) :
    (4*(L:ℝ)+4)*(n:ℝ)^(1/1000:ℝ)*(2*W+2) ≤ (n:ℝ)^(161/100:ℝ) := by
  have h : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have budget : 6*(4*(L:ℝ)+4) ≤ log (n:ℝ)^10 := by
    apply le_trans _ (pow_le_pow_right₀ h (by decide : 2 ≤ 10))
    linarith only [lim,hn.L,mul_le_mul_of_nonneg_right hn.L hn.plus.le]
  have mass : 2*W+2 ≤ 6*(n:ℝ)^(1608/1000:ℝ) := by
    linarith only [total, one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 1608/1000)]
  calc
    _ ≤ (4*(L:ℝ)+4)*(n:ℝ)^(1/1000:ℝ)*(6*(n:ℝ)^(1608/1000:ℝ)) :=
      mul_le_mul_of_nonneg_left mass (by positivity)
    _ = (6*(4*(L:ℝ)+4))*(n:ℝ)^(1/1000+1608/1000:ℝ) := by
      rw [Real.rpow_add hn.pos]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right budget (Real.rpow_pos_of_pos hn.pos _).le).trans
      (hn.power (x:=1/1000+1608/1000) (y:=161/100) (by norm_num))


variable {n : ℕ} {S B : Finset (A n)}

def Few (B : Finset (A n)) : Prop :=
  (∑ a ∈ B, ∑ b ∈ B,
    (((univ : Finset (Tuples n 2)).filter fun x => a • x = b • x).card : ℝ)) ≤
    2*(n:ℝ)^(1608/1000:ℝ)*(B.card:ℝ)^2

theorem reach (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hb : B.Nonempty) (sub : B ⊆ ball S ((n:ℝ)^(1/1000:ℝ))) (small : Few B) :
    Reaches (ball S ((n:ℝ)^(161/100:ℝ))) (Tuples n 2) := by
  let L := ⌈4*log (n:ℝ)⌉₊
  have p : 0 < 4*log (n:ℝ) := mul_pos (by norm_num) hn.plus
  have hl : 0 < L := Nat.ceil_pos.mpr p
  have size := pair_space_count (L:=L) hn (Nat.le_ceil _)
  have hr : 1 ≤ (n:ℝ)^(1/1000:ℝ) := one_le_rpow hn.one.le (by norm_num)
  obtain ⟨w,wn,hm,id⟩ := collision_mass_nonneg (X:=Tuples n 2) S _ sub hb
  have total : (∑ x, w x) ≤ 2*(n:ℝ)^(1608/1000:ℝ) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hb) : 0 < (B.card:ℝ)))
    rw [id]
    exact small
  apply (packing (w:=w) gen hr hl size wn hm).mono
  exact ball_mono (pair_radius (L:=L) hn (Nat.ceil_lt_add_one p.le) total)


theorem five : ∀ᶠ n : ℕ in atTop, ∀ {S B : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    B.Nonempty → B ⊆ ball S ((n:ℝ)^(1/1000:ℝ)) → Few B →
    (⌈(n:ℝ)^(606/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16549/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room, SpeedTable.pair16100] with n hn finish
  intro S B gen hb sub small
  have p := reach hn gen hb sub small
  rw [show (161:ℝ)/100 = 16100/10000 by norm_num] at p
  exact finish gen p

end Diameter250.Faster.Independent.SpeedMass
end
