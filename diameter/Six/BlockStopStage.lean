import Six.BlockStopPotential
import Six.BlockStopInnerBudget
import Six.BlockStopLocal
import Six.BlockStopReset
import Six.BlockStopVolume

/-!
# Obtaining the conjugators below the large-level threshold

Paper.tex 2469–2473, 2693–2698 and 3230–3241. The weighted tree permits
the same exponent 0.217 for all projections. Reset on four times the
requested accuracy level, charge the volume conversion and induct on
strictly decreasing projection sizes.
-/

namespace Six.BlockStop
noncomputable section
open Real Babai.Alt Diameter250 OnAlt CostSaving WalkState
open RouteLate BlockStopLaw BlockStopPotential

variable {n k p : ℕ} {z : OnAlt.Vector n k} {S : Finset (A n)} {V : Law (A n)}
  {g w : A n} {q : CostSaving.State} {X Y : ℝ} {ord : Ordinary (A n)}

theorem relax {P : Law (A n)} (c : Conjugators z ord X p P) (hx : 0 ≤ X) (hxy : X ≤ Y) :
    Conjugators z ord Y p P :=
  ⟨fun b hb => (c.1 b hb).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) ord.pos.le),
    c.2.1.trans (pow_le_pow_left₀ hx hxy 2), c.2.2⟩

theorem projection (hn : Room n) (hp : start n < p) (ht : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ)) :
    (projectionSize n (4*p) 0.217:ℝ) ≤ 1000000 * (p:ℝ)^(0.217:ℝ) * log (n:ℝ) := by
  have h := BlockStopInnerSize.turn_power hn hp ht
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h
  have h4 : (4:ℝ)^(0.217:ℝ) ≤ 4 := by
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (by norm_num : (0.217:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have hpow := h.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have hl := hn.plus
  have h1 : 1 ≤ (p:ℝ)^(0.217:ℝ) * log n :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow (Nat.one_le_cast.mpr (by omega))
      (by norm_num)) (by linarith only [hn.long])
  unfold projectionSize
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith only [h1, mul_le_mul_of_nonneg_right hpow hl.le]

theorem stage (hn : Room n) (hl : 10^9 ≤ log (log (n:ℝ))) (loc : Local z ord)
    (hp : start n < p) (ht : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ))
    (hx : 1 ≤ X) (hx' : X ≤ (n:ℝ)^(1.4:ℝ))
    (hw : WalkStabiliser.len (metric z ord) w ≤ X)
    (hf : (n:ℝ)^(0.52398:ℝ) ≤ NestSquare.fixed w.val)
    (hsq : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ))
    (hs : (projectionSize n (4*p) 0.217:ℝ) ≤ (n:ℝ)^(0.0105:ℝ))
    {P : Law (A n)} (c : Conjugators z ord X (projectionSize n (4*p) 0.217) P) :
    ((n:ℝ)/2)^(4*p) ≤
      ((WalkStabiliser.ball (metric z ord) (X * log (n:ℝ)^3 * (p:ℝ)^3)).card:ℝ) := by
  have top := BlockStopInnerSize.inner_le hn ht
  obtain ⟨hm,hnm⟩ := BlockStopInnerSize.size hn hp ht
  obtain ⟨hk,hd⟩ := BlockStopInnerSize.path hn hp ht
  obtain ⟨L,given⟩ := loc w P hx hx' (by omega : start n ≤ 4*p) top hnm hs hw
    (BlockStopInnerSize.fresh hn hp ht hf) hsq c
  have hC : 0 ≤ X * log (n:ℝ)^3 := mul_nonneg (zero_le_one.trans hx) (pow_nonneg hn.plus.le _)
  obtain ⟨L',data⟩ := local_data hn top hnm hk hC given
  refine BlockStopVolume.volume hn (by linarith only [hm]) hnm
    (BlockStopInnerSize.small hn hp ht) hk hd
    (BlockStopInnerSize.tree hn hp ht (by linarith only [hl]))
    hC (mul_nonneg hC (by positivity)) data ?_ ?_
  · rw [mul_pow _ ((p:ℝ)^3), mul_assoc]
    exact mul_le_mul_of_nonneg_left (BlockStopInnerBudget.ordinary hn hp ht) (sq_nonneg _)
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (BlockStopInnerBudget.displacement hn hp ht) hC)

theorem raised (hn : Room n) (ht : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ))
    (hx : X ≤ (n:ℝ)^(0.71072:ℝ)) :
    X * (n:ℝ)^(0.47601:ℝ) * K n p ≤ (n:ℝ)^(1.4:ℝ) := by
  have pos := hn.pos
  calc
    _ ≤ (n:ℝ)^(0.71072:ℝ) * (n:ℝ)^(0.47601:ℝ) * (n:ℝ)^(0.064:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hx (by positivity)) (upper hn ht)
        (zero_le_one.trans (one_le _ _)) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add pos, ← rpow_add pos]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem supply (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V g z) (hl : 10^9 ≤ log (log (n:ℝ)))
    (loc : Local z (ordinary hn gen)) (good : Training.Good z (ordinary hn gen) q)
    (hX : X = M₀ * q.r) (hx : 1 ≤ X) (hx' : X ≤ (n:ℝ)^(0.71072:ℝ))
    (hw : WalkStabiliser.len (metric z (ordinary hn gen)) w ≤ X * (n:ℝ)^(0.47601:ℝ))
    (hf : (n:ℝ)^(0.52398:ℝ) ≤ NestSquare.fixed w.val)
    (hsq : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ))
    (ht : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ)) :
    ∃ P : Law (A n), Conjugators z (ordinary hn gen) (X * (n:ℝ)^(0.47601:ℝ) * K n p) p P := by
  let A' := X * (n:ℝ)^(0.47601:ℝ)
  have base : X ≤ A' := le_mul_of_one_le_right (zero_le_one.trans hx)
    (one_le_rpow hn.one.le (by norm_num))
  have one : 1 ≤ A' := hx.trans base
  have pos := zero_lt_one.trans_le one
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases le_or_gt p (start n) with hp | hp
    · have small : (p:ℝ) ≤ q.k := by
        obtain ⟨t,lo,_,eq,_⟩ := good.law
        exact (Nat.cast_le.mpr (hp.trans lo)).trans_eq eq.symm
      obtain ⟨P,c⟩ := project_at hn good small ht
      rw [← hX] at c
      exact ⟨P,relax c (zero_le_one.trans hx)
        (base.trans (le_mul_of_one_le_right pos.le (one_le _ _)))⟩
    let t := projectionSize n (4*p) 0.217
    obtain ⟨hlt,cost⟩ := BlockStopPotential.step hn hl hp (projection hn hp ht)
    have small : (t:ℝ) ≤ (n:ℝ)^(0.0105:ℝ) := (Nat.cast_le.mpr hlt.le).trans ht
    obtain ⟨P,c⟩ := ih t hlt small
    have high : 1 ≤ A' * K n t := one_le_mul_of_one_le_of_one_le one (one_le _ _)
    have hw' := hw.trans (le_mul_of_one_le_right pos.le (one_le n t))
    have vol := stage hn hl loc hp ht high (raised hn small hx') hw' hf hsq small c
    let R := A' * K n t * log (n:ℝ)^3 * (p:ℝ)^3
    have pl : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr (by omega)
    have l1 : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
    have r1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le high (one_le_pow₀ l1)) (one_le_pow₀ pl)
    have pay : 100000 * (p:ℝ) * log (n:ℝ) * R ≤ A' * K n p := by
      apply le_trans _ (mul_le_mul_of_nonneg_left cost pos.le)
      unfold R t
      exact le_of_eq (by ring)
    have rtop : R ≤ (n:ℝ)^(1.4:ℝ) :=
      (le_mul_of_one_le_left (zero_le_one.trans r1) (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) pl) l1)).trans (pay.trans (raised hn ht hx'))
    obtain ⟨μ,a,b,d⟩ := BlockStopReset.reset hn gen seed r1 rtop hp ht vol
    have hz : 0 ≤ 100000 * (p:ℝ) * log n * R := by positivity
    exact ⟨μ,relax ⟨a,b,d⟩ hz pay⟩

end
end Six.BlockStop
