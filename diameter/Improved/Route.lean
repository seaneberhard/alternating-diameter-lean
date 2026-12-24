import Improved.Exit
import Quantitative.Broad

/-!
# Charging double transitivity at its actual cost

Only mixing pairs in one subgroup and moving at most n^(1/1000)
letters are needed. The radii below keep both costs separate.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Local
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n k : ℕ} {S B : Finset (A n)} {r R s q : ℝ}
    {F : Finset (Fin n)} {g : A n} {x : Fin n}

lemma pair_cost (t : Room n) (H : Subgroup (A n)) : cost H ≤ (n:ℝ)^(301/100:ℝ) := by
  have p : (0:ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have h := log_le_log p (Nat.cast_le.mpr (Fintype.card_le_of_injective _ H.subtype_injective))
  have a : cost H ≤ mixRadius (A n) ((n:ℝ)^2) (repetitions n 1) := by
    unfold Blocks.cost mixRadius
    gcongr
  have cap : (↑(1:ℕ):ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := by
    rw [Nat.cast_one]
    exact one_le_rpow t.one.le (by norm_num)
  have upper := transport_price t le_rfl (sq_nonneg (n:ℝ)) cap
  have nn := log_nonneg (Nat.one_le_cast (α:=ℝ) |>.mpr
    (Fintype.card_pos (α:=A n)))
  apply a.trans
  apply le_trans _ (upper.trans ?_)
  · unfold mixRadius
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    rw [Nat.cast_one]
    linarith only [sq_nonneg (n:ℝ)]
  rw [←Real.rpow_natCast (n:ℝ) 2,←rpow_add t.pos]
  exact rpow_le_rpow_of_exponent_le t.one.le (by norm_num)

lemma subball_near (hn : Room n) (hs : 0 ≤ s) (b : B ⊆ ball S s) :
    subball B ⊆ ball S ((n:ℝ)^(301/100:ℝ)*s) := by
  intro g hg
  obtain ⟨w,hw,rfl⟩ := (mem_markImage _ _).mp hg
  rw [mul_comm]
  exact ball_mono (mul_le_mul_of_nonneg_left (pair_cost hn _) hs)
    (Vtlean.NonVN.transport (gen B).subtype hs (cost_nonneg _)
      (fun _ h => b (mem_filter.mp h).2) hw)

lemma quick_phase (hn : Room n) (u : WideBase S s q B F g x) (t : Size n q) (hs : 0 ≤ s) :
    WidePhase S ((n:ℝ)^(301/100:ℝ)*s) q (orb (gen B) x) F := by
  obtain ⟨μ,k⟩ := double_kernel t u.trans u.dense
  refine ⟨u.dense,_,μ,g,k,subball_near hn hs u.short,
    fun _ m _ hx => u.fixed.gen (subball_mem m) hx,?_,?_,?_,u.active,u.bound⟩
  · exact ball_mono (le_mul_of_one_le_left hs (one_le_rpow t.large.one.le (by norm_num))) (u.short u.member)
  · exact fun _ e => mem_fixed.mpr (u.fixed _ u.member _ e)
  exact fun _ e => stays (Subgroup.subset_closure u.member) e

lemma scale (t : Size n q) (hr : 0 ≤ r) (h : (k:ℝ) ≤ q) :
    let R := (n:ℝ)^(301/100:ℝ) * (q^240*r+4*r)
    q^240*r ≤ R ∧ r ≤ R ∧ (k:ℝ)^8*R ≤ (n:ℝ)^(33/10:ℝ)*r := by
  have a := t.large.one.le
  have qp := t.pos
  have b : r ≤ q^240*r := le_mul_of_one_le_left hr (one_le_pow₀ t.one)
  have c : q^240*r ≤ (n:ℝ)^(301/100:ℝ) * (q^240*r+4*r) :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow a (by norm_num)))
  refine ⟨c,b.trans c,?_⟩
  have d : q^240*r+4*r ≤ 5*q^240*r := by linarith only [b]
  have z : (5:ℝ) ≤ q := by linarith only [t.big]
  have e : (k:ℝ)^8 * 5 ≤ q^9 := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h 8) z (by norm_num) (pow_nonneg t.pos.le 8)
  have f : q^9 = (n:ℝ)^(9/1000:ℝ) := by
    rw [← t.total,←rpow_natCast q 1000,←rpow_mul t.pos.le,
      show (↑(1000:ℕ):ℝ) * (9/1000) = ↑(9:ℕ) by norm_num,rpow_natCast]
  have p := t.large.pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d
    (by positivity : 0 ≤ (n:ℝ)^(301/100:ℝ))) (pow_nonneg (Nat.cast_nonneg k) 8)).trans
  calc
    _ = (k:ℝ)^8 * 5 * ((n:ℝ)^(301/100:ℝ) * q^240) * r := by ring
    _ ≤ (n:ℝ)^(9/1000:ℝ) * ((n:ℝ)^(301/100:ℝ) * q^240) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (e.trans_eq f) (by positivity)) hr
    _ ≤ _ := by
      have i : q^240 = (n:ℝ)^(24/100:ℝ) := by
        rw [← t.total,←rpow_natCast q 1000,←rpow_mul t.pos.le,
          show (↑(1000:ℕ):ℝ) * (24/100) = ↑(240:ℕ) by norm_num,rpow_natCast]
      rw [i,←rpow_add p,←rpow_add p]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le a (by norm_num)) hr

theorem route (hn : Room n) (t : Size n q) (hr : 0 ≤ r) (level : Level S r (start n))
    (hg : g ∈ ball S (q^240*r))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(33/10:ℝ)*r) := by
  have qp := t.pos
  obtain ⟨B,F,h,x,d⟩ := wide_data t hr (by positivity) level hg lo hi
  have a := quick_phase hn d t (by positivity)
  obtain ⟨one,k,small,big⟩ := t.floor
  obtain ⟨p,u,l⟩ := scale t hr small
  have c := wide_start_phase t level u (ball_mono p hg) lo hi
  have e := wide_routing t a (by positivity) d.many le_rfl c (empty_subset _)
    (reserve_full t small) one small
  exact big.trans ((e.volume k).trans (volume_le (ball_mono l)))

end Diameter250.Local
