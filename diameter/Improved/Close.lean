import Improved.Fare

/-!
# From the whole-group estimate to the accelerated diameter bound

At any even endpoint the lower bound we need is only 1/n!. The support
assumption is used twice, to check parity and to bound a single step.
-/
noncomputable section
open Real Equiv Finset GroupDiameter Vtlean.NonVN Vtlean.FiniteSimple Babai.Alt
namespace Diameter250.Walk
variable {n m : ℕ} {S : Finset (A n)} {r ε b c : ℝ} {μ : Law (Perm (Fin n))}

lemma parity (h : μ.ex sgn = 1) (m : ℕ) :
    (symmetrize μ ^ m).ex sgn = 1 := by
  have a : (symmetrize μ).ex sgn = 1 := by
    rw [symmetrize,ex_mul,Law.ex_map]
    simp only [sgn_mul,sgn_inv,Law.ex_const_mul,h,mul_one]
  induction m with
  | zero =>
    rw [pow_zero]
    exact sgn_of_even (alternatingGroup (Fin n)).one_mem
  | succ m ih =>
    rw [pow_succ,ex_mul]
    simp only [sgn_mul,Law.ex_const_mul,a,mul_one,ih]

lemma even_hit (u : UniformUpToSign ε μ) (small : ε < 1) (one : μ.ex sgn = 1)
    (a : A n) :
    exp (-log (n.factorial:ℝ)) ≤ μ.pr (fun g => g • (1 : Perm (Fin n)) = a.val) := by
  have pos : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := (abs_le.mp (u a.val)).1
  rw [one,sgn_of_even a.property] at h
  simp only [smul_eq_mul,mul_one,exp_neg,exp_log pos]
  change (n.factorial:ℝ)⁻¹ ≤ μ.mass a.val
  rw [inv_le_iff_one_le_mul₀ pos]
  linarith only [small,h]

lemma entropy (hn : Room n) : log (n.factorial:ℝ) ≤ (n:ℝ)^(10001/10000:ℝ) := by
  have pos : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have t := log_le_log pos (Nat.cast_le.mpr (Nat.factorial_le_pow n))
  rw [Nat.cast_pow,log_pow] at t
  have p : log (n:ℝ) ≤ (n:ℝ)^(1/10000:ℝ) :=
    ((le_self_pow₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
      (by decide : (10:ℕ) ≠ 0)).trans hn.spare).trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  apply (t.trans (mul_le_mul_of_nonneg_left p hn.pos.le)).trans
  rw [mul_comm,←rpow_add_one hn.pos.ne',show (1:ℝ)/10000+1=10001/10000 by norm_num]

theorem cover (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 0 ≤ r)
    (support : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    (u : UniformUpToSign ε (symmetrize μ ^ m)) (small : ε < 1)
    (hm : (m:ℝ) ≤ (n:ℝ)^b) (hb : 10001/10000 ≤ b)
    (p : (10001/10000+b)/2+1/10000 ≤ c) :
    diam S ≤ (n:ℝ)^c*r := by
  have : IsSimpleGroup (A n) := simple (by have := hn.size;omega)
  have one : μ.ex sgn = 1 := by
    rw [←μ.ex_const 1]
    apply μ.ex_congr_support
    intro g hg
    obtain ⟨v,_,rfl⟩ := support g hg
    exact sgn_of_even v.property
  apply (diam_le_iff gen (by positivity)).mpr
  intro a
  have hit := even_hit u small (parity one m) a
  obtain ⟨v,hv,e⟩ := reach_quick hn hr support hit hm (entropy hn) hb p
  rw [smul_eq_mul,mul_one] at e
  exact (Subtype.ext e : v = a) ▸ hv

end Diameter250.Walk
