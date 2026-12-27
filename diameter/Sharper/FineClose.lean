import Improved.Close

/-!
A finer terminal comparison for exponent five. The large-n condition in
Improved.Scale absorbs both the factorial logarithm and the factor four
in the short-word estimate, with the same walk and support radius.
-/
noncomputable section
open Real Equiv Finset GroupDiameter Vtlean.NonVN Vtlean.FiniteSimple Babai.Alt
namespace Diameter250.Faster.Independent.FineClose

variable {n m : ℕ} {S : Finset (A n)} {r ε a b c H : ℝ} {μ : Law (Perm (Fin n))}

lemma entropy (hn : Room n) : log (n.factorial:ℝ) ≤ (n:ℝ)^(10000001/10000000:ℝ) := by
  have pos : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have t := log_le_log pos (Nat.cast_le.mpr (Nat.factorial_le_pow n))
  rw [Nat.cast_pow,log_pow] at t
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have pow := hn.power (by norm_num : (1:ℝ) + 1/10^12 ≤ 10000001/10000000)
  rw [rpow_one,mul_comm] at pow
  exact t.trans ((mul_le_mul_of_nonneg_left
    (le_self_pow₀ L (by decide : (10:ℕ) ≠ 0)) hn.pos.le).trans pow)

lemma fare (hn : Room n) (hm : (m:ℝ) ≤ (n:ℝ)^b) (hH : H ≤ (n:ℝ)^a)
    (p : (a+b)/2+1/10000000 ≤ c) :
    (m:ℝ)*(2*((n:ℝ)^((a-b)/2))^2)+2*H ≤ (n:ℝ)^((a-b)/2)*(n:ℝ)^c := by
  have np := hn.pos
  have four : 4 ≤ log (n:ℝ)^10 :=
    (show 4 ≤ log (n:ℝ) by linarith only [hn.L]).trans
      (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  have eq : (n:ℝ)^b * ((n:ℝ)^((a-b)/2))^2 = (n:ℝ)^a := by
    rw [sq,← rpow_add np,← rpow_add np,show b+((a-b)/2+(a-b)/2)=a by ring]
  calc
    _ ≤ (n:ℝ)^b*(2*((n:ℝ)^((a-b)/2))^2)+2*(n:ℝ)^a := by gcongr
    _ = 4*(n:ℝ)^a := by linarith only [eq]
    _ ≤ log (n:ℝ)^10 * (n:ℝ)^a := mul_le_mul_of_nonneg_right four (by positivity)
    _ ≤ (n:ℝ)^((a-b)/2+c) := hn.power (by linarith only [p])
    _ = _ := rpow_add np _ _

theorem cover (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 0 ≤ r)
    (support : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    (u : UniformUpToSign ε (symmetrize μ ^ m)) (small : ε < 1)
    (hm : (m:ℝ) ≤ (n:ℝ)^b) (hb : 10000001/10000000 ≤ b)
    (p : (10000001/10000000+b)/2+1/10000000 ≤ c) :
    diam S ≤ (n:ℝ)^c*r := by
  have : IsSimpleGroup (A n) := simple (by have := hn.size; omega)
  have one : μ.ex sgn = 1 := by
    rw [← μ.ex_const 1]
    apply μ.ex_congr_support
    intro g hg
    obtain ⟨v,_,rfl⟩ := support g hg
    exact sgn_of_even v.property
  apply (diam_le_iff gen (by positivity)).mpr
  intro x
  have hit := Walk.even_hit u small (Walk.parity one m) x
  have smallZ : (n:ℝ)^((10000001/10000000-b)/2) ≤ 1 :=
    (rpow_le_rpow_of_exponent_le hn.one.le
      (show (10000001/10000000-b)/2 ≤ 0 by linarith only [hb])).trans_eq (rpow_zero _)
  obtain ⟨v,hv,e⟩ := Walk.short_word hr support hit
    (rpow_pos_of_pos hn.pos _) smallZ (fare hn hm (entropy hn) p)
  rw [smul_eq_mul,mul_one] at e
  exact (Subtype.ext e : v = x) ▸ hv

theorem cover_three (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 0 ≤ r)
    (support : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    (u : UniformUpToSign ε (symmetrize μ ^ m)) (small : ε < 1)
    (hm : (m:ℝ) ≤ (n:ℝ)^(4999998/1000000:ℝ)) :
    diam S ≤ (n:ℝ)^(3:ℝ)*r :=
  cover hn gen hr support u small hm (by norm_num) (by norm_num)

end Diameter250.Faster.Independent.FineClose
end
