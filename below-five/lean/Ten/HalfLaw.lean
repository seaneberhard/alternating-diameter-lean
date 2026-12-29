import Ten.LawMatrix
import Ten.PowerStep

/-!
# Half of a walk with steps of the form P⁻¹ P

For each positive m we give a law whose independent quotient
has exactly the matrix of the m-step walk. All the half laws
inherit the coset bound of P, including when m is odd.
-/

open Finset Equiv Matrix
open scoped Classical
noncomputable section
namespace Ten.Law
open Ten.Involution

section
variable {G : Type*} [Group G] [Fintype G] (p : Law G)

def power : ℕ → Law G
  | 0 => unitLaw G
  | m+1 => p.prod (power m)

def halfLaw (m : ℕ) : Law G :=
  if m % 2 = 0 then p.gram.power (m/2)
  else p.prod (p.gram.power (m/2))

theorem half_even (k : ℕ) : p.halfLaw (k+k) = p.gram.power k := by
  rw [halfLaw,ite_eq_left (show (k+k)%2 = 0 by omega),show (k+k)/2 = k by omega]

theorem half_odd (k : ℕ) : p.halfLaw (k+k+1) = p.prod (p.gram.power k) := by
  rw [halfLaw,ite_eq_right (show (k+k+1)%2 ≠ 0 by omega),show (k+k+1)/2 = k by omega]

theorem half_cap {A : ℝ} (ha : 0 ≤ A) (cap : cosetBound p.w A)
    {m : ℕ} (hm : 0 < m) : cosetBound (p.halfLaw m).w A := by
  unfold halfLaw
  split
  · rename_i he
    obtain ⟨k,hk⟩ : ∃ k, m/2 = k+1 := ⟨m/2-1,by omega⟩
    rw [hk,power]
    exact cap_left _ _ ha (cap_right _ _ ha cap)
  · exact cap_left _ _ ha cap

end

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} (p : Law H) (t : ℕ)

theorem op_power (k : ℕ) : (p.power k).op t = p.op t ^ k := by
  induction k with
  | zero => rw [power,op_unit,pow_zero]
  | succ k ih => rw [power,op_prod,ih,pow_succ']

theorem half_op (m : ℕ) : (p.halfLaw m).gram.op t = (p.gram.op t)^m := by
  have h (k : ℕ) : ((p.gram.op t)^k)ᴴ = (p.gram.op t)^k := ((op_pos p t).pow k).isHermitian
  obtain ⟨k,hk⟩ : ∃ k, m = k+k ∨ m = k+k+1 := ⟨m/2,by omega⟩
  rcases hk with rfl|rfl
  · rw [half_even,op_gram,op_power,h,pow_add]
  · rw [half_odd,op_gram,op_prod,conjTranspose_mul,op_power,h,Matrix.mul_assoc,
      ← Matrix.mul_assoc (p.op t)ᴴ,← op_gram,← pow_succ',← pow_add]
    rw [Nat.add_assoc]

theorem half_trace (m : ℕ) :
    Twist.traceAt p.gram.w (fun x : H => x.val) t m =
      moment H (p.halfLaw m).w t := by
  rw [Twist.traceAt,← gram_trace,half_op]
  congr 10
  exact Subsingleton.elim _ _

end Ten.Law

#print axioms Ten.Law.half_cap
#print axioms Ten.Law.half_trace
