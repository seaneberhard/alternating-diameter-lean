import Improved.PrimorialBound
import Reduction.Groups
import Mathlib.NumberTheory.Primorial

/-!
# Consecutive batches of primes

Sort the primes by the logarithm of the product up through that prime,
in bins of width (fee A) log 4. Each product is at most 4^(fee A) times *any*
prime it serves, and the primes in bin i are all larger than i A.
-/
noncomputable section
open Finset Babai.Lengths
namespace Diameter250.Cover
variable {A t i p q u v : ℕ}

def slot (A p : ℕ) := Nat.log (4^(fee A)) (primorial p)
def tray (A t i : ℕ) := (Ioc 0 t).filter (fun p => p.Prime ∧ slot A p = i)
def batch (A t i : ℕ) := ∏ p ∈ tray A t i, p

lemma slot_mono (h : p ≤ q) : slot A p ≤ slot A q :=
  Nat.log_mono_right (primorial_mono h)

lemma slot_lt (hp : 0 < p) : slot A p * A < p := by
  exact below_fee hp (Nat.pow_log_le_self _ (primorial_pos p).ne')

lemma slot_small (hA : 0 < A) (hp : 0 < p) (ht : p ≤ t) : slot A p ≤ t/A :=
  (Nat.le_div_iff_mul_le hA).mpr ((slot_lt hp).le.trans ht)

lemma serve_batch (_ha : 0 < A) (hp : p.Prime) (ht : p ≤ t) :
    0 < batch A t (slot A p) ∧ p ∣ batch A t (slot A p) ∧
    batch A t (slot A p) ≤ 4^(fee A) * p := by
  let T := tray A t (slot A p)
  have h : p ∈ T := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,ht⟩,hp,rfl⟩
  refine ⟨prod_pos (fun _ hx => (mem_filter.mp hx).2.1.pos),dvd_prod_of_mem _ h,?_⟩
  have ne : T.Nonempty := ⟨p,h⟩
  let x := T.min' ne
  let y := T.max' ne
  have h1 := T.min'_mem ne
  have h2 := T.max'_mem ne
  have xi : slot A x = slot A p := (mem_filter.mp h1).2.2
  have yi : slot A y = slot A p := (mem_filter.mp h2).2.2
  have xy : x ≤ y := T.le_max' x h1
  have lo : (4^(fee A))^(slot A p) ≤ primorial x := by
    rw [←xi]; exact Nat.pow_log_le_self _ (primorial_pos x).ne'
  have hi : primorial y < (4^(fee A))^(slot A p)*4^(fee A) := by
    rw [←yi,←pow_succ]
    exact Nat.lt_pow_succ_log_self (one_lt_pow₀ (by decide : (1:ℕ)<4) (fee_positive A).ne') _
  have sub : T.erase x ⊆ (Ico (x+1) (x+(y-x)+1)).filter Nat.Prime := by
    intro r hr
    obtain ⟨hne,hr⟩ := mem_erase.mp hr
    have lo : x ≤ r := T.min'_le r hr
    have hi : r ≤ y := T.le_max' r hr
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),(mem_filter.mp hr).2.1⟩
  have dv := prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) sub
  have lower : primorial x * (∏ p ∈ T.erase x, p) ≤ primorial y := by
    apply Nat.le_of_dvd (primorial_pos y)
    have hh := primorial_add x (y-x)
    rw [Nat.add_sub_of_le xy] at hh dv
    rw [hh]
    exact Nat.mul_dvd_mul_left _ dv
  have bd : ∏ p ∈ T.erase x, p ≤ 4^(fee A) :=
    le_of_mul_le_mul_left
      (((Nat.mul_le_mul_right _ lo).trans lower).trans hi.le)
      (by positivity : 0 < (4^(fee A))^(slot A p))
  change (∏ p ∈ T, p) ≤ _
  rw [←prod_erase_mul T _ h1]
  exact Nat.mul_le_mul bd (T.min'_le p h)

attribute [irreducible] slot

end Diameter250.Cover
