import Improved.Bin
import Improved.RoughRow
import Improved.RoughSum

/-!
# The three cases for pairs of large prime factors
-/
noncomputable section
open Classical Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {t H A Q i j p q z u v : ℕ}

def modulus (Q A t i j z : ℕ) := Q*(batch A t i * batch A t j * z)

def mainPairs (Q A t : ℕ) := (Ioc 0 t).biUnion fun j =>
  (row t A j).image fun y => modulus Q A t y.1 j y.2

def firstZero (Q H A t : ℕ) := (rest H t).biUnion fun z =>
  (Ioc 0 (t/(H*A*z))).image fun j => modulus Q A t 0 j z

def bothZero (Q H A t : ℕ) :=
  (Ioc 0 (t/(H*H))).image fun z => modulus Q A t 0 0 z

def paired (Q H A t : ℕ) := mainPairs Q A t ∪ firstZero Q H A t ∪ bothZero Q H A t

def solo (Q A t : ℕ) :=
  (range (t/(2*A)+1)).image fun i => Q*batch (2*A) t i

lemma main_number (hA : 0 < A) (Q t : ℕ) :
    (A:ℝ)^2 * (mainPairs Q A t).card ≤ t * mass t := by
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le)
    (by positivity : 0 ≤ (A:ℝ)^2))
  rw [Nat.cast_sum,mul_sum,mass,mul_sum]
  apply sum_le_sum
  intro j hj
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (by positivity : 0 ≤ (A:ℝ)^2))
  have p := (mem_Ioc.mp hj).1
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have e : ((row t A j).card:ℝ) * A * (j*A) ≤ t := by exact_mod_cast row_bound p hA
  linarith only [e]

lemma first_number (Q H A t : ℕ) :
    (H:ℝ)*A*(firstZero Q H A t).card ≤ t * ∑ z ∈ rest H t, (z:ℝ)⁻¹ := by
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le)
    (by positivity : 0 ≤ (H:ℝ)*A))
  rw [Nat.cast_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro z hz
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (by positivity : 0 ≤ (H:ℝ)*A))
  have p := (mem_Ioc.mp (mem_filter.mp hz).1).1
  rw [Nat.card_Ioc,Nat.sub_zero,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have e : (H:ℝ)*A*z*((t/(H*A*z):ℕ):ℝ) ≤ t := by exact_mod_cast Nat.mul_div_le t (H*A*z)
  linarith only [e]

lemma both_number (Q H A t : ℕ) :
    (H:ℝ)^2 * (bothZero Q H A t).card ≤ t := by
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (by positivity : 0 ≤ (H:ℝ)^2))
  rw [Nat.card_Ioc,Nat.sub_zero,sq]
  exact_mod_cast Nat.mul_div_le t (H*H)

lemma solo_number (Q A t : ℕ) :
    (2:ℝ)*A*(solo Q A t).card ≤ t+2*A := by
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (by positivity : 0 ≤ (2:ℝ)*A))
  rw [card_range, Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact add_le_add (by exact_mod_cast Nat.mul_div_le t (2*A)) le_rfl

lemma slot_case (hH : 0 < H) (hA : 0 < A)
    (hp : H < p) (hpq : p ≤ q) (hz : 0 < z)
    (hr : ∀ r, r.Prime → r ∣ z → q ≤ r) (size : p*q*z ≤ t) :
    modulus Q A t (slot A p) (slot A q) z ∈ paired Q H A t := by
  have pp : 0 < p := hH.trans hp
  have pq : 0 < q := pp.trans_le hpq
  have hi := slot_lt (A:=A) pp
  have hj := slot_lt (A:=A) pq
  have ij := slot_mono (A:=A) hpq
  have dt : z ≤ t := (Nat.le_mul_of_pos_left z (Nat.mul_pos pp pq)).trans size
  have qt : q ≤ t := (Nat.le_mul_of_pos_left q pp).trans
    ((Nat.le_mul_of_pos_right _ hz).trans size)
  have jt : slot A q ≤ t := (Nat.le_mul_of_pos_right _ hA).trans (hj.le.trans qt)
  by_cases y : slot A q = 0
  · have e := (show slot A p = 0 by omega)
    rw [y,e]
    apply mem_union_right
    have b : z ≤ t/(H*H) := by
      rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp.le (hp.le.trans hpq))).trans size
    exact mem_image.mpr ⟨z,mem_Ioc.mpr ⟨hz,b⟩,rfl⟩
  apply mem_union_left
  by_cases x : slot A p = 0
  · rw [x]
    apply mem_union_right
    have r : Rough H z := fun a ha h => hp.trans_le (hpq.trans (hr a ha h))
    have b : slot A q ≤ t/(H*A*z) := by
      rw [Nat.le_div_iff_mul_le (by positivity),show slot A q * (H*A*z)=H*(slot A q*A)*z by ring]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp.le hj.le)).trans size
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,dt⟩,r⟩,
      mem_image.mpr ⟨_,mem_Ioc.mpr ⟨Nat.pos_of_ne_zero y,b⟩,rfl⟩⟩
  apply mem_union_left
  refine mem_biUnion.mpr ⟨slot A q,mem_Ioc.mpr ⟨by omega,jt⟩,
    mem_image.mpr ⟨(slot A p,z),in_row.mpr ⟨⟨by omega,ij⟩,⟨hz,dt⟩,?_,?_⟩,rfl⟩⟩
  · exact fun a ha h => hj.trans_le (hr a ha h)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi.le hj.le)).trans size

end Diameter250.Cover
