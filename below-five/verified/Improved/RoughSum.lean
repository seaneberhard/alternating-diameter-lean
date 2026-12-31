import Reduction.Groups
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Harmonic weight of integers without small prime factors

Multiply each remaining factor by every number up to H. None of the products
coincide, which saves a factor log H in the contribution of slot zero.
-/
noncomputable section
open Classical Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {t H : ℕ}

def mass (t : ℕ) : ℝ := ∑ i ∈ Ioc 0 t, (i:ℝ)⁻¹

lemma mass_step (t : ℕ) : mass (t+1) = mass t + ((t:ℝ)+1)⁻¹ := by
  unfold mass
  rw [sum_Ioc_succ_top (Nat.zero_le t),Nat.cast_add,Nat.cast_one]

lemma mass_lo (t : ℕ) : log ((t:ℝ)+1) ≤ mass t := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    rw [mass_step,Nat.cast_succ]
    have a := Real.log_le_sub_one_of_pos
      (show (0:ℝ) < ((t:ℝ)+1+1)/(t+1) by positivity)
    rw [log_div (by positivity) (by positivity),add_div,div_self (by positivity),
      one_div] at a
    linarith only [ih,a]

lemma mass_hi (t : ℕ) : mass t ≤ 1 + log (t:ℝ) := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    rw [mass_step,Nat.cast_succ]
    by_cases h : t=0
    · simp [h,mass]
    have p : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
    have a := Real.log_le_sub_one_of_pos (show (0:ℝ)<t/((t:ℝ)+1) by positivity)
    rw [log_div p.ne' (by positivity)] at a
    have b : (t:ℝ)/(t+1)-1 = -((t:ℝ)+1)⁻¹ := by field_simp;ring
    rw [b] at a
    linarith only [a,ih]

open Classical in
def rest (H t : ℕ) := (Ioc 0 t).filter (Rough H)

lemma mass_rest (H t : ℕ) :
    mass H * (∑ z ∈ rest H t, (z:ℝ)⁻¹) ≤ mass (H*t) := by
  let f : ℕ × ℕ → ℕ := fun p => p.1*p.2
  let D := Ioc 0 H ×ˢ rest H t
  have h : Set.InjOn f (D : Set (ℕ × ℕ)) := by
    rintro ⟨a,x⟩ ha ⟨b,y⟩ hb e
    obtain ⟨ha,hx⟩ := mem_product.mp ha
    obtain ⟨hb,hy⟩ := mem_product.mp hb
    obtain ⟨rfl,rfl⟩ := recover (mem_filter.mp hx).2 (mem_filter.mp hy).2 ha hb e
    rfl
  have sub : D.image f ⊆ Ioc 0 (H*t) := by
    intro i hi
    obtain ⟨⟨a,z⟩,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hz⟩ := mem_product.mp hm
    rw [mem_Ioc] at ha
    have e := mem_Ioc.mp (mem_filter.mp hz).1
    exact mem_Ioc.mpr ⟨Nat.mul_pos ha.1 e.1,Nat.mul_le_mul ha.2 e.2⟩
  unfold mass
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  rw [sum_image h]
  unfold D
  rw [sum_product,sum_mul]
  simp only [f,Nat.cast_mul,mul_inv,mul_sum,le_refl]

end Diameter250.Cover
