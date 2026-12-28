import Six.MomentArrow
import Six.MomentDisintegrate

/-!
# Conditioning a pair of tuples on its common fixed letters

Paper, lines 397–407. Expand the square, then fix the exact set D and the ordered
image of its letters. An assignment hitting R contributes zero by avoidance.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading
open Six.MomentArrow Six.MomentDisintegrate
open scoped Classical
namespace Six.MomentSplit
variable {n q p k : ℕ} {C : Finset (A n)} {ν : Law C}
  (P R : Tuples n p) (u : Tuples n q → ℝ) (T : Equiv.Perm (Fin n))

abbrev Pair (n q : ℕ) := Tuples n q × Tuples n q

def common (z : Pair n q) := loops T (univ.image z.1 ∩ univ.image z.2)

def pairTerm (z : Pair n q) (v : A n) :=
  u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))

def fibre (D : Finset (Fin n)) (ν : Law C) :=
  ∑ z : Pair n q with common T z = D,
    ν.mean (fun v => bit (v • R = P) * pairTerm u T z v)

theorem expand (ν : Law C) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) =
      ∑ D ∈ (loops T univ).powerset, fibre P R u T D ν := by
  have maps : ∀ z ∈ (univ : Finset (Pair n q)), common T z ∈ (loops T univ).powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset_filter _ (subset_univ _))
  have h (v : A n) :
      bit (v • R = P) * (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2 =
        ∑ z : Pair n q, bit (v • R = P) * pairTerm u T z v := by
    rw [Fintype.sum_prod_type,sq,sum_mul]
    simp only [pairTerm,mul_sum]
  simp_rw [h]
  rw [ν.linear_sum univ (fun z v => bit (v • R = P) * pairTerm u T z v)]
  exact (sum_fiberwise_of_maps_to maps _).symm

theorem fibre_zero (ν : Law C) (off : Avoids P u)
    (D : Finset (Fin n)) (hit : ¬ ∀ i, R i ∉ D) : fibre P R u T D ν = 0 := by
  unfold fibre
  push Not at hit
  obtain ⟨i,hi⟩ := hit
  refine sum_eq_zero fun z hz => ?_
  rw [← (mem_filter.mp hz).2] at hi
  obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp (mem_filter.mp hi).1).1
  refine (ν.congr fun v _ => ?_).trans (ν.const 0)
  by_cases h : v • R = P
  · have hu : u (v • z.1) = 0 := by
      by_contra bad
      apply off _ bad i j
      rw [← h]
      exact congrArg v.val hj.symm
    simp only [pairTerm,hu,zero_mul,mul_zero]
  · rw [bit_no h,zero_mul]

theorem fibre_large (ν : Law C) (D : Finset (Fin n)) (large : q < D.card) :
    fibre P R u T D ν = 0 := by
  refine sum_eq_zero fun z hz => ?_
  have sub : common T z ⊆ univ.image z.1 :=
    (filter_subset _ _).trans inter_subset_left
  rw [(mem_filter.mp hz).2] at sub
  exact (large.not_ge ((card_le_card sub).trans_eq (image_card _))).elim

theorem split (ν : Law C) (D : Finset (Fin n)) (dis : ∀ i, R i ∉ D) :
    fibre P R u T D ν = ∑ Y : Tuples n D.card with Apart P Y,
      ∑ z : Pair n q with common T z = D,
        ν.mean (fun v => bit (v • R = P ∧ v • listed D = Y) * pairTerm u T z v) := by
  unfold fibre
  rw [sum_comm (s := univ.filter (fun Y : Tuples n D.card => Apart P Y))]
  refine sum_congr rfl fun z _ => ?_
  rw [← ν.linear_sum _ (fun Y v => bit (v • R = P ∧ v • listed D = Y) * pairTerm u T z v)]
  apply ν.congr
  intro v _
  by_cases hv : v • R = P
  · have valid : Apart P (v • listed D) := by
      rw [← hv]
      intro i j he
      exact apart_listed dis i j (v.val.injective he)
    rw [sum_eq_single_of_mem (v • listed D) (mem_filter.mpr ⟨mem_univ _,valid⟩)]
    · simp only [hv,true_and]
    · intro Y _ hY
      rw [bit_no (fun h => hY h.2.symm),zero_mul]
  · rw [bit_no hv,zero_mul]
    exact (sum_eq_zero fun _ _ => by rw [bit_no (fun h => hv h.1),zero_mul]).symm
