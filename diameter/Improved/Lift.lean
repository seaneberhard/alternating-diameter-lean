import Improved.FourRadius

/-!
# Accounting for words in the stabilizer
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

open Equiv Perm
namespace Active
variable {I : Finset (Fin n)} (e : Active I m)

def short (S : Finset (A n)) := e.restrictSet (ball S (2*anchor S))

lemma large_word {g : A m} (h : g ∈ e.short S) : e.extend g ∈ ball S (2*anchor S) :=
  (e.restrict_iff).mp h

lemma product (w : List (A m)) (h : ∀ a ∈ w, a ∈ e.short S ∨ a⁻¹ ∈ e.short S) :
    e.extend w.prod ∈ ball S ((w.length:ℝ)*(2*anchor S)) := by
  have h0 := anchor_nonneg S
  induction w with
  | nil => rw [List.prod_nil,map_one];exact one_ball _ _
  | cons a w ih =>
    rw [List.forall_mem_cons] at h
    have ha : e.extend a ∈ ball S (2*anchor S) := by
      rcases h.1 with l|l
      · exact e.large_word l
      simpa only [map_inv,inv_inv] using mem_ball_inv (e.large_word l)
    rw [List.prod_cons,map_mul,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact mem_ball_mul (by positivity) (by positivity) ha (ih h.2)

lemma words {g : A m} (_hn : Tall n) (le : m ≤ n) (rad : Tri.cost S ≤ r)
    (h : g ∈ ball (e.short S) ((m:ℝ)*2)) : e.extend g ∈ ball S r := by
  obtain ⟨w,hw,cap,rfl⟩ := (mem_ball_iff (by positivity)).mp h
  apply ball_mono _ (e.product w hw)
  apply le_trans _ rad
  have u : (m:ℝ) ≤ n := Nat.cast_le.mpr le
  have h0 := anchor_nonneg S
  calc
    _ ≤ (n:ℝ)*2*(2*anchor S) :=
      mul_le_mul_of_nonneg_right (cap.trans (mul_le_mul_of_nonneg_right u (by norm_num)))
        (by positivity)
    _ = (n:ℝ)*(2*(2*anchor S)) := mul_assoc _ _ _
    _ ≤ Tri.cost S := by
      unfold Tri.cost
      exact le_add_of_nonneg_left (by positivity)

lemma pin_cost (hn : Tall n) (hm : Tall m) (le : m ≤ n) (small : I.card ≤ stop n)
    {T : Finset (Fin m)} (cap : (T.card:ℝ) < log (m:ℝ)^(151/100:ℝ)) :
    ((I ∪ T.image e.letter).card:ℝ)*log (n:ℝ) < log (n:ℝ)^(257/100:ℝ) := by
  have l := hn.plus
  have p := rpow_pos_of_pos l (151/100)
  have a : (I.card:ℝ) ≤ log (n:ℝ)^(151/100:ℝ) := by
    apply le_trans (by linarith only [Nat.cast_le (α:=ℝ) |>.mpr small,short_stop hn,l] :
        (I.card:ℝ) ≤ log (n:ℝ))
    exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le (by linarith only [hn.L])
      (by norm_num))
  have b := cap.trans_le (rpow_le_rpow hm.plus.le (log_le_log hm.pos (Nat.cast_le.mpr le))
    (by norm_num))
  have c : ((I ∪ T.image e.letter).card:ℝ) ≤ 2 * log (n:ℝ)^(151/100:ℝ) := by
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add,card_image_of_injective _ e.injective_letter]
    linarith only [a,b]
  have d : 2 < log (n:ℝ)^(6/100:ℝ) := by
    rw [←log_lt_log_iff (by norm_num) (by positivity),log_rpow l]
    linarith only [hn.deep,log_two_lt_d9]
  apply (mul_le_mul_of_nonneg_right c l.le).trans_lt
  apply (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right d p) l).trans_le
  rw [←rpow_add l,←rpow_add_one l.ne',show (6:ℝ)/100+151/100+1 = 257/100 by norm_num]

theorem escape (hn : Tall n) (hm : Tall m) (le : m ≤ n) (small : I.card ≤ stop n)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) :
    ShortEscape (e.short S) := by
  intro T cap
  obtain ⟨g,hg,ne,p⟩ := nontrivial_fixer (by have := hn.size;omega) (anchor_nonneg S) rfl
    ((e.pin_cost hn hm le small cap).trans_le (anchor_volume v))
  have u := e.undo (v:=g) (fun i hi => p i (mem_union_left _ hi))
  have h : e.project g ∈ e.short S := e.restrict_iff.mpr (by rwa [u])
  refine ⟨e.project g, subset_ball (by norm_num) h, ?_,?_⟩
  · intro i hi
    apply e.injective_letter
    rw [←e.extends_on,u]
    exact p _ (mem_union_right _ (mem_image_of_mem _ hi))
  have a := e.support (e.project g)
  rw [u] at a
  have hg' : g ∈ ball S (2*(n:ℝ)) :=
    ball_mono (mul_le_mul_of_nonneg_left (anchor_le hn S) (by norm_num)) hg
  exact le.trans_lt ((far g hg' ne).trans_le (Nat.mul_le_mul_left _ a))

end Active
end Diameter250.Initial
