import Ten.Cube
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted concentration on a coset of an elementary abelian group

Choose each new point among those still compatible with the previous ones
and outside the old coset. This direct averaging loses a factor linear in
the number of doublings, even when the distribution has atoms.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Involution
variable {G : Type*} [Group G] (w : G → ℝ) (F : Finset G)
    (hw : ∀ x, 0 ≤ w x)

def mass (S : Finset G) := ∑ x ∈ S, w x

def bad (x : G) := mass w (F.filter (fun y => ¬Good x y))
def pairs := ∑ x ∈ F, w x * bad w F x

/-- A can be any common upper bound on the mass of an elementary coset. -/
def Cap (A : ℝ) : Prop := ∀ (x : G) (H : Finset G), Cube H →
    mass w (F.filter (fun y => x⁻¹*y ∈ H)) ≤ A

include hw
omit [Group G] in
lemma mono_mass {S R : Finset G} (h : S ⊆ R) : mass w S ≤ mass w R :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

lemma bad_nonneg (x : G) : 0 ≤ bad w F x :=
  sum_nonneg (fun y _ => hw y)

lemma pairs_nonneg : 0 ≤ pairs w F :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (bad_nonneg w F hw x)

lemma retain {S : Finset G} (s : S ⊆ F) (x : G) :
    mass w S - bad w F x ≤ mass w (S.filter (Good x)) := by
  have eq := sum_filter_add_sum_filter_not S (Good x) w
  have le := mono_mass w hw (show S.filter (fun y => ¬ Good x y) ⊆
    F.filter (fun y => ¬ Good x y) from filter_subset_filter _ s)
  unfold bad mass at *
  linarith

lemma pick {S : Finset G} (s : S ⊆ F) {ε : ℝ}
    (h : pairs w F < mass w S * ε) : ∃ x ∈ S, bad w F x < ε := by
  by_contra! high
  refine h.not_ge ?_
  unfold mass pairs
  rw [sum_mul]
  exact (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (high x hx) (hw x)).trans
    (sum_le_sum_of_subset_of_nonneg s fun x _ _ => mul_nonneg (hw x) (bad_nonneg w F hw x))

variable {A ε : ℝ} (ha : 0 ≤ A) (cap : Cap w F A) (he : 0 ≤ ε)
    (few : pairs w F < (mass w F / 2 - A) * ε)

include ha cap he few in
theorem stages (j : ℕ) (room : (j+1:ℝ) * ε ≤ mass w F / 2) :
    ∃ (x : G) (H S : Finset G), Cube H ∧ H.card = 2^j ∧ S ⊆ F ∧
      mass w F - (j+1:ℝ)*ε ≤ mass w S ∧
      ∀ y ∈ S, Good x y ∧ ∀ a ∈ H, Commute (x⁻¹*y) a := by
  induction j with
  | zero =>
    have hf : 0 ≤ mass w F := sum_nonneg (fun i _ => hw i)
    obtain ⟨x,_,hx⟩ := pick w F hw (Subset.refl F) (few.trans_le
      (mul_le_mul_of_nonneg_right (by linarith only [hf,ha]) he))
    refine ⟨x,{1},F.filter (Good x),start,by simp,filter_subset _ _,?_,?_⟩
    · simpa using (sub_le_sub_left hx.le (mass w F)).trans (retain w F hw (Subset.refl F) x)
    intro y hy
    refine ⟨(mem_filter.mp hy).2,?_⟩
    intro a ha'
    rw [mem_singleton.mp ha']
    exact Commute.one_right _
  | succ j ih =>
    rw [Nat.cast_succ] at room ⊢
    obtain ⟨x,H,S,hg,cardh,s,u,ok⟩ := ih (by linarith)
    let T := S.filter (fun y => x⁻¹*y ∉ H)
    have extra : mass w F / 2 - A ≤ mass w T := by
      have h₁ := mono_mass w hw (filter_subset_filter (fun y => x⁻¹*y ∈ H) s)
      have h₂ := h₁.trans (cap x H hg)
      have h₃ := sum_filter_add_sum_filter_not S (fun y => x⁻¹*y ∈ H) w
      unfold T
      unfold mass at *
      linarith only [u,room,h₂,h₃,he]
    obtain ⟨y,hy,by'⟩ := pick w F hw (show T ⊆ F from (filter_subset _ _).trans s)
        (few.trans_le (mul_le_mul_of_nonneg_right extra he))
    obtain ⟨hy',out⟩ := mem_filter.mp hy
    obtain ⟨good,central⟩ := ok y hy'
    refine ⟨x,grow H (x⁻¹*y),S.filter (Good y),hg.enlarge good central,?_,
      (filter_subset _ _).trans s,?_,?_⟩
    · rw [grow_card hg out,cardh,pow_succ']
    · linarith only [retain w F hw s y,u,by']
    intro z hz
    obtain ⟨hz',g'⟩ := mem_filter.mp hz
    obtain ⟨good',central'⟩ := ok z hz'
    exact ⟨good', grow_central central' (compatible good good' g').symm⟩

include ha cap in
/-- The group size bounds the number of available doublings. -/
theorem fibre [Fintype G] (k : ℕ) (size : Fintype.card G < 2^k) :
    mass w F ^ 2 ≤ 2 * A * mass w F + 4 * ((k:ℝ)+1) * pairs w F := by
  by_contra! h
  let e := mass w F / (2 * ((k:ℝ)+1))
  have hf : 0 ≤ mass w F := sum_nonneg (fun i _ => hw i)
  have pos : 0 ≤ e := by unfold e; positivity
  have h₁ : pairs w F < (mass w F / 2 - A) * e := by
    unfold e
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith
  have h₂ : ((k:ℝ)+1) * e ≤ mass w F / 2 := by
    unfold e
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    apply le_of_eq
    ring
  obtain ⟨_,H,_,_,c,_⟩ := stages w F hw ha cap pos h₁ k h₂
  exact size.not_ge (c ▸ card_le_univ H)

end Ten.Involution
end
#print axioms Ten.Involution.stages
#print axioms Ten.Involution.fibre
