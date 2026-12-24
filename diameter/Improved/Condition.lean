import Improved.Active

/-!
# Keeping four queries after conditioning on a common prefix
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

open Equiv Perm
namespace Active
variable {I : Finset (Fin n)} (e : Active I m)
open Build
variable {T : Finset (Fin m)} {D : Sym m → Fin m → ℝ} {x y : Fin m}

def weight (D : Sym m → Fin m → ℝ) (x : Fin m) (σ : Sym n) :=
  mask I σ * D (e.drop σ) (e.drop σ x)

lemma agree (read : Pair.Reads T D) {σ τ : Sym n}
    (a : ∀ i ∈ I ∪ T.image e.letter, σ i = τ i) (b : σ (e.letter x) = τ (e.letter y)) :
    e.weight D x σ = e.weight D y τ := by
  have q (i) (hi : i ∈ I) := a i (mem_union_left _ hi)
  unfold weight
  rw [mask_query I _ _ q]
  by_cases h : ∀ i ∈ I, τ i = i
  · have p := fun i hi => (q i hi).trans (h i hi)
    have eq {u v : Fin m} (r : σ (e.letter u) = τ (e.letter v)) : e.drop σ u = e.drop τ v :=
      e.injective_letter ((e.drop_on p u).trans (r.trans (e.drop_on h v).symm))
    rw [read _ _ (fun i hi => eq (a _ (mem_union_right _ (mem_image_of_mem _ hi)))),eq b]
  rw [mask,bit_no h,zero_mul,zero_mul]

lemma law_same (read : Pair.Reads T D) (hx : x ∉ T) (hy : y ∉ T) :
    (randomPerm n).mean (e.weight D x) = (randomPerm n).mean (e.weight D y) := by
  have off (i : Fin m) (hi : i ∉ T) : e.letter i ∉ I ∪ T.image e.letter := by
    intro h
    rcases mem_union.mp h with h | h
    · exact e.free _ h
    obtain ⟨a,ha,f⟩ := mem_image.mp h
    exact hi (e.injective_letter f ▸ ha)
  refine Eq.trans ?_ (Pair.right_shift (swap (e.letter y) (e.letter x)) (e.weight D y))
  apply Babai.Law.congr
  intro σ _
  symm
  apply e.agree read (Pair.swap_fixed (off _ hy) (off _ hx) σ)
  rw [Perm.mul_apply,swap_apply_left]

lemma query (read : Pair.Reads T D) (i : Fin m) :
    Queries (insert (e.letter i) (I ∪ T.image e.letter)) (e.weight D i) :=
  fun _ _ a => e.agree read (fun _ hj => a _ (mem_insert_of_mem hj)) (a _ (mem_insert_self _ _))

def restrictSet (B : Finset (A n)) := univ.filter (fun v => e.extend v ∈ B)

@[simp] lemma restrict_iff {v : A m} {B : Finset (A n)} :
    v ∈ e.restrictSet B ↔ e.extend v ∈ B := by simp [restrictSet]

theorem sampling (hn : Tall n) (hm : Tall m) (le : m ≤ n)
    (size : I.card+4 ≤ k) (mix : Level S r k) :
    ∃ ν : Babai.Law (e.restrictSet (ball S r)), Sample ν (fine m) := by
  classical
  obtain ⟨room,μ,h⟩ := mix
  have p : 0 < μ.prob (fun v => Pins v I) := by
    have a := (abs_le.mp (query_diff h room (by omega : I.card ≤ k) (mask_query I)
      (fun _ => bit_pos _))).1
    have b := precision_lt (by omega : 1 ≤ k) (by omega : 2 ≤ n)
    change 0 < μ.mean (fun w => mask I w.val)
    linarith only [a,mul_lt_mul_of_pos_right b (mask_pos I)]
  have good : ∀ v ∈ (ball S r).filter (fun v => Pins v I), e.project v ∈ e.restrictSet (ball S r) := by
    intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    rwa [e.restrict_iff,e.undo b]
  refine ⟨(μ.givenEvent p).push e.project good,hm,le_rfl,finer hm,?_⟩
  intro T x y ht hx hy D read pos
  have t (i : Fin m) := query_diff h room
    (by have := card_insert_le (e.letter i) (I ∪ T.image e.letter)
        have := card_union_le I (T.image e.letter)
        have := card_image_le (f:=e.letter) (s:=T)
        omega : (insert (e.letter i) (I ∪ T.image e.letter)).card ≤ k)
    (e.query read i) (fun _ => mul_nonneg (bit_pos _) (pos _ _))
  have fp : 0 < fine m := by have := hm.plus; unfold fine; positivity
  have z : 10*precision n k ≤ fine m := by
    have l := pow_le_pow_right₀ hn.one.le (show 1 ≤ 10*k by omega)
    rw [pow_one] at l
    apply le_trans (mul_le_mul_of_nonneg_left (inv_anti₀ hn.pos l)
      (by norm_num : (0:ℝ) ≤ 10))
    rw [← div_eq_mul_inv, div_le_iff₀ hn.pos]
    linarith only [spare_delta hm,mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr le) fp.le]
  have d := t y
  rw [← e.law_same read hx hy] at d
  have a := ratio_approx (t x) d (Babai.Law.lower _ _ _ fun _ _ => mul_nonneg (bit_pos _) (pos _ _))
    z (by linarith only [(Initial.tiny hm).2,finer hm]) fp.le
  let P (v : A n) := Pins v I
  change (μ.prob P)⁻¹*μ.mean (fun w => e.weight D x w.val) ≤
    (1+fine m)*((μ.prob P)⁻¹*μ.mean (fun w => e.weight D y w.val))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left a (inv_nonneg.mpr p.le)

end Active
end Diameter250.Initial
