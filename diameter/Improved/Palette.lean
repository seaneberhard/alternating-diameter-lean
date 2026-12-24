import Improved.FilterPeriods

/-!
# Period classes after the short preliminary power
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n a p N m t D H M : ℕ} {w u v : A n} {x : Fin n}

structure Palette (w : A n) (N m : ℕ) : Prop where
  enough : n ≤ N
  balanced : Balanced w
  nontriv : ∀ a : ℕ, 0 < a → a ≤ N → w^a ≠ 1
  maximum : ∀ a : ℕ, 0 < a → a ≤ N → (fixed (w^a)).card ≤ m
  witness : ∃ a : ℕ, 0 < a ∧ a ≤ N ∧ (fixed (w^a)).card = m

lemma palette_exists (h : Balanced w) (hen : n ≤ N) (hn : 0 < n)
    (hp : ∀ a : ℕ, 0 < a → a ≤ N → w^a ≠ 1) :
    ∃ m, Palette w N m := by
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (Finset.Icc 1 N)
    (fun a => (fixed (w^a)).card) (Finset.nonempty_Icc.mpr (hn.trans_le hen))
  obtain ⟨ha,ha'⟩ := Finset.mem_Icc.mp ha
  exact ⟨_,hen,h,hp,fun b hb hb' => hmax b (Finset.mem_Icc.mpr ⟨hb,hb'⟩),a,ha,ha',rfl⟩

namespace Palette
variable (h : Palette w N m)
include h

lemma colour_le {d : ℕ} (hd : 0 < d) (hd' : d ≤ n) :
    (colour w d).card ≤ m :=
  (Finset.card_le_card (colour_fixed (dvd_refl d))).trans (h.maximum d hd (hd'.trans h.enough))

lemma period_bound (x : Fin n) : period w x ≤ m :=
  (period_le_colour _ _).trans (h.colour_le (period_pos w x) (period_le _ _))

lemma lower : n ≤ m^2 := by
  have hc : (Finset.univ : Finset (Fin n)).card ≤ m * (Finset.Icc 1 m).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f:=period w)
      (fun x _ => Finset.mem_Icc.mpr ⟨period_pos _ _,h.period_bound x⟩) m ?_
    intro d hd
    by_cases he : d ≤ n
    · exact h.colour_le (Finset.mem_Icc.mp hd).1 he
    have hem : colour w d = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      he ((mem_colour.mp hx).symm.le.trans (period_le _ _))
    change (colour w d).card ≤ m
    rw [hem,Finset.card_empty]
    exact Nat.zero_le _
  simpa [sq] using hc

lemma root_le : √(n:ℝ) ≤ (m:ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast h.lower⟩


lemma fixed_union (U : Finset ℕ) (hu : ∀ a ∈ U, 0 < a ∧ a ≤ M) (hm : 0 < M)
    (hcap : M^D ≤ N) (hs : U.card ≤ D) :
    (U.biUnion fun a => fixed (w^a)).card ≤ m := by
  have hp : 0 < ∏ a ∈ U, a := prod_pos fun a ha => (hu a ha).1
  have hb : ∏ a ∈ U, a ≤ N :=
    (prod_le_pow_card U _ M fun a ha => (hu a ha).2).trans
      ((Nat.pow_le_pow_right hm hs).trans hcap)
  refine (card_le_card ?_).trans (h.maximum _ hp hb)
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  rw [mem_fixed,period_dvd] at hx ⊢
  exact hx.trans (dvd_prod_of_mem _ ha)

end Palette
end Diameter250.Code
