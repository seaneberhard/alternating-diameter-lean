import SeedHub
import OrbitStep

/-!
# Adding conjugates before the final pair transport step

The hub stays in place as generators are added. A letter still outside all
large orbits must have been outside them before the step, as must its image
under the new generator. We control this loss and the common fixed set
simultaneously under the same tuple law.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.OrbitGrow
open Classical Babai.Alt.Nest Diameter250.XIII
variable {n a b c d e j : ℕ} {S B : Finset (A n)} {g : A n} {r s R q : ℝ}
    {x y : Fin n} {E : Finset (Fin n × Fin n)}

def Seed (S : Finset (A n)) (R q : ℝ) (c d : ℕ) : Prop :=
  ∃ B ⊆ ball S R, ∃ (F : Finset (Fin n)) (x y : Fin n),
    fixes B F ∧ q^c ≤ (F.card:ℝ) ∧ x ≠ y ∧ (∃ E, Hub B E x y q) ∧
      ((bigPart B)ᶜ.card:ℝ) * q^d ≤ (n:ℝ)

private lemma generated_word (hr : 0 ≤ r) (hg : g ∈ ball B r) : g ∈ gen B := by
  have words (l : List (A n)) (hl : ∀ a ∈ l, a ∈ B ∨ a⁻¹ ∈ B) : l.prod ∈ gen B := by
    induction l with
    | nil => exact (gen B).one_mem
    | cons a l ih =>
      rw [List.prod_cons]
      refine (gen B).mul_mem ?_ (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
      rcases hl a (by simp) with h|h
      · exact Subgroup.subset_closure h
      · exact (gen B).inv_mem_iff.mp (Subgroup.subset_closure h)
  obtain ⟨l,hl,_,rfl⟩ := (mem_ball_iff hr).mp hg
  exact words l hl

/-- As in Thirteen.Data, the first coordinates of the hub lie in a dense orbit. -/
lemma hub_dense (t : Size n q) (hub : Hub B E x y q) :
    DenseSet (orb (gen B) x) q := by
  have sub : E ⊆ orb (gen B) (x,y) := by
    intro e he
    obtain ⟨u,hu,d⟩ := hub.2 e he
    exact mem_orb.mpr ⟨⟨u,generated_word (zero_le_one.trans (pathLength_one t.large)) hu⟩,d⟩
  have edge : DenseEdge (gen B) x y q := hub.1.trans_le (Nat.cast_le.mpr (card_le_card sub))
  exact edge.first t


private lemma hub_loss (t : Size n q) (hub : Hub B E x y q) :
    ((bigPart B)ᶜ.card:ℝ) * q^6 ≤ (n:ℝ) := by
  have dense := hub_dense t hub
  have many : 10^8 < (orb (gen B) x).card := by
    have up : (10:ℝ)^8 < ((orb (gen B) x).card:ℝ) := by
      linarith only [dense.huge t,t.step (by decide : 1 < 999),t.big]
    exact_mod_cast up
  have sub : orb (gen B) x ⊆ bigPart B := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,by rw [orb_shift hz]; exact many⟩
  rw [mul_comm]
  exact (le_inv_mul_iff₀ (pow_pos t.pos 6)).mp (dense.mono sub).lost

/-- The first three conjugates give a common fixed set and a dense hub. -/
theorem begin_seed (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (Babai.Alt.start n)) (hg : g ∈ ball S s) (hR : s+2*r ≤ R)
    (ha : 804 ≤ a) (hc : 411 ≤ c) (hac : c+2001 ≤ 3*a)
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    Seed S R q c 6 := by
  obtain ⟨B,hB,F,x,y,fix,hF,ne,E,hub⟩ :=
    SeedHub.wide_first_orbit13 t hr hs level hg ha hc hac lo hi
  exact ⟨B,hB.trans (ball_mono hR),F,x,y,fix,hF,ne,⟨E,hub⟩,hub_loss t hub⟩

/-- An orbit stays small only if both endpoints of the new edge lay in small orbits. -/
lemma omitted_after_insert (B : Finset (A n)) (w : A n) :
    (bigPart (insert w B))ᶜ ⊆ intersect (bigPart B)ᶜ (bigPart B)ᶜ w := by
  intro z hz
  have small : (orb (gen (insert w B)) z).card ≤ 10^8 :=
    le_of_not_gt fun h => (mem_compl.mp hz) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have sub : gen B ≤ gen (insert w B) := Subgroup.closure_mono (fun _ h => mem_insert_of_mem h)
  have old (u : Fin n) (hu : u ∈ orb (gen (insert w B)) z) : u ∈ (bigPart B)ᶜ := by
    apply mem_compl.mpr
    intro big
    have bound := card_le_card (orbit_mono sub u)
    rw [orb_shift hu] at bound
    exact (mem_filter.mp big).2.not_ge (bound.trans small)
  have move : w.val z ∈ orb (gen (insert w B)) z :=
    mem_orb.mpr ⟨⟨w,Subgroup.subset_closure (mem_insert_self w B)⟩,rfl⟩
  exact mem_intersect.mpr ⟨old z (orb_self _ _),old _ move⟩

/-- Add one conjugate, retaining the same generating radius and hub. -/
theorem grow (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (Babai.Alt.start n)) (hg : g ∈ ball S s) (hR : s+2*r ≤ R)
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ)*q^b ≤ (n:ℝ))
    (he : 14 ≤ e) (hec : e+1001 ≤ c+a) (hj : j+1 ≤ d + min d b)
    (seed : Seed S R q c d) : Seed S R q e j := by
  obtain ⟨B,hB,F,x,y,fix,hF,ne,⟨E,hub⟩,hC⟩ := seed
  obtain ⟨_,μ,law⟩ := level
  have k := t.large.room (le_refl _)
  have z := t.large.start_low
  have u := t.exact_kernel law k (by omega)
  have keep := u.enough t (subset_univ _) (subset_univ _) hF lo he hec
  have loss := OrbitStep.loss_power (C:=(bigPart B)ᶜ) t u hi hC hj
  obtain ⟨v,hv,yes,ok⟩ := μ.avoid_two keep loss (by norm_num)
  refine ⟨insert (back v g) B,?_,intersect F (fixed g) v,x,y,?_,not_not.mp yes,ne,
    ⟨E,hub.1,?_⟩,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl|h
    · exact ball_mono hR (back_length hr hs hv hg)
    exact hB h
  · intro w hw i hi'
    rcases mem_insert.mp hw with rfl|h
    · exact mem_fixed.mp (back_fixed.mpr (mem_intersect.mp hi').2)
    exact fix w h i (mem_intersect.mp hi').1
  · intro p hp
    obtain ⟨w,hw,h⟩ := hub.2 p hp
    exact ⟨w,ball_mono_set (subset_insert _ _) hw,h⟩
  · refine le_trans ?_ (not_not.mp ok)
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (omitted_after_insert B (back v g)))) (pow_nonneg t.pos.le j)


end Diameter250.Faster.Independent.OrbitGrow
end
