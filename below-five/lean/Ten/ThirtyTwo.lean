import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

open Finset
open scoped Classical
noncomputable section
namespace Ten.Three
variable {G X : Type*} [Group G] [MulAction G X]

/-! A matching of size three in a two-dimensional slice yields four
involutions a, b, c, d. The translations ac and bd commute. -/

lemma switch {a b c d : G}
    (hb : b * b = 1) (hc : c * c = 1)
    (hab : Commute a b) (hac : Commute a c) (hdb : Commute d b) (hdc : Commute d c)
    (h : a * c * (b * d) * (a * c * (b * d)) = 1) :
    a * d * (a * d) = b * c * (b * c) := by
  have he : a * c * (b * d) = (a * d) * (c * b) := by
    rw [mul_assoc, ← mul_assoc c b d, (hdc.mul_right hdb).eq.symm, mul_assoc]
  have hk := (hac.mul_right hab).mul_left (hdc.mul_right hdb)
  have ht : a * d * (a * d) * (c * b * (c * b)) = 1 := by
    rw [he, mul_assoc, ← mul_assoc (c * b) (a * d) (c * b), hk.symm.eq,
      mul_assoc (a * d) (c * b) (c * b), ← mul_assoc] at h
    exact h
  have hi : b * c * (b * c) * (c * b * (c * b)) = 1 := by
    have hu : b * c * (c * b) = 1 := by
      rw [mul_assoc, ← mul_assoc c, hc, one_mul, hb]
    rw [mul_assoc, ← mul_assoc (b * c) (c * b) (c * b), hu, one_mul, hu]
  exact mul_right_cancel (ht.trans hi.symm)

lemma flipped {s t z : G} (hs : s * s = 1) (ht : t * t = 1)
    (hz : Commute s z) (he : z = s * t * (s * t)) :
    z * z = 1 ∧ s * t = t * (z * s) := by
  have he' : s * z = t * (s * t) := by
    rw [he, ← mul_assoc s (s * t), ← mul_assoc s s, hs, one_mul]
  have he'' : z * s = t * (s * t) := hz.symm.eq.trans he'
  constructor
  · calc
      _ = z * s * (s * z) := by rw [mul_assoc, ← mul_assoc s, hs, one_mul]
      _ = t * (s * t) * (t * (s * t)) := by rw [he', he'']
      _ = 1 := by
        simp only [mul_assoc]
        rw [← mul_assoc t t, ht, one_mul, ← mul_assoc s s, hs, one_mul, ht]
  · rw [he'', ← mul_assoc, ht, one_mul]

def Stable (a : G) (S : Finset X) := ∀ x ∈ S, a • x ∈ S
def enlarge (a : G) (S : Finset X) := S ∪ S.image (a • ·)

lemma card_enlarge (a : G) (S : Finset X) : (enlarge a S).card ≤ 2 * S.card :=
  (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)

lemma Stable.enlarge_self {a : G} (ha : a * a = 1) (S : Finset X) :
    Stable a (enlarge a S) := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact mem_union.mpr (.inr (mem_image_of_mem _ h))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  rw [← mul_smul,ha,one_smul]
  exact mem_union.mpr (.inl hy)

lemma Stable.extend {a b : G} {S : Finset X} (ha : Stable a S) (h : Commute a b) :
    Stable a (enlarge b S) := by
  intro x hx
  rcases mem_union.mp hx with h'|h'
  · exact mem_union.mpr (.inl (ha x h'))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h'
  rw [← mul_smul,h.eq,mul_smul]
  exact mem_union.mpr (.inr (mem_image_of_mem _ (ha y hy)))

lemma Stable.extend_twisted {a b z : G} {S : Finset X} (ha : Stable a S)
    (hz : Stable z S) (h : a * b = b * (z * a)) : Stable a (enlarge b S) := by
  intro x hx
  rcases mem_union.mp hx with h'|h'
  · exact mem_union.mpr (.inl (ha x h'))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h'
  rw [← mul_smul,h,mul_smul,mul_smul]
  exact mem_union.mpr (.inr (mem_image_of_mem _ (hz _ (ha y hy))))

theorem thirty_two {a b c d : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1)
    (hab : Commute a b) (hac : Commute a c) (hdb : Commute d b) (hdc : Commute d c)
    (h : a * c * (b * d) * (a * c * (b * d)) = 1) (x : X) :
    ∃ S : Finset X, x ∈ S ∧ S.card ≤ 32 ∧ Stable a S ∧ Stable b S ∧ Stable c S ∧ Stable d S := by
  let z := a * d * (a * d)
  have hz : z = b * c * (b * c) := switch hb hc hab hac hdb hdc h
  have hza : Commute a z := by rw [hz]; exact (hab.mul_right hac).mul_right (hab.mul_right hac)
  have hzb : Commute b z := (hab.symm.mul_right hdb.symm).mul_right
    (hab.symm.mul_right hdb.symm)
  have hzc : Commute c z := (hac.symm.mul_right hdc.symm).mul_right
    (hac.symm.mul_right hdc.symm)
  obtain ⟨hz2,had⟩ := flipped ha hd hza rfl
  have hbc := (flipped hb hc hzb hz).2
  let U := enlarge z ({x} : Finset X)
  let V := enlarge a U
  let W := enlarge b V
  let Y := enlarge c W
  let Z := enlarge d Y
  have zu : Stable z U := Stable.enlarge_self hz2 _
  have zv : Stable z V := zu.extend hza.symm
  have zw : Stable z W := zv.extend hzb.symm
  have zy : Stable z Y := zw.extend hzc.symm
  have av : Stable a V := Stable.enlarge_self ha _
  have aw : Stable a W := av.extend hab
  have ay : Stable a Y := aw.extend hac
  have bw : Stable b W := Stable.enlarge_self hb _
  have by' : Stable b Y := bw.extend_twisted zw hbc
  have cy : Stable c Y := Stable.enlarge_self hc _
  refine ⟨Z,?_,?_,ay.extend_twisted zy had,by'.extend hdb.symm,
    cy.extend hdc.symm,Stable.enlarge_self hd _⟩
  · simp [Z,Y,W,V,U,enlarge]
  · have h0 : U.card ≤ 2 := by simpa [U] using card_enlarge z ({x} : Finset X)
    have h1 : V.card ≤ 2 * U.card := card_enlarge _ _
    have h2 : W.card ≤ 2 * V.card := card_enlarge _ _
    have h3 : Y.card ≤ 2 * W.card := card_enlarge _ _
    have h4 : Z.card ≤ 2 * Y.card := card_enlarge _ _
    omega

#print axioms thirty_two
end Ten.Three
