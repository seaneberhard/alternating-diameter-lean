import Thirteen.FirstCount

/-! Counting the stabiliser at successive radii while the list stays fixed. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code Diameter250.XIII
namespace Diameter250.Faster

variable {n N a : ℕ} {w : A n} {S : Finset (A n)} {r s : ℝ}
    {X : Type*} [MulAction (A n) X]

open Classical

private def stabWords (S : Finset (A n)) (s : ℝ) (x : X) : Finset (A n) :=
  (ball S s).filter fun g => g • x = x

def stabCount (S : Finset (A n)) (s : ℝ) (x : X) : ℕ :=
  (stabWords S s x).card

private lemma mem_stabWords {g : A n} {x : X} :
    g ∈ stabWords S s x ↔ g ∈ ball S s ∧ g • x = x :=
  Finset.mem_filter

lemma stabCount_pos (S : Finset (A n)) (s : ℝ) (x : X) : 0 < stabCount S s x :=
  Finset.card_pos.mpr ⟨1,mem_stabWords.mpr ⟨one_ball _ _, one_smul _ _⟩⟩

lemma stabCount_mono (S : Finset (A n)) (x : X) (hrs : r ≤ s) :
    stabCount S r x ≤ stabCount S s x := by
  unfold stabCount
  apply Finset.card_le_card
  intro g hg
  obtain ⟨h,e⟩ := mem_stabWords.mp hg
  exact mem_stabWords.mpr ⟨ball_mono hrs h,e⟩

/-- A word is determined by its image of x and the difference from the
chosen representative of that image. -/
theorem ball_le_stab_mul (S : Finset (A n)) (hr : 0 ≤ r) (x : X) :
    (ball S r).card ≤ stabCount S (2*r) x * (reachable S x r).card := by
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  unfold stabCount
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun g : A n => ((σ (g • x))⁻¹ * g, g • x)) ?_ ?_
  · intro g hg
    have hy : g • x ∈ reachable S x r := mem_reachable.mpr ⟨g,hg,rfl⟩
    refine Finset.mem_product.mpr ⟨mem_stabWords.mpr ⟨?_,?_⟩,hy⟩
    · rw [two_mul]
      exact mem_ball_mul hr hr (mem_ball_inv (hσ _)) hg
    · rw [mul_smul]
      exact (congrArg (fun y : X => (σ (g • x))⁻¹ • y) (es _ hy).symm).trans
        (inv_smul_smul _ _)
  intro g _ k _ e
  have ey : g • x = k • x := congrArg Prod.snd e
  have eg : (σ (g • x))⁻¹ * g = (σ (k • x))⁻¹ * k := congrArg Prod.fst e
  rw [ey] at eg
  exact mul_left_cancel eg

private lemma rep_product_inj {x : X} {D : Finset X} {σ : X → A n}
    (es : ∀ y ∈ D, σ y • x = y) :
    Set.InjOn (fun p : A n × X => σ p.2 * p.1) ↑(stabWords S s x ×ˢ D) := by
  have hit (p : A n × X) (hp : p ∈ stabWords S s x ×ˢ D) :
      (σ p.2 * p.1) • x = p.2 := by
    obtain ⟨hg,hy⟩ := Finset.mem_product.mp hp
    rw [mul_smul,(mem_stabWords.mp hg).2,es _ hy]
  intro p hp q hq e
  change σ p.2 * p.1 = σ q.2 * q.1 at e
  have ey : p.2 = q.2 := (hit p hp).symm.trans
    ((congrArg (fun g : A n => g • x) e).trans (hit q hq))
  rw [ey] at e
  exact Prod.ext (mul_left_cancel e) ey

theorem stab_mul_le_ball (S : Finset (A n)) (hr : 0 ≤ r) (hs : 0 ≤ s) (x : X) :
    stabCount S s x * (reachable S x r).card ≤ (ball S (s+r)).card := by
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  unfold stabCount
  rw [← Finset.card_product,add_comm s r]
  refine Finset.card_le_card_of_injOn (fun p : A n × X => σ p.2 * p.1) ?_
    (rep_product_inj (S:=S) (s:=s) es)
  intro p hp
  exact mem_ball_mul hr hs (hσ _) (mem_stabWords.mp (Finset.mem_product.mp hp).1).1

/-- Conjugating the power by a representative times a stabilising word gives a
longer stabilising word. The fibre estimate controls the number of choices. -/
theorem stab_step (pr : Prepared S s w N) (hr : 0 ≤ r) (hrs : r ≤ s) (x : X)
    {D : Finset X} (ha : 0 < a) (ha' : a ≤ N) (hc : w^a ∈ ball S r)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, (w^a) • y = y) :
    stabCount S s x * D.card ≤
      stabCount S (2*s+3*r) x * (commuters S (6*s) w).card * rootFactor n := by
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  let P := stabWords S s x ×ˢ D
  let W (p : A n × X) := σ p.2 * p.1
  let Z (p : A n × X) := (W p)⁻¹ * w^a * W p
  have hs := pr.pos
  have len (p) (hp : p ∈ P) : W p ∈ ball S (r+s) :=
    mem_ball_mul hr hs (hσ _) (mem_stabWords.mp (Finset.mem_product.mp hp).1).1
  have inj : Set.InjOn W ↑P :=
    rep_product_inj (S:=S) (s:=s) (x:=x) (D:=D) (σ:=σ) (fun y hy => es y (hD hy))
  have hz (p) (hp : p ∈ P) : Z p ∈ stabWords S (2*s+3*r) x := by
    refine mem_stabWords.mpr ⟨?_,?_⟩
    · rw [show 2*s+3*r = (r+s)+r+(r+s) by ring]
      exact mem_ball_mul (by positivity) (by positivity)
        (mem_ball_mul (by positivity) hr (mem_ball_inv (len p hp)) hc) (len p hp)
    obtain ⟨hg,hy⟩ := Finset.mem_product.mp hp
    have ey : W p • x = p.2 := by
      change (σ p.2 * p.1) • x = p.2
      rw [mul_smul,(mem_stabWords.mp hg).2,es _ (hD hy)]
    change ((W p)⁻¹ * w^a * W p) • x = x
    rw [mul_smul,mul_smul,ey,hfix _ hy,← ey,inv_smul_smul]
  rw [Nat.mul_assoc (stabCount S (2*s+3*r) x),Nat.mul_comm (stabCount S (2*s+3*r) x)]
  unfold stabCount
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (s:=P) (f:=Z) hz _ ?_
  intro z _
  refine pr.fibre W ha ha' ?_ ?_ ?_
  · intro p hp
    exact ball_mono (by linarith : r+s ≤ 3*s) (len p (Finset.mem_filter.mp hp).1)
  · intro p hp q hq e
    exact inj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 e
  intro p hp q hq
  exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm

end Diameter250.Faster
