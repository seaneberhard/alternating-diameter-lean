import Improved.ShortOrbits

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code

namespace Diameter250.XIII

variable {n N a : ℕ} {w : A n} {S : Finset (A n)} {r : ℝ}
    {X : Type*} [MulAction (A n) X]

/-- Recording the conjugate on the left of the representative allows us to
recover the image of x with a record of length at most 6r. -/
theorem first_count (pr : Prepared S (2*r) w N) (hr : 0 ≤ r) (x : X)
    {D : Finset X} (ha : 0 < a) (ha' : a ≤ N) (hc : w^a ∈ ball S r)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, (w^a) • y = y) :
    (ball S r).card * D.card ≤
      (commuters S (12*r) w).card * rootFactor n * (ball S (6*r)).card := by
  classical
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  let P := (ball S r) ×ˢ D
  let t (p : A n × X) := σ (p.1 • x)
  let W (p : A n × X) := σ p.2 * p.1⁻¹
  let H (p : A n × X) := (W p)⁻¹ * w^a * W p
  let Z (p : A n × X) := H p * t p
  have len (p) (hp : p ∈ P) : W p ∈ ball S (2*r) := by
    rw [show 2*r = r+r by ring]
    exact mem_ball_mul hr hr (hσ _) (mem_ball_inv (Finset.mem_product.mp hp).1)
  have et (p) (hp : p ∈ P) : t p • x = p.1 • x :=
    es _ (mem_reachable.mpr ⟨_,(Finset.mem_product.mp hp).1,rfl⟩)
  have ew (p) (hp : p ∈ P) : W p • (p.1 • x) = p.2 := by
    simp only [W,mul_smul,inv_smul_smul]
    exact es _ (hD (Finset.mem_product.mp hp).2)
  have ez (p) (hp : p ∈ P) : Z p • x = p.1 • x := by
    simp only [Z,H,mul_smul,et p hp,ew p hp,hfix _ (Finset.mem_product.mp hp).2]
    rw [← ew p hp,inv_smul_smul]
  have same {p q : A n × X} (hp : p ∈ P) (hq : q ∈ P) (e : Z p = Z q) :
      p.1 • x = q.1 • x :=
    (ez p hp).symm.trans <| (congrArg (fun g : A n => g • x) e).trans (ez q hq)
  have hz (p) (hp : p ∈ P) : Z p ∈ ball S (6*r) := by
    rw [show 6*r = (2*r + r + 2*r) + r by ring]
    exact mem_ball_mul (by positivity) hr
      (mem_ball_mul (by positivity) (by positivity)
        (mem_ball_mul (by positivity) hr (mem_ball_inv (len p hp)) hc) (len p hp)) (hσ _)
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (s:=P) (f:=Z) hz _ ?_
  intro z _
  let U := P.filter fun p => Z p = z
  change U.card ≤ _
  rw [show 12*r = 6*(2*r) by ring]
  refine pr.fibre W ha ha' (fun p hp => ball_mono (by linarith : 2*r ≤ 3*(2*r))
    (len p (Finset.mem_filter.mp hp).1)) ?_ ?_
  · intro i hi j hj he
    obtain ⟨hi,ei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,ej⟩ := Finset.mem_filter.mp hj
    have eij := same hi hj (ei.trans ej.symm)
    have ey : i.2 = j.2 := by rw [← ew i hi,← ew j hj,he,eij]
    refine Prod.ext ?_ ey
    unfold W at he
    rw [ey] at he
    simpa only [inv_inv] using congrArg (fun g : A n => g⁻¹) (mul_left_cancel he)
  intro i hi j hj
  obtain ⟨hi,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,ej⟩ := Finset.mem_filter.mp hj
  have e := ei.trans ej.symm
  have ht : t i = t j := congrArg σ (same hi hj e)
  unfold Z at e
  rw [ht] at e
  exact mul_right_cancel e

end Diameter250.XIII
