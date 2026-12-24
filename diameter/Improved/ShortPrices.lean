import Improved.ShortOrbits

/-!
# Bounds on images with a root-count factor

Two root factors pay for passage between orbit sizes and for recovering
a word in a fibre. An additional factor covers the list of possible
records in the decoding step.
-/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Code
variable {n N a k : ℕ} {w : A n} {S : Finset (A n)} {r : ℝ}
    {X : Type*} [MulAction (A n) X]

def Priced (S : Finset (A n)) (w : A n) (r : ℝ) : Prop :=
  (commuters S (6*r) w).card * (ball S r).card ≤
    2 * (rootFactor n)^2 * (ball S (18*r)).card

namespace Prepared
variable (pr : Prepared S r w N)
include pr

theorem image_multiplicity (x : X) {D : Finset X} (ha : 0 < a) (ha' : a ≤ N)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, (w^a) • y = y) :
    (ball S r).card * D.card ≤
      (commuters S (6*r) w).card * rootFactor n * (ball S (8*r)).card := by
  let c := w^a
  have hr := pr.pos
  have hc : c ∈ ball S r := pr.powers _ ha ha'
  classical
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  let P := (ball S r) ×ˢ D
  let t (p : A n × X) := σ (p.1 • x)
  let W (p : A n × X) := σ p.2 * ((t p)⁻¹ * p.1)
  let H (p : A n × X) := (W p)⁻¹ * c * W p
  let F (p : A n × X) := t p * H p
  have len (p) (hp : p ∈ P) : W p ∈ ball S (3*r) := by
    rw [show 3*r = r+(r+r) by ring]
    exact mem_ball_mul hr (by positivity) (hσ _) <|
      mem_ball_mul hr hr (mem_ball_inv (hσ _)) (Finset.mem_product.mp hp).1
  have et (p) (hp : p ∈ P) : t p • x = p.1 • x :=
    es _ (mem_reachable.mpr ⟨_,(Finset.mem_product.mp hp).1,rfl⟩)
  have ew (p) (hp : p ∈ P) : W p • x = p.2 := by
    simp only [W,mul_smul,← et p hp,inv_smul_smul]
    exact es _ (hD (Finset.mem_product.mp hp).2)
  have ef (p) (hp : p ∈ P) : F p • x = p.1 • x := by
    simp only [F,H,c,mul_smul,ew p hp,hfix _ (Finset.mem_product.mp hp).2]
    rw [← ew p hp,inv_smul_smul,et _ hp]
  have same {p q : A n × X} (hp : p ∈ P) (hq : q ∈ P) (e : F p = F q) : t p = t q :=
    congrArg σ <| (ef p hp).symm.trans <| (congrArg (fun a : A n => a • x) e).trans (ef q hq)
  have hf (p) (hp : p ∈ P) : F p ∈ ball S (8*r) := by
    rw [show 8*r = r + (3*r + r + 3*r) by ring]
    exact mem_ball_mul hr (by positivity) (hσ _) <| mem_ball_mul (by positivity)
      (by positivity) (mem_ball_mul (by positivity) hr (mem_ball_inv (len p hp)) hc) (len p hp)
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (s:=P) (f:=F) hf _ ?_
  intro z _
  let U := P.filter fun p => F p = z
  change U.card ≤ _
  refine pr.fibre W ha ha' (fun p hp => len _ (Finset.mem_filter.mp hp).1) ?_ ?_
  · intro a ha b hb he
    obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,eb⟩ := Finset.mem_filter.mp hb
    have he' : a.2 = b.2 := by rw [← ew _ ha,← ew _ hb,he]
    refine Prod.ext ?_ he'
    unfold W at he
    rw [he',same ha hb (ea.trans eb.symm)] at he
    exact mul_left_cancel (mul_left_cancel he)
  intro i hi j hj
  obtain ⟨hi,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,ej⟩ := Finset.mem_filter.mp hj
  have e := ei.trans ej.symm
  unfold F at e
  rw [same hi hj (ei.trans ej.symm)] at e
  exact mul_left_cancel e

theorem count (x : X) {D : Finset X} (h : Priced S w r)
    (ha : 0 < a) (ha' : a ≤ N)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, (w^a) • y = y) :
    (D.card:ℝ) ≤ 2 * (rootFactor n:ℝ)^3 * exp (2*(volume S (18*r) - volume S r)) := by
  have hr := pr.pos
  have h8 : (ball S (8*r)).card ≤ (ball S (18*r)).card :=
    Finset.card_le_card (ball_mono <| by linarith)
  have hb := (pr.image_multiplicity x ha ha' hD hfix).trans (Nat.mul_le_mul_left _ h8)
  have hs : D.card * (ball S r).card^2 ≤ 2 * (rootFactor n)^3 * (ball S (18*r)).card^2 := by
    calc
      _ = (ball S r).card * D.card * (ball S r).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
      _ = (commuters S (6*r) w).card * (ball S r).card * (rootFactor n * (ball S (18*r)).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  unfold volume
  rw [mul_sub,Real.exp_sub,two_mul (log _),two_mul (log _),Real.exp_add,Real.exp_add,
    ← sq,← sq,Real.exp_log (card_pos _ _),
    Real.exp_log (card_pos _ _),← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (card_pos _ _))]
  exact_mod_cast hs
  
theorem tuples (h : Priced S w r) (ha : 0 < a) (ha' : a ≤ N)
    (hk : 1 ≤ k) (hlev : Level S r k) :
    ((fixed (w^a)).card.descFactorial k:ℝ) ≤ 2 * (rootFactor n:ℝ)^3 *
      exp (2*(volume S (18*r) - volume S r)) := by
  let D := Finset.univ.map (inLabels k (fixed (w^a)))
  have hc : D.card = (fixed (w^a)).card.descFactorial k := by
    simp only [D,Finset.card_map,Finset.card_univ,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_coe]
  rw [← hc]
  have hl := hlev.1
  let x : Tuples n k := Fin.castLEEmb (by omega)
  refine pr.count x h ha ha' (fun y _ => mem_reachable.mpr (hlev.transport hk x y)) ?_
  intro y hy
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
  exact Function.Embedding.ext fun i => mem_fixed.mp (z i).property


end Prepared
end Diameter250.Code
