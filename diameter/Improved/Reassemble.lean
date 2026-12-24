import Improved.TwoTests

/-!
# Reassemble the split suffix

Splitting costs a factor of four in the final gain estimate. We split
only after taking a row, so no projection in the prefix is needed.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

variable {B C : Finset (A n)} {μ : Law B} {hB : B.Nonempty}
  {a b c H l s prob : ℝ} {event : A n → A n → Prop}


structure TwoPieces (μ : Law B) (hB : B.Nonempty) (p q : ℕ) (a : ℝ) : Prop where
  split : ∃ M : ℝ, 0 < M ∧ ∀ (P : Tuples n p) (u : Tuples n q → ℝ), Valid P u →
    energy u ≤ 1 →
    ((∑ y, |u y|) ≤ rowCost q * M → Saving μ hB P u a) ∧
    ((∀ y, |u y| ≤ rowCost q * M⁻¹) → Saving μ hB P u a)

lemma TwoPieces.join (r : TwoPieces μ hB p q a) (hu : Valid P u) :
    Saving μ hB P u (4*a*energy u) := by
  obtain ⟨M,hM,tests⟩ := r.split
  obtain ⟨w,hw,off,nw,eq⟩ := normalize hu.1 hu.2
  obtain ⟨v,z,e,hv,hz,nv,nz,mass,sup⟩ := decompose ⟨hw,off⟩ hM nw
  have left := (tests P v hv nv).1 mass
  have right := (tests P z hz nz).2 sup
  have both := (left.add right).scale (√(energy u))
  rw [←e,←eq,Real.sq_sqrt (energy_nonneg _),show energy u * (2*(a+a)) = 4*a*energy u by ring] at both
  exact both

theorem TwoPieces.damps (r : TwoPieces μ hB p q a)
    (len : ∀ v ∈ B, ∀ x ∈ B, v*x ∈ C) :
    OnLayer (μ.product (Law.uniform hB) len) (p+q) (4*a) := by
  intro f hf
  let η := μ.product (Law.uniform hB) len
  rw [← energy_marginal (cut_inj p q) (η.act f),← η.act_marginal (cut_action p q),
    ← energy_marginal (cut_inj p q) f]
  apply product_rows
  intro P t _ _
  exact r.join ⟨hf.rows P,disjoint_cut f P⟩ t

theorem level {S : Finset (A n)} {r : ℝ} {t : ℕ}
    (hr : 0 ≤ r) (hk : k ≤ t) (ht : t+2 ≤ n) (hs : t ≤ 2*k)
    (ha : 0 < a) (ha' : a ≤ 20)
    (μ : Law (ball S r)) (hm : μ.Mixes (Tuples n k) (precision n k))
    (data : ∀ j, k < j → j ≤ t → ∃ p q, j = p+q ∧
      TwoPieces μ ⟨1,one_ball _ _⟩ p q (rate n k a / 4)) :
    Level S (2*(⌈44/a⌉₊:ℝ)*r) t := by
  apply level_of_layers hr hk ht hs ha ha' μ (Law.uniform ⟨1,one_ball _ _⟩) hm
  intro j lo hi
  obtain ⟨p,q,rfl,d⟩ := data j lo hi
  convert d.damps (C:=ball S (2*r)) (fun _ hx _ hy =>
    ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hx hy)) using 1
  ring

end Diameter250.Split
