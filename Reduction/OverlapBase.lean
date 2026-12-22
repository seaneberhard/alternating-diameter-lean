import Reduction.Increase

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p h q : ℕ} {T : Type} {D : Finset T} {B : Finset (A n)}

def labels (P : Tuples n p) : Finset (Fin n) := univ.map P
def hits (P : Tuples n p) (v w : A n) :=
  (labels (v⁻¹ • P) ∩ labels (w⁻¹ • P)).card
def wt (P : Tuples n p) (a : ℝ) (v w : A n) : ℝ :=
  (n:ℝ)^(a * (hits P v w:ℝ))

def Joint (π₀ : Law D) (E : T → A n → Prop) (P : Tuples n p) (U : ℝ) : Prop :=
  ∀ v w : A n, π₀.prob (fun t => E t v ∧ E t w) ≤ U * wt P (53/100) v w

def Window (μ : Law B) (P : Tuples n p) (q : ℕ) (J : ℝ) : Prop :=
  ∀ {h : ℕ}, h ≤ 2*q → ∀ x : Tuples n h, Apart P x → ∀ w : A n,
  μ.mean (fun v => wt P (64/100) v w * bit (v⁻¹ • x = w⁻¹ • x)) ≤ J * (slots n h)⁻¹

def corr (μ : Law B) (E : A n → Prop) {X : Type} (Z : A n → X → ℝ) (x : X) : ℝ :=
  μ.mean (fun v => bit (E v) * Z v x)

def mark (x : Tuples n h) (v : A n) (z : Tuples n h) : ℝ := bit (v⁻¹ • x = z)
def moved (u : Tuples n q → ℝ) (v : A n) (z : Tuples n q) : ℝ := u (v • z)

end Babai.Alt.Overlap
end
