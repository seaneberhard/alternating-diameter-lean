import OpenCore
import RandomPrefix

noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.ShortTest
open Core

/-- Two fixed constants, chosen independently of the arity. -/
structure Settings where
  power : ℝ
  motion : ℝ
  pos : 0 < power
  moved : 0 < motion
  bound : motion ≤ 1

def specific : Settings where
  power := 9070/100000
  motion := 1/5
  pos := by norm_num
  moved := by norm_num
  bound := by norm_num


def Inputs (cfg : Settings) {n : ℕ} (b V : Law (A n)) : Prop :=
  (∀ g, b.mass g ≤ exp (-((n:ℝ)^cfg.power)/10)) ∧
  (∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
    cfg.motion * (n:ℝ) ≤ ((h⁻¹*g).val.support.card:ℝ)) ∧
  (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2)

def Strong (cfg : Settings) (P : Type) [Fintype P] [DecidableEq P] (C m : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
    Inputs cfg b V → lines X C → m ≤ mass X - centre X → centre X ≤ m/4 →
    b.ex (err X) + V.ex (err X) ≤ ε → False

def Above (cfg : Settings) (k : ℕ) : Prop :=
  ∀ {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {D t : ℝ},
    k ≤ Fintype.card Q → 1 ≤ D → 0 < t → t ≤ 1 → Strong cfg Q D t

end Diameter250.Faster.Independent.ShortTest
end
