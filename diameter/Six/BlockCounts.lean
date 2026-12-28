import Six.BlockTensor

/-! After the common spectrum and tensor decompositions are derived, the
remaining data for the power step are the two cycle distributions in
paper.tex 1638–1687. -/
noncomputable section
namespace Six.BlockCounts

open Equiv Equiv.Perm GroupDiameter Babai.Alt OnAlt WalkCondition WalkOrbit
  WalkTraceLate WalkMean WalkLate CostWalk BlockNext BlockReady BlockSpectrum

variable {n k m t : ℕ} {ν : A n → ℝ} {z : OnAlt.Vector n k} {x s ρ β : ℝ}

def symLaw (hν : IsLaw ν) : Law (A n) :=
  symmetrize (Law.ofMass ν hν.1 hν.2)

theorem symLaw_mass (hν : IsLaw ν) : (symLaw hν).mass = gram ν := by
  rw [symLaw, BlockMix.mass_symmetrize]
  exact congrArg gram (funext fun g => Law.mass_ofMass ν hν.1 hν.2 g)

theorem positive (hν : IsLaw ν) : PositiveDefinite (extend (symLaw hν)) := by
  rw [symLaw, BlockMix.extend_symmetrize]
  exact positiveDefinite_symmetrize _

def mean (hν : IsLaw ν) (m a : ℕ) : ℝ :=
  let h := a / (m+1)
  let e := Fin.castLEEmb (Nat.div_le_self a (m+1))
  (unif (Perm (Fin h))).ex fun g =>
    twistedTrace ((extend (symLaw hν))^m) (viaEmbeddingHom e (g^2))

theorem tensor (hν : IsLaw ν) (m a : ℕ) :
    Nonempty (SquareData m (F n ν a (m+1)) (mean hν m a)) := by
  have h := BlockTensor.square (positive hν) (Fin.castLEEmb (Nat.div_le_self a (m+1)))
    (Nat.mul_div_le a (m+1))
  rw [extend_pow, BlockMix.tuple_trace, mass_power, symLaw_mass] at h
  exact h

def PairData (hν : IsLaw ν) (x ρ β : ℝ) (m t : ℕ) : Prop :=
  let a := WalkLate.level β m t
  let p := power (gram ν) m 1
  ∃ W : ℕ → ℝ, (∀ k, 0 ≤ W k) ∧
    (∀ k, k < a / (m+1) → Even k →
      Nonempty (Counts n (Real.log n) ρ x p a (a-t) k W (W k))) ∧
    Nonempty (Counts n (Real.log n) ρ x p a (a-t) (a / (m+1)) W (mean hν m a))

def Input (hν : IsLaw ν) (x ρ : ℝ) (t : ℕ) : Prop :=
  let i := index x
  let β := Block.beta i ρ x
  let T := sizes i ρ x t
  ∀ m, d i ≤ m → m < M i → F n ν (T m) m ≤ 3/2 → PairData hν x ρ β m (T m)

theorem raw (hν : IsLaw ν) (counts : Input hν x ρ t) : Raw ν x ρ t := by
  intro m hd hm htr
  obtain ⟨W, hp, matchings, ⟨squares⟩⟩ := counts m hd hm htr
  exact ⟨⟨W, _, hp, matchings, squares, (tensor hν m _).some⟩⟩

theorem data (hn : Diameter250.Room n) (h : Ready z x s t ν) (hl : 0.524 ≤ ρ)
    (counts : Input h.law x ρ t) : Data ν x ρ t :=
  BlockSpectrum.data hn h hl (raw h.law counts)

end Six.BlockCounts
