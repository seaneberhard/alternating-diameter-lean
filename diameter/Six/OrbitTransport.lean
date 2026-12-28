import Six.OrbitPairs
import Faster.Packing

/-!
Pair transport for the alternating group in paper.tex, lines 376–384, 630
and 3217–3224. The packing theorem is the checked result in Faster/Packing.
-/

open Finset Real Vtlean.NonVN Babai Babai.Alt
open Six.OrbitPairs

namespace Six.OrbitTransport

variable {n : ℕ} {S B : Finset (A n)} {α ρ β : ℝ}

/-- Any family of at least n words for which the off-diagonal quotients
have small fixed sets suffices. The family may be sparse in the ball. -/
theorem pair_transport
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (ha : 0 ≤ α) (half : 1 ≤ 2*ρ) (slack : α + 2*ρ + 1/10000 ≤ β)
    (many : n ≤ B.card) (sub : B ⊆ ball S ((n:ℝ)^α))
    (sep : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      ((fixed (a⁻¹ * b)).card : ℝ) ≤ (n:ℝ)^ρ) :
    Reaches (ball S ((n:ℝ)^β)) (Tuples n 2) := by
  let r := (n:ℝ)^α
  let R := fun x : Tuples n 2 => reachable S x r
  let w := fun x : Tuples n 2 => ((R x).card:ℝ)⁻¹
  have maps (x : Tuples n 2) (a : A n) (ha : a ∈ B) : a • x ∈ R x :=
    mem_reachable.mpr ⟨a, sub ha, rfl⟩
  have mass : (∑ x, w x) ≤ (n:ℝ) + (n:ℝ)^(2*ρ) := by
    apply power_pair_bound hn many R maps
    intro a ha b hb ne
    have e : (univ.filter fun i : Fin n => (a⁻¹ * b) • i = i) = fixed (a⁻¹ * b) := by
      ext i
      rw [mem_filter, mem_fixed, and_iff_right (mem_univ i)]
      rfl
    rw [e]
    exact sep a ha b hb ne
  have nonneg (x : Tuples n 2) : 0 ≤ w x := inv_nonneg.mpr (Nat.cast_nonneg _)
  have unit (x : Tuples n 2) : 1 ≤ w x * ((reachable S x r).card : ℝ) := by
    have p : 0 < ((R x).card:ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, reachable_self _ _ _⟩)
    exact (inv_mul_cancel₀ p.ne').ge
  let L := ⌈4*log (n:ℝ)⌉₊
  have pos : 0 < 4*log (n:ℝ) := by linarith only [large]
  have hl : 0 < L := Nat.ceil_pos.mpr pos
  have hr : 1 ≤ r := one_le_rpow (Nat.one_le_cast.mpr hn) ha
  have size := pair_space_count (L := L) hn (Nat.le_ceil _)
  apply (Diameter250.Faster.packing gen hr hl size nonneg unit).mono
  exact ball_mono (packing_radius (L := L) hn large (Nat.ceil_lt_add_one pos.le) half slack mass)

/-- The first pairing argument in paper.tex, using the family from Lemma
noninv and testing its quotients at twice the radius of that family. -/
theorem first_transport
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (many : n ≤ B.card) (sub : B ⊆ ball S ((n:ℝ)^(21/10000:ℝ)))
    (noninv : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a⁻¹ * b)^2 ≠ 1)
    (sep : ∀ g ∈ ball S (2 * (n:ℝ)^(21/10000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(6674/10000:ℝ)) :
    Reaches (ball S ((n:ℝ)^(1337/1000:ℝ))) (Tuples n 2) := by
  apply pair_transport (ρ := 6674/10000) hn large gen (by norm_num) (by norm_num)
    (by norm_num) many sub
  intro a ha b hb ne
  apply sep _ _ (noninv a ha b hb ne)
  rw [two_mul]
  exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (sub ha)) (sub hb)

/-- This is the size consequence of Faster.tiny_eventually, stated with
its volume lower bound so that no general growth theorem is needed here. -/
theorem many_of_rich {r : ℝ} (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S r) :
    n ≤ (ball S r).card := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [← log_le_log_iff (Nat.cast_pos.mpr hn) (Vtlean.NonVN.card_pos _ _)]
  exact (Real.self_le_rpow_of_one_le (by linarith only [large]) (by norm_num : (1:ℝ) ≤ 29/10)).trans rich

/-- For the second walk, either a short involution has enough fixed letters
for the odd paths, or pairs can be routed at the required exponent. -/
theorem second_transport_or_involution
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (half : 1 ≤ 2*ρ) (slack : 1/1000 + 2*ρ + 1/10000 ≤ β)
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)))
    (sep : ∀ g ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^ρ) :
    (∃ g ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ)), g ≠ 1 ∧ g^2 = 1 ∧
      (n:ℝ)^ρ < ((fixed g).card : ℝ)) ∨
    Reaches (ball S ((n:ℝ)^β)) (Tuples n 2) := by
  by_cases h : ∃ g ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ)), g ≠ 1 ∧ g^2 = 1 ∧
      (n:ℝ)^ρ < ((fixed g).card : ℝ)
  · exact Or.inl h
  right
  apply pair_transport hn large gen (by norm_num : (0:ℝ) ≤ 1/1000) half slack
    (many_of_rich hn large rich) (Finset.Subset.refl _)
  intro a ha b hb ne
  have short : a⁻¹ * b ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ)) := by
    rw [two_mul]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv ha) hb
  by_cases inv : (a⁻¹ * b)^2 = 1
  · exact le_of_not_gt fun ht => h ⟨_, short, fun e => ne (inv_mul_eq_one.mp e), inv, ht⟩
  exact sep _ short inv

/-- The specialization at the final exponent 6.22 (lines 3217–3224). -/
theorem opening_622
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)))
    (sep : ∀ g ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(5054/10000:ℝ)) :
    (∃ g ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ)), g ≠ 1 ∧ g^2 = 1 ∧
      (n:ℝ)^(5054/10000:ℝ) < ((fixed g).card : ℝ)) ∨
    Reaches (ball S ((n:ℝ)^(101205/100000:ℝ))) (Tuples n 2) :=
  second_transport_or_involution hn large gen (by norm_num) (by norm_num) rich sep

private lemma twice_small (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ)) :
    2 * (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(1125/1000:ℝ) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have two : (2:ℝ) ≤ n := by
    linarith only [large, Real.log_le_sub_one_of_pos hp]
  calc
    _ ≤ (n:ℝ) * (n:ℝ)^(1/1000:ℝ) :=
        mul_le_mul_of_nonneg_right two (by positivity)
    _ = (n:ℝ)^(1+1/1000:ℝ) := by rw [Real.rpow_add hp, Real.rpow_one]
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by linarith only [two]) (by norm_num)

/-- The opening at line 630, when the fixed-point estimate also covers
involutions. -/
theorem all_quotients
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (half : 1 ≤ 2*ρ) (slack : 1/1000 + 2*ρ + 1/10000 ≤ β)
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)))
    (sep : ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^ρ) :
    Reaches (ball S ((n:ℝ)^β)) (Tuples n 2) := by
  apply pair_transport hn large gen (by norm_num : (0:ℝ) ≤ 1/1000) half slack
    (many_of_rich hn large rich) (Finset.Subset.refl _)
  intro a ha b hb ne
  apply sep _ _ (fun e => ne (inv_mul_eq_one.mp e))
  apply ball_mono (twice_small hn large)
  rw [two_mul]
  exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv ha) hb

theorem transport_135525
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)))
    (sep : ∀ g ∈ ball S ((n:ℝ)^3), g ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(677/1000:ℝ)) :
    Reaches (ball S ((n:ℝ)^(135525/100000:ℝ))) (Tuples n 2) := by
  apply all_quotients (ρ := 677/1000) hn large gen (by norm_num) (by norm_num) rich
  intro g hg ne
  apply sep _ _ ne
  refine ball_mono ?_ hg
  rw [← Real.rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)

/-- The second opening in the precise form used at lines 3217–3224.
The exceptional branch retains the smaller radius needed for the odd paths. -/
theorem second_opening_622
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)))
    (sep : ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(5054/10000:ℝ)) :
    (∃ g ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ)), g ≠ 1 ∧ g^2 = 1 ∧
      (n:ℝ)^(5054/10000:ℝ) < ((fixed g).card : ℝ)) ∨
    Reaches (ball S ((n:ℝ)^(101205/100000:ℝ))) (Tuples n 2) :=
  opening_622 hn large gen rich fun g hg => sep g (ball_mono (twice_small hn large) hg)

/-- The first walk at lines 2475 and 3213 retains its starting exponent
1.04125. The 0.52 test applies to all nonidentity quotients. -/
theorem first_opening_622
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)))
    (sep : ∀ g ∈ ball S ((n:ℝ)^(185/100:ℝ)), g ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(52/100:ℝ)) :
    Reaches (ball S ((n:ℝ)^(104125/100000:ℝ))) (Tuples n 2) := by
  apply all_quotients (ρ := 52/100) hn large gen (by norm_num) (by norm_num) rich
  intro g hg ne
  exact sep g (ball_mono (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)) hg) ne

/-- Both starting exponents. In the exceptional case we also keep the upper
bound on the number of fixed letters required in the odd path count. -/
theorem both_openings_622
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)))
    (sep₁ : ∀ g ∈ ball S ((n:ℝ)^(185/100:ℝ)), g ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(52/100:ℝ))
    (sep₂ : ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(5054/10000:ℝ)) :
    Reaches (ball S ((n:ℝ)^(104125/100000:ℝ))) (Tuples n 2) ∧
      ((∃ g ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ)), g ≠ 1 ∧ g^2 = 1 ∧
        (n:ℝ)^(5054/10000:ℝ) < ((fixed g).card : ℝ) ∧
        ((fixed g).card : ℝ) ≤ (n:ℝ)^(52/100:ℝ)) ∨
        Reaches (ball S ((n:ℝ)^(101205/100000:ℝ))) (Tuples n 2)) := by
  refine ⟨first_opening_622 hn large gen rich sep₁, ?_⟩
  rcases second_opening_622 hn large gen rich sep₂ with ⟨g, hg, ne, sq, lo⟩ | done
  · left
    refine ⟨g, hg, ne, sq, lo, sep₁ _ (ball_mono ?_ hg) ne⟩
    exact (twice_small hn large).trans
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))
  exact Or.inr done

end Six.OrbitTransport
