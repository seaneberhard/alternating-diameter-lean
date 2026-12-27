import HigherLaw
import TrimFixed
import Quarter

/-! Lift the pair law and trim a fixed-letter witness using the same
starting law. The volume lower bound may come from any smaller radius. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.FixedOpening

theorem opening_at : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {d : ℝ} {a : ℕ} {q R : ℝ},
    Size n q → Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    175/100 ≤ d → d ≤ 21/10 → a ≤ 900 → R ≤ d →
    (⌈(n:ℝ)^(624/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^R) →
    TwoObstacles.Witness S ((a:ℝ)/1000) → Level S ((n:ℝ)^d) 2 →
    Level S ((n:ℝ)^(d+5/1000)) (start n) ∧
    ∃ g ∈ ball S ((1000*log (n:ℝ))^2*((n:ℝ)^(d+5/1000))),
      q^a ≤ ((Babai.Alt.fixed g).card:ℝ) ∧ ((Babai.Alt.fixed g).card:ℝ) ≤ q^955 := by
  filter_upwards [eventually_room, HigherLaw.main] with n hn liftLaw
  intro S d a q R t gen large lo hi ha hR big wit pair
  have far : NeedsMixing S := by
    intro h hh ne
    exact lt_of_not_ge (fun few => large.not_ge (small_fifth_five hn gen hh ne few))
  have law := liftLaw lo hi far
    (big.trans (volume_le (ball_mono (rpow_le_rpow_of_exponent_le hn.one.le hR)))) pair
  refine ⟨law,?_⟩
  obtain ⟨g,hg,ne,lower⟩ := wit
  have cap : 4*((Babai.Alt.fixed g).card:ℝ) ≤ 3*n := by
    have rad : 2*(n:ℝ)^(1/1000:ℝ) ≤ 2*BallSizes.radius n := by
      unfold BallSizes.radius
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
        (by norm_num)
    have movedMany := Quarter.quarter_grid hn gen large.not_ge g (ball_mono rad hg) ne
    have c : 4*(Babai.Alt.fixed g).card ≤ 3*n := by have := fixed_count g; omega
    exact_mod_cast c
  have power : (n:ℝ)^((a:ℝ)/1000) = q^a := by
    rw [← t.total,←rpow_natCast_mul t.pos.le]
    rw [show ((1000:ℕ):ℝ) * ((a:ℝ) / 1000) = a by push_cast; ring, rpow_natCast]
  rw [power] at lower
  have up : 2*(n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(d+5/1000) := by
    have two : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.size; omega)
    refine (mul_le_mul_of_nonneg_right two (rpow_pos_of_pos hn.pos _).le).trans ?_
    rw [mul_comm, ← rpow_add_one hn.pos.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo])
  exact TrimFixed.trim t (one_le_rpow hn.one.le (by linarith only [lo])) law
    (ball_mono up hg) ne cap (pow_nonneg t.pos.le a)
    (pow_le_pow_right₀ t.one ha) lower.le

theorem opening : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {d : ℝ} {a : ℕ} {q : ℝ},
    Size n q → Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    175/100 ≤ d → d ≤ 21/10 → a ≤ 900 →
    (⌈(n:ℝ)^(624/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16839/10000:ℝ)) →
    TwoObstacles.Witness S ((a:ℝ)/1000) → Level S ((n:ℝ)^d) 2 →
    Level S ((n:ℝ)^(d+5/1000)) (start n) ∧
    ∃ g ∈ ball S ((1000*log (n:ℝ))^2*((n:ℝ)^(d+5/1000))),
      q^a ≤ ((Babai.Alt.fixed g).card:ℝ) ∧ ((Babai.Alt.fixed g).card:ℝ) ≤ q^955 := by
  filter_upwards [opening_at] with n run
  intro S d a q t gen large lo hi ha big wit pair
  exact run (R:=16839/10000) t gen large lo hi ha (by linarith only [lo]) big wit pair


end Diameter250.Faster.Independent.FixedOpening
end
