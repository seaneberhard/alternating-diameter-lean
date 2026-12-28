import Six.NestVolume
import Six.NestSelection
import Six.NestFinish
import Six.NestSupply

/-!
# The nested volume estimate from finite moments

Paper lines 908–1033. Given the simultaneous moment inequality for a finite
law on conjugator pairs, this file constructs a ball with (n/2)^k elements.
Both letters of the alphabet are actual conjugates of the tested permutation.
-/

noncomputable section
open Equiv Real Finset
open Six.NestTree Six.NestPower Six.NestVolume Six.NestSquare Six.NestSelection
open Six.NestScales Six.NestExponents

namespace Six.NestAssembly

variable {α I W : Type*} [Fintype α] [DecidableEq α] [Fintype I] [Fintype W]
variable {h : Perm α} {G : Subgroup (Perm α)} {D : Perm α → ℝ} {R : ℝ} {k L : ℕ}
variable {u v : I → Perm α} {z : I → ℝ} {s : W → List Bool} {p : W → ℝ}
variable {Z : I → ℕ → Finset α}

local notation "n" => (Fintype.card α : ℝ)
local notation "ε" => (n ^ (-0.085:ℝ))
local notation "η" => (n ^ (-0.08:ℝ))

lemma supply (room : Room n 0.001) (hf : n ^ (0.519:ℝ) ≤ fixed h)
    (hk : k ≤ ⌈n ^ (0.0305:ℝ)⌉₊) : (k:ℝ) ≤ (fixed h ^ 2 / n) / 3 := by
  have hp := zero_lt_one.trans_le room.one
  have h1 := one_le_rpow room.one (by norm_num : (0:ℝ) ≤ 0.0305)
  have h2 : (k:ℝ) ≤ n ^ (0.0305:ℝ) + 1 :=
    (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one (by positivity)).le
  apply (le_div_iff₀ (by norm_num : 0 < (3:ℝ))).mpr
  calc
    _ ≤ n ^ (0.0305:ℝ) * n ^ (0.001:ℝ) := by
      linarith only [h1,h2,mul_le_mul_of_nonneg_left room.huge.le (zero_le_one.trans h1)]
    _ ≤ n ^ ((0.519:ℝ) + 0.519 - 1) := by
      rw [← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le room.one (by norm_num)
    _ ≤ _ := by
      rw [rpow_sub hp,rpow_one,rpow_add hp,← sq]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf _) hp.le


/-- The two colours are conjugates of h. -/
def colour (h : Perm α) (u : I → Perm α) (i : I) := (u i)⁻¹ * h * u i

/-- One retained kernel and one candidate set for each number of right turns. -/
def experiment (h : Perm α) (u v : I → Perm α) (s : W → List Bool) (p : W → ℝ)
    (Z : I → ℕ → Finset α) (k : ℕ) (i : I) :=
  score n ε η (fixed h ^ 2 / n) (turns k)
    (oneKernel (colour h u i) (colour h v i) s p)
    (twoKernel (colour h u i) (colour h v i) s p) (Z i)

def Candidate (A C : Perm α) (j : ℕ) (x : α) : Prop :=
  A x = x ∧ A (Six.NestChain.stage A C j x) = Six.NestChain.stage A C j x ∧
    Six.NestChain.stage A C j x ≠ x


set_option exponentiation.threshold 1024 in
theorem from_moments (room : Room n 0.001) (c : Cost G D) (hr : 0 ≤ R)
    (hh : h ∈ G) (hc : D h ≤ R) (hf : n ^ (0.519:ℝ) ≤ fixed h)
    (hk : 16^512 ≤ k) (hk' : k ≤ ⌈n ^ (0.0305:ℝ)⌉₊)
    (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (hs : ∀ a, (s a).length ≤ L)
    (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1)
    (short : ∀ i, 0 < z i → u i ∈ G ∧ D (u i) ≤ R ∧ v i ∈ G ∧ D (v i) ≤ R)
    (loops : ∀ i, 0 < z i → ∀ j < turns k, ∀ x ∈ Z i j,
      Candidate (colour h u i) (colour h v i) j x)
    (moments : (∑ i, z i * experiment h u v s p Z k i) < 1) :
    (n / 2) ^ k ≤ (Nat.card ↥(balls G D R (360 * k^3 * L)) : ℝ) := by

  have hn := room.one
  have hn0 := zero_lt_one.trans_le hn
  have hf0 := (rpow_pos_of_pos hn0 _).trans_le hf
  have huge {b : ℝ} (hb : 0.001 ≤ b) : 100 < n ^ b :=
    room.huge.trans_le (rpow_le_rpow_of_exponent_le hn hb)
  have hn2 : 2 ≤ n := by
    have b := huge (b := 1) (by norm_num)
    rw [rpow_one] at b
    linarith
  have scale := scales hn2 (by linarith only [huge (b := 0.005) (by norm_num)])
  have cap := size_cap scale hk' (by linarith only [huge (b := 0.9695) (by norm_num)])
  have row : ∀ i j, j ≤ turns k → ∀ x,
      ∑ y, oneKernel (colour h u i) (colour h v i) s p j x y ≤ 1 :=
    fun i j _ x => Six.NestKernel.kernel_upper _ _ _ hp h1 x univ
  unfold experiment at moments
  obtain ⟨i,hi,size,hsq,hfresh⟩ := Six.NestSelection.select hz hz1 hn0
    (rpow_pos_of_pos hn0 (-0.085)) scale.pos (by positivity) (supply room hf hk') row moments
  have loops' : ∀ j < turns k, k ≤ (fresh (colour h u i) (colour h v i) s p η j).card := by
    intro j hj
    apply (hfresh j hj).trans
    apply card_le_card
    intro x hx
    obtain ⟨hz',hu⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hu,loops i hi j hj x hz'⟩
  obtain ⟨hu,hcu,hv,hcv⟩ := short i hi
  have result := of_bounds (budget c hr) (at_zero c)
    (short_conjugate c hh hc hu hcu) (short_conjugate c hh hc hv hcv) scale
    hk hk' hp h1 hs size loops' hsq
  apply (tuples scale.small (size 0 (Nat.zero_le _)) cap).trans
  rw [show 360 * k^3 * L = 120 * k^3 * L * 3 by ring]
  exact Nat.cast_le.mpr result

end Six.NestAssembly
