import Reduction.AgreeTail
import Reduction.AgreePhi
import Reduction.AgreeEventually

/-! Proposition 11.1, allowing every h with 2h ≤ n in the logarithmic range.
Only pair mixing to relative error 1/2 is used. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails Rates
variable {n m d h : ℕ} {S J B : Finset (A n)} {μ : Law B}
    {D : Fin n → Finset (Fin n)} {s w H a r ρ ξ θ G L : ℝ}

variable {κ : ℝ}

theorem fixed_tail {μ : Law (ball S r)}
    (hn : 4 ≤ n) (hr : 0 ≤ r) (ha : 0 < a) (ha1 : a ≤ 1)
    (mix : μ.Mixes (Tuples n 2) (1/2))
    (cap : ClusterBound (ball S r) ((n:ℝ)^(1-a)) (exp ((1-κ)*volume S r)))
    (hp : 0 < ρ) (hp1 : ρ ≤ 1) (many : 16 ≤ ρ*((m:ℝ)+1))
    (hx : ξ*((m:ℝ)+1) = a/4) (room : 8 ≤ (n:ℝ)^(ξ*ρ/2))
    (ht : 0 ≤ θ) (budget : θ*((m:ℝ)+1) ≤ κ/8)
    (slow : volume S (4*r) ≤ (1+θ)*volume S r)
    (ph : 1 ≤ h) (hh : 2*h ≤ n) (l : (h:ℝ)*log n ≤ θ*volume S r)
    (sub : J ⊆ ball S r) (hj : J.Nonempty) (big : exp ((1-θ)*volume S r) ≤ J.card) :
    (Law.uniform hj).Tail (Tuples n h) (threshold n h ρ) (decay n h (exponent ξ ρ)) := by
  refine score_tail hn (volume_nonneg _ _) ha ha1 mix cap hp hp1 many hx room ht budget
    (fun _ => pool (ball S (4*r)) m) ?_ ?_ ph hh l sub hj big
  · intro V _
    rw [pool_card,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((log_le_iff_le_exp
      (Vtlean.NonVN.card_pos S (4*r))).mp slow) _
  intro K ks hk
  let ν := experiment μ hk (m+1)
  have z : ν.prob (fun t => key t.1 t.2 ∉ pool (ball S (4*r)) m) ≤ 0 := by
    apply ν.cap
    intro t ht
    obtain ⟨v,y⟩ := mem_product.mp ht
    exact (bit_no (not_not.mpr (key_short hr ks v y))).le
  exact le_trans (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg n)) (by rw [mul_zero]; positivity)

/-- A fixed agreement threshold gives a uniform exponent, including
when the growth and fibre tolerance is subsequently decreased. -/
theorem prop11_1 (ha : 0 < a) (hp : 0 < ρ) (hp1 : ρ ≤ 1) :
    ∃ (τ ν : ℝ) (n₀ : ℕ), 0 < τ ∧ 0 < ν ∧
      ∀ {n h : ℕ} {S : Finset (A n)} {r θ : ℝ} {μ : Law (ball S r)} {J : Finset (A n)},
        n₀ ≤ n → 0 ≤ r → 0 ≤ θ → θ ≤ τ →
        μ.Mixes (Tuples n 2) (1/2) → Phi S r a ≤ volume S r / 2 →
        volume S (4*r) ≤ (1+θ)*volume S r →
        1 ≤ h → 2*h ≤ n → (h:ℝ)*log n ≤ θ*volume S r →
        J ⊆ ball S r → ∀ hj : J.Nonempty, exp ((1-θ)*volume S r) ≤ J.card →
        (Law.uniform hj).Tail (Tuples n h) (threshold n h ρ) (decay n h ν) := by
  let m := ⌈16/ρ⌉₊
  let b := min a 1
  have bp : 0 < b := lt_min ha zero_lt_one
  let ξ := (b/4)/((m:ℝ)+1)
  have xp : 0 < ξ := by unfold ξ; positivity
  obtain ⟨n₀,size⟩ := fixed_eventually (M:=8) (show 0 < ξ*ρ/2 by positivity)
  refine ⟨(1/2/8)/((m:ℝ)+1),exponent ξ ρ,n₀,by positivity,
    by unfold exponent; positivity,?_⟩
  intro n h S r θ μ J hn hr ht cost mix cap slow ph hh l sub hj big
  obtain ⟨h4,room⟩ := size n hn
  have h1 : 1 ≤ n := by omega
  have many : 16 ≤ ρ*((m:ℝ)+1) := by
    have e := many_tests hp
    unfold attempts at e
    push_cast at e
    exact e
  have small : Cap (ball S r) ((n:ℝ)^(1-b)) (exp ((1-1/2)*volume S r)) := by
    rw [show (1-1/2)*volume S r = volume S r / 2 by ring]
    intro Y hy
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (cap_of_phi h1 ha cap Y hy)
    intro Z hz
    obtain ⟨hm,cl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hm,le_trans (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h1)
      (sub_le_sub_left (min_le_left a 1) 1)) cl⟩
  exact fixed_tail h4 hr bp (min_le_right _ _) mix (small.cluster (exp_pos _).le) hp hp1 many
    (div_mul_cancel₀ _ (by positivity)) room ht ((le_div_iff₀ (by positivity)).mp cost)
    slow ph hh l sub hj big

end Babai.Alt.Agreement
end
