import SoftPosterior

/-! Pay the constant in the trace bound with n^(q/10000).
The original lower bound on q already suffices. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.XIII

variable {n k q : ℕ} {S : Finset (A n)} {r : ℝ}

theorem transfer_price_fine (hn : Room n) (hk : start n ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hq : q = (146*k+999)/1000)
    (lev : SoftLevel S r k) :
    4 * (exp (-(29/1000:ℝ)*volume S r) + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) +
        (n:ℝ)^((q:ℝ) - (349/2000:ℝ)*k) ≤ (n:ℝ)^(-(1895/10000:ℝ)*q) := by
  have large := hn.start_low.trans hk
  have upper : 10000 * (q:ℝ) ≤ 1461 * (k:ℝ) := by
    exact_mod_cast (show 10000*q ≤ 1461*k by omega)
  have lower : 1100 ≤ (q:ℝ) := by
    exact_mod_cast (show 1100 ≤ q by omega)
  have diag : exp (-(29/1000:ℝ)*volume S r) ≤ (n:ℝ)^(-(1896/10000:ℝ)*q) := by
    rw [Real.rpow_def_of_pos hn.pos, Real.exp_le_exp]
    linarith only [soft_level_volume hn lev small,
      mul_le_mul_of_nonneg_right upper hn.plus.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hn.plus.le]
  have err : (n:ℝ)^((q:ℝ) - (349/2000:ℝ)*k) ≤ (n:ℝ)^(-(1896/10000:ℝ)*q) := by
    apply Real.rpow_le_rpow_of_exponent_le hn.one.le
    linarith only [upper, Nat.cast_nonneg (α:=ℝ) k]
  have factor : 13 ≤ (n:ℝ)^((1/10000:ℝ)*q) := by
    rw [← Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hn.pos _),
      Real.log_rpow hn.pos]
    linarith only [mul_le_mul_of_nonneg_right lower hn.plus.le, hn.long,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 13)]
  calc
    _ ≤ 13 * (n:ℝ)^(-(1896/10000:ℝ)*q) := by linarith only [diag,err]
    _ ≤ (n:ℝ)^((1/10000:ℝ)*q) * (n:ℝ)^(-(1896/10000:ℝ)*q) :=
      mul_le_mul_of_nonneg_right factor (Real.rpow_pos_of_pos hn.pos _).le
    _ = _ := by rw [← Real.rpow_add hn.pos]; congr 1; ring

end Diameter250.XIII

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Direct Diameter250.XIII

theorem trace_bound_fine {n k i j q : ℕ} {S C : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {ν : Law C}
    {P : Tuples n (i+j)} {F : Finset (Fin n)} {u : Tuples n q → ℝ}
    (hn : Diameter250.Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hq : q = (146*k+999)/1000) (hp : i+j ≤ k)
    (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (diff : (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^(-(349/1000:ℝ)*k))
    (hr : 0 ≤ r) (sep : Separated804 S (100*r)) (lev : SoftLevel S r k)
    {T : Type} {R : A n × A n → Finset T} (ρ : ∀ t, Law (R t))
    (J : A n × A n → T → Finset (A n))
    (sub : ∀ t, ∀ z ∈ R t, J t z ⊆ ball S r) (hj : ∀ t z, (J t z).Nonempty)
    (recip : ∀ t, (ρ t).mean (fun z => ((J t z).card:ℝ)⁻¹) ≤ exp (-(29/1000:ℝ)*volume S r)) :
    (μ.independent μ).mean (fun t => (ρ t).mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * energy (gram (Law.uniform (hj t z)) (shifted u v))))) ≤
      ((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(1895/10000:ℝ)*q) := by
  let π₀ := μ.independent μ
  let D (t : A n × A n) := energy (delta μ ν (jointEvent P F t) u)
  let a := ((F.card:ℝ)/n)^(i+j)
  have ha : 0 ≤ a := by unfold a; positivity
  have bound : π₀.mean (fun t => √(D t)) ≤ √(a^2 * (n:ℝ)^(-(349/1000:ℝ)*k)) := by
    apply Real.le_sqrt_of_sq_le
    have av := π₀.jensen (fun t => √(D t))
    have nn (t) : 0 ≤ D t := energy_nonneg _
    simp only [sq_sqrt (nn _)] at av
    exact av.trans diff
  have cost : slots n q * π₀.mean (fun t => √(D t)) ≤
      a * (n:ℝ)^((q:ℝ) - (349/2000:ℝ)*k) := by
    have pos := hn.pos
    refine (mul_le_mul_of_nonneg_left bound (by unfold slots; positivity : 0 ≤ slots n q)).trans ?_
    refine (mul_le_mul_of_nonneg_right (slots_le n q) (sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha, mul_left_comm, Real.sqrt_eq_rpow,
      ← Real.rpow_mul pos.le, ← Real.rpow_natCast, ← Real.rpow_add pos]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn.one.le (le_of_eq (by ring))) ha
  let noise := exp (-(29/1000:ℝ)*volume S r) + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)
  have transfer (t : A n × A n) :
      (ρ t).mean (fun z => μ.mean (fun v =>
        bit (jointEvent P F t v) * energy (gram (Law.uniform (hj t z)) (shifted u v)))) ≤
        4 * a * noise + slots n q * √(D t) := by
    refine ((ρ t).mono (fun z _ => gram_transfer μ ν (jointEvent P F t) u
      (Law.uniform (hj t z)))).trans ?_
    rw [(ρ t).mean_add, (ρ t).const]
    exact add_le_add (base_sharp13 exacts hn hk small hp hq P F t hu norm off sep hr
      (ρ t) (J t) (sub t) (hj t) (recip t)) le_rfl
  refine (π₀.mono (fun t _ => transfer t)).trans ?_
  rw [π₀.mean_add, π₀.const, π₀.scale]
  refine (add_le_add le_rfl cost).trans ?_
  rw [mul_comm 4 a, mul_assoc a 4, ← mul_add]
  exact mul_le_mul_of_nonneg_left (transfer_price_fine hn hk small hq lev) ha

end Babai.Alt.Reading.Arrow
end

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Classical Direct Overlap Thirteen Diameter250.XIII

private theorem uniform_orbit_fine (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (tr : MulAction.IsPretransitive G X) :
    (Law.uniform (univ_nonempty (α := G))).Mixes X 0 := by
  intro f _ x
  change |unif (fun g : G => f (g • x)) - unif f| ≤ 0 * unif f
  rw [unif_orbit, sub_self, abs_zero, zero_mul]

/-- The same uniform law supplies every tuple prescription in the comparison. -/
private theorem posterior_comparison_fine {n k : ℕ} (room : 2*k+2 ≤ n) :
    ∃ C : Finset (A n), ∃ ν : Law C, ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0 := by
  refine ⟨univ, Law.uniform (univ_nonempty (α:=A n)), ?_⟩
  intro h hh
  exact uniform_orbit_fine (A n) (Tuples n h) (transitive (by omega))

/-- A nonempty fibre is needed only on the support of the record law.
Off the support of the two masks we use the full ball. -/
theorem posterior_fine {n k i j q : ℕ} {S : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {F : Finset (Fin n)}
    {P : Tuples n (i+j)} {u : Tuples n q → ℝ}
    (hn : Diameter250.Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hr : 0 ≤ r) (sep : Separated804 S (100*r))
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hq : q = (146*k+999)/1000)
    (hm : μ.Mixes (Tuples n k) (softError n k))
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    {T : Type} {R : Finset T} (ρ : Law R)
    (H : A n × A n → T → Finset (A n))
    (sub : ∀ t z, H t z ⊆ ball S r)
    (ne : ∀ t, ∀ z ∈ R, (H t z).Nonempty)
    (recip : ∀ t ∈ ball S r ×ˢ ball S r,
      ρ.mean (fun z => ((H t z).card:ℝ)⁻¹) ≤ exp (-(29/1000:ℝ)*volume S r)) :
    (μ.independent μ).mean (fun t => ρ.mean (fun z => μ.mean (fun v =>
      bit (jointEvent P F t v) * posteriorHS (H t z) (shifted u v) ^ 2))) ≤
        ((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(1895/10000:ℝ)*q) := by
  have big : 4*k ≤ n := by
    have hlog : 2 ≤ log (n:ℝ) := by linarith only [hn.long]
    have h : 4 ≤ log (n:ℝ)^10 :=
      (by norm_num : (4:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) hlog 10)
    have b := hn.power (by norm_num : (2:ℝ)/1000 + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    exact_mod_cast (mul_le_mul h small (Nat.cast_nonneg _) (by positivity)).trans b
  have hk₀ := hn.start_low.trans hk
  have lev : SoftLevel S r k := ⟨by omega, μ, hm⟩
  obtain ⟨_, ν, exacts⟩ := posterior_comparison_fine (n:=n) (k:=k) (by omega)
  have err := positive_difference_soft hn hk small hq hi hj hm (exacts k (by omega))
    F many P hu norm off
  let B := ball S r
  let J := fun (t : A n × A n) (z : T) =>
    if t ∈ B ×ˢ B ∧ z ∈ R then H t z else B
  have js : ∀ t, ∀ z ∈ R, J t z ⊆ ball S r := by
    intro t z _
    unfold J
    split
    · exact sub t z
    exact Subset.refl _
  have jn : ∀ t z, (J t z).Nonempty := by
    intro t z
    unfold J
    split
    · rename_i h
      exact ne t z h.2
    exact ⟨1, one_ball _ _⟩
  have av : ∀ t, ρ.mean (fun z => ((J t z).card:ℝ)⁻¹) ≤
      exp (-(29/1000:ℝ)*volume S r) := by
    intro t
    by_cases ht : t ∈ B ×ˢ B
    · refine le_trans (le_of_eq ?_) (recip t ht)
      exact ρ.congr fun z hz => by rw [show J t z = H t z from ite_eq_left ⟨ht,hz⟩]
    refine ρ.cap _ _ ?_
    intro z _
    rw [show J t z = B from ite_eq_right (fun h => ht h.1)]
    have h : 0 < (B.card:ℝ) := Vtlean.NonVN.card_pos _ _
    rw [← Real.exp_log h, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    change -volume S r ≤ _
    linarith only [volume_nonneg S r]
  have main := trace_bound_fine hn hk small hq (show i+j ≤ k by omega) exacts
    hu norm off err hr sep lev (R:=fun _ => R) (fun _ => ρ) J js jn av
  refine le_trans (le_of_eq ?_) main
  apply Law.congr
  intro t ht
  apply ρ.congr
  intro z hz
  apply μ.congr
  intro v _
  have e : J t z = H t z := ite_eq_left ⟨ht,hz⟩
  rw [← e, posteriorHS_sq_of_nonempty (jn t z)]

end Babai.Alt.Reading.Arrow
end
