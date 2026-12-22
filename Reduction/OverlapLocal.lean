import Reduction.OverlapDouble

/-! Bridge to the original lists and the one transition threshold. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Overlap
open Rates Tails Decoder
variable {n k K N d : ℕ} {S : Finset (A n)} {g : A n} {F : Finset (Fin n)}
  {r η γ θ σ : ℝ}

/-- The two list assumptions at the original ball. Only n² powers are used.
The integer part in the images is deliberate, since the product is B². -/
structure ListData (S : Finset (A n)) (r : ℝ) (g : A n) : Prop where
  powers : ShortPowers S r g (n^2)
  images : ∀ {t : ℕ} (T : Fin t → Fin n) {d : ℕ}, 0 < d → d ≤ n →
    ((listImages S (2*(⌊r⌋₊:ℝ)) T (colour g d)).card:ℝ) ≤ 2 * exp (2*(volume S (36*r) - volume S r))


theorem list_forecast {q : ℕ} {δ : ℝ} (cfg : Setup n k q η γ δ σ) (hk : start n ≤ k)
    (hr : 0 ≤ r) (rich : ListData S r g)
    (h : Funded S r k η θ) (p : Peak g d) :
    Nonempty (Forecast (ball S r) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S r)) (((n:ℝ)^(η/40))^8)) := by
  obtain ⟨hw,room⟩ := size_room cfg hk h.scale
  have a := cfg.lo
  have b := h.len
  have eq : ball S (⌊r⌋₊:ℝ) = ball S r := by simp [ball]
  have veq : volume S (⌊r⌋₊:ℝ) = volume S r := by simp only [volume,eq]
  have powers : ShortPowers S (⌊r⌋₊:ℝ) g (n^2) := by
    simpa only [ShortPowers,eq] using rich.powers
  have v : volume S (4*(⌊r⌋₊:ℝ)) ≤ volume S (36*r) :=
    volume_le (ball_mono (by linarith [Nat.floor_le hr]))
  let M := times (η/40)
  let U := trainLen M (θ*volume S r) (log n)
  suffices z : Nonempty (Forecast (ball S (⌊r⌋₊:ℝ)) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S (⌊r⌋₊:ℝ))) (((n:ℝ)^(η/40))^8)) by
    simpa only [veq,eq] using z
  refine make_forecast (u:=U) (m:=M) (t:=1/(8*(M:ℝ))) (J:=2*exp
    (2*(volume S (36*r) - volume S r))) ⟨1,one_ball _ _⟩ p (Nat.cast_nonneg _) powers hw room
    (Nat.succ_pos _) b (by positivity) (fun D => rich.images D p.pos p.top) ?_
    (repeated cfg.one h.rate hw) ?_ ?_
  · rw [log_mul (by norm_num) (by positivity),log_exp,log_rpow (Nat.cast_pos.mpr cfg.one)]
    exact le_trans (add_le_add_left log_two_le _) h.accurate
  · have pm : 0 < (M:ℝ) := Nat.cast_pos.mpr b
    exact le_of_eq (by field_simp)
  rw [veq]
  refine le_trans ?_ (h.affordable (q:=q) (by omega) (η:=η) (by linarith [cfg.base]))
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (sub_le_sub_right v _) _) (Nat.cast_nonneg M)) _

theorem one_tail (lim : Limits η γ θ)
    (cfg : Setup n k (k/4) η γ (tailRate (2/100)) (tailRate γ))
    (td : 4*θ ≤ saving (2/100)) (hr : 0 ≤ r) (hk : 72 ≤ k)
    (funds : Funded S r k η θ) (sep : Separated S (4*r)) (base : Level S r k) :
    TailInput (ball S r) (k/24) (exp ((1-4*θ)*volume S r)) (tailRate (2/100)) := by
  obtain ⟨hkn,μ,hm⟩ := base
  have hn : 4 ≤ n := by omega
  have mix := (marginal hm hkn (show 2 ≤ k by omega)).weaken (half_precision hkn (by omega))
  have v : volume S (4*r) ≤ volume S (36*r) := volume_le (ball_mono (by linarith))
  have pos := mul_nonneg lim.tp.le (volume_nonneg S r)
  have grow : volume S (4*r) ≤ (1+4*θ)*volume S r := by linarith [funds.tail.1]
  intro j lo hi J sub big hj
  have price : (j:ℝ)*log n ≤ 4*θ*volume S r := by
    have a := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (show j ≤ k by omega))
      (zero_le_one.trans funds.scale)).trans funds.tail.2
    linarith only [a,pos]
  exact separated_tail hn hr sep mix (by norm_num : (0:ℝ) < 2/100) (by norm_num)
    (large_room cfg (by linarith [cfg.dense,lim.gp])) (by linarith [lim.tp]) td grow
    (by omega) (by omega) price sub hj big

end Babai.Alt.Overlap
end
