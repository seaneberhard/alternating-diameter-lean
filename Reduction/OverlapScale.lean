import Reduction.OverlapPrices

/-! Pay for four records from the original forecast, with one quarter of the
fibre budget each. No transition assumptions on an enlarged ball are needed. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Overlap
open Rates Tails Decoder
variable {n k K N d : ℕ} {S : Finset (A n)} {g : A n} {F : Finset (Fin n)}
  {r η γ θ σ : ℝ}

private lemma resize {B : Finset (A n)} {s H w : ℝ} (pos : 0 < H)
    (f : Forecast B F s H w) :
    Nonempty (Forecast B F (s*B.card/H) (B.card:ℝ) w) := by
  refine ⟨{ f with price := ?_ }⟩
  intro v hv
  rw [← mul_div_assoc,le_div_iff₀ pos]
  exact le_trans (le_of_eq (by ring)) (le_trans
    (mul_le_mul_of_nonneg_right (f.price v hv) (Nat.cast_nonneg (α:=ℝ) B.card))
    (le_of_eq (by ring)))

private lemma four_price {b : ℝ} (hb : 0 < b) (hn : 1 ≤ n) (he : 0 < η) :
    ((n:ℝ)^(-40*(η*↑(k/4 : ℕ)))*b/exp ((1-θ)*log b))^4 *
      exp ((1-4*θ)*log b) / b ≤ (n:ℝ)^(-20*(16*η*↑(k/24 : ℕ))) := by
  have id : exp ((1-θ)*log b)^4 = b^3*exp ((1-4*θ)*log b) := by
    have e : b^3 = exp (3*log b) := by
      rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log hb]
    rw [e,← exp_nat_mul,← exp_add]
    congr 1
    push_cast
    ring
  rw [div_pow,mul_pow,id]
  refine le_trans (le_of_eq ?_) (show ((n:ℝ)^(-40*(η*↑(k/4 : ℕ))))^4 ≤ _ from ?_)
  · have := exp_pos ((1-4*θ)*log b)
    field_simp
  rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
  push_cast
  have a : 2*(↑(k/24 : ℕ):ℝ) ≤ ↑(k/4 : ℕ) := by exact_mod_cast (show 2*(k/24) ≤ k/4 by omega)
  linarith only [mul_le_mul_of_nonneg_left a he.le]

/-- The draft’s list and transition estimates suffice at their original radius. -/
theorem from_forecast (hk : 72 ≤ k) (hr : 0 ≤ r) (hn : 1 ≤ n)
    (he : 0 < η) (tiny : 160000*η ≤ 1) (saving : 640*η ≤ σ) (ht : 0 ≤ θ)
    (room : 8*(k:ℝ) ≤ (n:ℝ)^(η/40)) (many : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (f : Forecast (ball S r) F ((n:ℝ)^(-40*(η*↑(k/4 : ℕ))))
      (exp ((1-θ)*volume S r)) (((n:ℝ)^(η/40))^8))
    (tails : TailInput (ball S r) (k/24) (exp ((1-4*θ)*volume S r)) σ)
    (base : Level S r k) :
    Level S ((repetitions (η/4):ℝ)*(2*(repetitions (η/4):ℝ)+1)*r) (2*k) := by
  have np : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have kp : (72:ℝ) ≤ k := by exact_mod_cast hk
  have e : 4*(k:ℝ) ≤ (n:ℝ)^(4/100:ℝ) := (le_trans (by linarith) room).trans
    (rpow_le_rpow_of_exponent_le np (by linarith))
  have big : 4*k ≤ n := by
    have t := e.trans ((rpow_le_rpow_of_exponent_le np (show (4:ℝ)/100 ≤ 1 by norm_num)).trans_eq
      (rpow_one _))
    exact_mod_cast t
  have enough : 4*k ≤ F.card := by
    have t := e.trans ((rpow_le_rpow_of_exponent_le np (show (4:ℝ)/100 ≤ 47/100 by norm_num)).trans many)
    exact_mod_cast t
  have cap : exp ((1-4*θ)*volume S r) ≤ ((ball S r).card:ℝ) := by
    refine (exp_le_exp.mpr (show (1-4*θ)*volume S r ≤ volume S r by
      linarith only [mul_nonneg ht (volume_nonneg S r)])).trans_eq ?_
    exact exp_log (Vtlean.NonVN.card_pos _ _)
  refine doubling hk hr (F:=F) (σ:=σ) (s:=_) (w:=_)
    ⟨big,e,by omega,many,enough,resize (exp_pos _) f,exp_pos _,cap,by positivity,
      by positivity,by positivity,by linarith,tails,?_⟩ base
  let q := k/24
  have qpos : 0 ≤ (q:ℝ) := Nat.cast_nonneg q
  have bound : 8*(k:ℝ)+2 ≤ 256*q := by
    exact_mod_cast (show 8*k+2 ≤ 256*q by unfold q; omega)
  have eq := mul_le_mul_of_nonneg_left bound he.le
  have eq' := mul_nonneg he.le qpos
  have one : 1 ≤ (n:ℝ)^(η/40) := one_le_rpow np (by positivity)
  refine prices_of_scale (q:=q) (X:=16*η*q) hn (by omega) (by unfold q; omega)
    (by unfold q; omega) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right tiny qpos])
    (by linarith only [mul_le_mul_of_nonneg_right saving qpos]) (by linarith) ?_
    (one_le_pow₀ one) ?_ (four_price (Vtlean.NonVN.card_pos _ _) hn he) ?_
  · have h : 8*((2*k:ℕ):ℝ) ≤ ((n:ℝ)^(η/40))^2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) room 2)
      push_cast
      nlinarith
    refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
    rw [← pow_mul,← rpow_mul_natCast (Nat.cast_nonneg n)]
    apply rpow_le_rpow_of_exponent_le np
    push_cast
    linarith only [eq,eq']
  · rw [← pow_mul,← rpow_mul_natCast (Nat.cast_nonneg n)]
    apply rpow_le_rpow_of_exponent_le np
    push_cast
    linarith only [eq,he,eq']
  · push_cast
    linarith only [eq,he,eq']

end Babai.Alt.Overlap
end
