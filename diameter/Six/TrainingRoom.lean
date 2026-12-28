import Six.CostTrain
import Six.CostRoomNarrow
import Six.CostRoomLoss
import Six.CostRoomProduct
import Six.PromoMass
import Improved.Scale

/-!
Counting the retained training records at the actual row parameters.
See short-conjugates.tex, lines 1995–2011 and 3056–3076. V denotes log |W|,
and U is the list budget ξV.
-/

noncomputable section
namespace Six.Training
open Real Finset Diameter250 Babai.Alt
open CyclePredict PromoHistories PromoMass PromoRetention
open CostTrainRow (Row)
open scoped Classical

private theorem wide_price {t w : ℕ} {L U β : ℝ}
    (ht : t ≤ 23) (hL : 0 < L) (hu : 0 < U) (hp : 0 < β)
    (hw : w ≤ ⌈U / (0.9999 * β * L)⌉₊) :
    0.500001 * L * t * (w : ℝ) ≤ U * (0.500001 * t / (0.9999 * β)) + 12 * L := by
  have ht' : (t:ℝ) ≤ 23 := by exact_mod_cast ht
  calc
    _ ≤ 0.500001 * L * t * (U / (0.9999 * β * L) + 1) :=
      mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hw).trans
        (Nat.ceil_lt_add_one (by positivity)).le) (by positivity)
    _ = U * (0.500001 * t / (0.9999 * β)) + 0.500001 * L * t := by field_simp
    _ ≤ _ := by linarith only [hL, mul_le_mul_of_nonneg_left ht' hL.le]

private theorem scalar_room {r : CostTrain.Column} {z : Row} {k m h l w : ℕ}
    {n U V b v K J : ℝ} (hn : 2 ≤ n) (hL : 10^60 ≤ log n)
    (paid : CostTrain.Valid r z) (hU : U = CostTrain.xi r z * V)
    (hk : (log n)^2 ≤ (k:ℝ)) (reclaim : 0.498*k*log n ≤ U)
    (hm : m = ⌈U/(CostTrain.rate z * log n)⌉₊)
    (hh : h = min m ⌈2 * U / ((0.500001 - CostTrainTail.W (r.delta/100) r.t r.i) * log n)⌉₊)
    (hw : w ≤ ⌈U / (0.9999 * CostTrainTail.beta (r.delta/100) r.t * log n)⌉₊)
    (he : h + l = m)
    (hb : b + r.i*v ≤ (CostTrainTail.W (r.delta/100) r.t r.i + 0.00005) * log n)
    (hK : K ≤ allowance U n (0.0001*V) m h l) (hJ : J ≤ 0.0001*V) :
    ((r.t:ℝ)+2) * CostTrain.theta r z * V + 0.500001 * log n * (2*(h:ℝ) + r.t*(w:ℝ)) +
      U + 2*(l:ℝ)*(b+r.i*v) + 4*K + J +
      ((z.c:ℝ)/1000 - (z.p:ℝ)/10000)*k*log n + 24*(m:ℝ) + 300 ≤ V := by
  have hl : 0 < log n := by linarith only [hL]
  have hk' : (10:ℝ)^40 ≤ k := by nlinarith only [hL,hk]
  have hu : 0 < U := by linarith only [reclaim,hl,mul_le_mul_of_nonneg_right hk' hl.le]
  have hv : 0 < V := pos_of_mul_pos_right (hU ▸ hu) paid.xi_pos.le
  have hu' : U ≤ 0.065*V := hU.le.trans (mul_le_mul_of_nonneg_right paid.xi_lt.le hv.le)
  have hV : 10^20 * log n ≤ V := by
    linarith only [reclaim,hl,hu',mul_le_mul_of_nonneg_right hk' hl.le]
  have ha : 0.0069 ≤ CostTrain.rate z := by
    unfold CostTrain.rate CostTrainRow.a
    linarith only [paid.row.alpha_low]
  have ha' : CostTrain.rate z ≤ 1 := by
    unfold CostTrain.rate CostTrainRow.a
    linarith only [paid.row.alpha_high]
  have cp : 0 ≤ (z.c:ℝ)/1000 - (z.p:ℝ)/10000 := by
    linarith only [paid.row.two_p_le,paid.row.b_le_c,paid.row.p_low]
  have hc := mul_le_mul_of_nonneg_left
    (show k * log n ≤ 2.015 * U by linarith only [hu,reclaim]) cp
  have loss := CostRoomLoss.loss hL hn hu hu' hV ha hm he hb hK hJ
  have wide := wide_price paid.tail.count hl hu paid.tail.beta_pos hw
  have narrow := CostRoomNarrow.narrow hu hl paid.tail.W_nonneg paid.tail.W_lt
    paid.tail.a_pos ha' hm hh he
  have fee := mul_le_mul_of_nonneg_right paid.price.le hv.le
  unfold CostTrain.fee CostTrainTail.tail at fee
  rw [add_mul, mul_right_comm (CostTrain.xi r z), ← hU] at fee
  linarith only [fee,narrow,wide,hc,loss,hV,hl]

/-- For a record consisting entirely of initial letters the two allowances
K,J can both be set to zero. -/
theorem no_tail {m : ℕ} {U V n : ℝ} (hv : 0 ≤ V) :
    0 ≤ allowance U n (0.0001*V) m m 0 ∧ 0 ≤ 0.0001*V := by
  unfold allowance
  by_cases hm : m = 0
  · simp only [hm, Nat.cast_zero, div_zero, log_zero, mul_zero, zero_mul, sub_zero, zero_add]
    constructor <;> positivity
  · rw [div_self (by positivity : (m:ℝ) ≠ 0), log_one, Nat.cast_zero, mul_zero, zero_mul,
      sub_zero, zero_add]
    constructor <;> positivity

/-- Count the records for the actual retained subset of the auxiliary draw
space. The right side reserves the factor needed by the joint comparison. -/
theorem hroom {n d D s w m h l k : ℕ} {X : Type} [Fintype X]
    {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)]
    {r : CostTrain.Column} {z : Row} {U B b v K J : ℝ}
    {W : Finset (A n)} {C : Finset (Fin D × Equiv.Perm (Fin n))}
    {pool : Finset (PromoRecovery.Draw (colour u d) (Fin n) (Fin D) X r.t w m)}
    (P : Setup u d X D s r.t w h m)
    (hn : Room n) (paid : CostTrain.Valid r z)
    (hU : U = CostTrain.xi r z * log W.card)
    (hk : (log n)^2 ≤ (k:ℝ)) (reclaim : 0.498*k*log n ≤ U)
    (hm : m = ⌈U/(CostTrain.rate z * log n)⌉₊)
    (hh : h = min m ⌈2 * U / ((0.500001 - CostTrainTail.W (r.delta/100) r.t r.i) * log n)⌉₊)
    (hw : w ≤ ⌈U / (0.9999 * CostTrainTail.beta (r.delta/100) r.t * log n)⌉₊)
    (he : h + l = m) (hs : s = 2*h + r.t*w)
    (hb : b + r.i*v ≤ (CostTrainTail.W (r.delta/100) r.t r.i + 0.00005) * log n)
    (hK : K ≤ allowance U n (0.0001*log W.card) m h l) (hJ : J ≤ 0.0001*log W.card)
    (hW : W.Nonempty) (hBW : P.B.card = W.card)
    (hC : (C.card:ℝ) ≤ D*B) (hB : log B ≤ (1 + CostTrain.theta r z)*log W.card)
    (hF : log n - log (colour u d).card ≤ 0.500001*log n)
    (hX : 0.00001*(colour u d).card ≤ (Fintype.card X:ℝ))
    (hp : (10:ℝ)^(-100:ℤ) * (draws P).card ≤ (pool.card:ℝ)) :
    (C.card:ℝ)^(r.t+2) * ((n:ℝ)^s * exp U *
      exp (2 * l * log (colour u d).card + 2 * l * (b + r.i * v) + 4 * K + J)) ≤
      pool.card * ((W.card:ℝ) * (n:ℝ)^(-((z.c:ℝ)/1000 - (z.p:ℝ)/10000)*(k:ℝ))) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (by have := hn.size; omega : 2 ≤ n)
  have hn0 := hn.pos
  have hW' : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hW)
  by_cases hc : C.card = 0
  · rw [hc, Nat.cast_zero, zero_pow (by omega : r.t+2 ≠ 0), zero_mul]
    positivity
  have hc' : (0:ℝ) < C.card := by positivity
  have hB' := pos_of_mul_pos_right (hc'.trans_le hC) (Nat.cast_nonneg D)
  have hD' := pos_of_mul_pos_left (hc'.trans_le hC) hB'.le
  have hF' : (0:ℝ) < (colour u d).card :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_coe_sort.mp inferInstance))
  have hX' : 0 < (Fintype.card X:ℝ) := lt_of_lt_of_le (by positivity) hX
  rw [draws_card, hBW] at hp
  push_cast at hp
  have hp' : 0 < (pool.card:ℝ) := lt_of_lt_of_le (by positivity) hp
  exact CostRoomProduct.product hc' hF' hX' hB' hD' hW' hp' hn0 hC hB hp hX hF he hs
    (scalar_room hn' hn.long paid hU hk reclaim hm hh hw he hb hK hJ)

end Six.Training
#print axioms Six.Training.hroom
