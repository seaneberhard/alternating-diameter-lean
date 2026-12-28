import Six.TrainingLimits
import Six.TrainingRoom
import Six.PromoCert
import Six.TrainingHeader

/-! The report prices at one training row. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving CyclePredict PromoHistories PromoMass PromoRetention
open PromoCert PromoMoment PromoKernel PromoSplit PromoPrefix MomentTraining
open scoped Classical

variable {n d : ℕ} {u : A n} {v : CostTrain.Column} {b : CostTrainRow.Row}

structure Trial (u : A n) (d : ℕ) (v : CostTrain.Column) (b : CostTrainRow.Row)
    (W : Finset (A n)) (U : ℝ) [Nonempty (colour u.val d)] [NeZero n] where
  X : Type
  [fin : Fintype X]
  D : ℕ
  s : ℕ
  w : ℕ
  h : ℕ
  l : ℕ
  m : ℕ
  P : Setup u.val d X D s v.t w h m
  β : ℝ
  δ : ℝ
  K : ℝ
  J : ℝ
  first : ℝ
  second : ℝ
  G : Finset (Aux (colour u.val d) (Fin D) X v.t w m)
  shift : D = ⌊(n:ℝ)^((v.delta:ℝ)/100)⌋₊
  steps : ∀ i, P.σ i = u.val ^ i.val
  ball : P.B = W.image Subtype.val
  letters : P.e = Function.Embedding.subtype fun j => j ∈ colour u.val d
  mass : 1 < P.N
  level : m = ⌈U/(CostTrain.rate b * log n)⌉₊
  initial : h = min m ⌈2 * U / ((0.500001-CostTrainTail.W (v.delta/100) v.t v.i) * log n)⌉₊
  wide : w ≤ ⌈U / (0.9999 * CostTrainTail.beta (v.delta/100) v.t * log n)⌉₊
  len : h+l=m
  total : s = 2*h + v.t*w
  fee : β + v.i*δ ≤ (CostTrainTail.W (v.delta/100) v.t v.i + 0.00005) * log n
  overhead : K ≤ allowance U n (0.0001*log W.card) m h l
  last : J ≤ 0.0001*log W.card
  size : 0.00001*(colour u.val d).card ≤ (Fintype.card X:ℝ)
  sub : G ⊆ draws P
  portion : (10:ℝ)^(-100:ℤ) * (draws P).card ≤ (G.card:ℝ)
  ready : G.Nonempty
  keep : ∀ y ∈ G, (actual P).Good len v.i (colour u.val d).card β δ K J (Equiv.refl _) y
  success : 1000 / C₁ ≤ (Babai.Law.uniform ready).prob
    (fun y => ((colour u.val d).card:ℝ) ≤
      (certified P first second (width n (b.c/1000) (b.p/10000) (b.out/100)) y).card * C₁)

end Six.Training
