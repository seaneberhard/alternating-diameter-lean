import Six.PromoFinal
import Six.TrainingSamples
import Six.CostTrialPlan
import Six.CostTrialZero
import Six.CostTrialRates
import Six.CostTrialConcentration
import Six.CostTrialLimit

/-! The actual rank selector and finite error bound in the training
construction, short-conjugates.tex lines 3011–3076 and 3102–3149. -/

noncomputable section
namespace Six.Training
open Real Finset Babai.Alt Diameter250
open PromoMass PromoHistories CyclePredict PromoCert PromoRetention
open PromoStrong PromoKernel PromoSuccess PromoTrials MomentTraining
open scoped Classical

variable {n d D t w h m : ℕ} {u : A n} [Nonempty (colour u.val d)]
  {W : Finset (A n)} {V U : ℝ}

private theorem smooth_cost (hn : Room n) {α : ℝ} (ha : 0.007 < α) :
    100000/((n:ℝ)-1) ≤ α*log n := by
  have hsize : (10000:ℝ) ≤ n := by exact_mod_cast hn.size
  apply le_trans (b:=100000)
  · rw [div_le_iff₀ (sub_pos.mpr hn.one)]
    linarith only [hsize]
  linarith only [hn.long,mul_le_mul_of_nonneg_right ha.le hn.plus.le]

private theorem closed_image (sym : ∀ g ∈ W, g⁻¹ ∈ W) :
    ∀ g ∈ W.image Subtype.val, g.symm ∈ W.image Subtype.val := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  exact mem_image.mpr ⟨a⁻¹,sym a ha,rfl⟩

theorem selected_plan [NeZero n] (hn : Room n)
    (best : Peak u.val d) (hD : 4*d ≤ D) (hd : 0 < D)
    (sym : ∀ g ∈ W, g⁻¹ ∈ W)
    (images : ∀ {i : ℕ} (y : Fin i → Fin n),
      log (peak (colour u.val d) W y).card ≤ U)
    (hV : 0 < V) (hs : 100000/((n:ℝ)-1) ≤ V)
    (hw : U / (0.9999 * V) ≤ (↑(w+1:ℕ) : ℝ)) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X)
        (P : Setup u.val d X D (2*h+t*w) t w h m),
      P.e = Function.Embedding.subtype (fun j => j ∈ colour u.val d) ∧
      P.B = W.image Subtype.val ∧ P.N = (n:ℝ) ∧ (∀ i, P.σ i = u.val ^ i.val) ∧
      (∀ i x, (P.τ i x).val = (u.val ^ i.val) x) ∧
      0.00001*(colour u.val d).card ≤ (Fintype.card X:ℝ) ∧
      (∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x)) ∧ Coverage P hd V := by
  obtain ⟨X,fin,ne,P,e,B,N,σ,τ,size,choice⟩ :=
    CostTrialPlan.plan (D:=D) (t:=t) (w:=w) (h:=h) (m:=m) best (W.image Subtype.val)
  rcases choice with ⟨ht,small⟩ | ⟨ht,full,stable⟩
  · have hB : ∀ g ∈ P.B, g.symm ∈ P.B := B.symm ▸ closed_image sym
    have hi (y : Fin (w+1) → Fin n) : log (PromoInsert.imagesIn P.e P.B y).card ≤ U := by
      rw [e,B]
      exact images y
    have hN : 1 < P.N := by rw [N]; exact hn.one
    obtain ⟨sel,stable,cover⟩ := PromoStrong.wide_trials P best.pos hD σ τ hN small ht hB
      (one_lt_exp_iff.mpr hV)
      (by rw [log_exp]; exact hw) (by rw [log_exp,N]; exact hs) hi
    rw [log_exp] at cover
    exact ⟨X,fin,ne,{P with select := sel},e,B,N,σ,τ,size,stable,cover⟩
  · exact ⟨X,fin,ne,P,e,B,N,σ,τ,size,stable,CostTrialZero.zero P hd ht full τ V⟩

omit [Nonempty (colour u.val d)] in
theorem error_bound {v : CostTrain.Column} {b : CostTrainRow.Row} {l : ℕ}
    (hn : Room n) (best : Peak u.val d) (paid : CostTrain.Valid v b)
    (hf : ((colour u.val d).card:ℝ) ≤ (n:ℝ)^(0.524:ℝ))
    (divs : (d.divisors.card:ℝ) ≤ (n:ℝ)^(0.000001:ℝ))
    (hU : 0 < U) (hu : U ≤ 0.065*V) (hV : 10^119*log n ≤ V)
    (hm : m = ⌈U/(CostTrain.rate b * log n)⌉₊) (hl : l ≤ m) :
    let δ := (v.delta:ℝ)/100
    error n ((colour u.val d).card/(n:ℝ)^δ)
      ((max 0 (1-δ-v.i*(δ-0.524))+0.00005)*log n) (0.0001*V) u.val d l v.i ≤ (10:ℝ)^(-100:ℤ) := by
  intro δ
  have ha : 0.0069 ≤ CostTrain.rate b := by
    unfold CostTrain.rate CostTrainRow.a
    linarith only [paid.row.alpha_low]
  have hi := paid.tail.index.trans paid.tail.count
  exact (add_le_add (CostTrialConcentration.concentration hn.long hU hu hV ha hm hl hi)
    (CostTrialLimit.normalizer (δ:=δ) hn best hf hi divs)).trans (by norm_num)

theorem samples (room : Room n)
    (divs : ∀ d : ℕ, d ≤ n → (d.divisors.card : ℝ) ≤ (n:ℝ)^(0.000001:ℝ)) : Samples n := by
  intro _ u d _ v b k W F U _ _ paid hδ _ best maxF _ hW sym images reclaim hk _
  let δ := (v.delta:ℝ)/100
  let β := CostTrainTail.beta δ v.t
  let α := CostTrainRow.alpha (b.c/1000) (b.p/10000) (b.out/100)
  let D := ⌊(n:ℝ)^δ⌋₊
  let V := log (W.card:ℝ)
  let ε := 0.0001*V
  let m := ⌈U/(CostTrain.rate b * log n)⌉₊
  let h := min m ⌈2*U/((0.500001-CostTrainTail.W δ v.t v.i)*log n)⌉₊
  let l := m-h
  let w := ⌈U / (0.9999*β*log n)⌉₊
  let Δ := (F.card:ℝ)/(n:ℝ)^δ
  let B := (max 0 (1-δ-v.i*(δ-0.524))+0.00005)*log n
  have hl := room.plus
  have hp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hU : 0 < U := lt_of_lt_of_le (by positivity) reclaim
  have hV : 0 < V := pos_of_mul_pos_right hU paid.xi_pos.le
  have hε : 0 < ε := mul_pos (by norm_num) hV
  have hu : U ≤ 0.065*V := mul_le_mul_of_nonneg_right paid.xi_lt.le hV.le
  have hα : 0 < α := lt_trans (by norm_num) paid.row.alpha_low
  have hβ : 0 < β := paid.tail.beta_pos
  have dm : (d:ℝ) ≤ (n:ℝ)^(0.524:ℝ) := (Nat.cast_le.mpr best.length).trans maxF
  obtain ⟨hD,hs,_⟩ := CostTrialRates.rates room hδ dm paid.tail.count hβ
  have hd : 0 < D := lt_of_lt_of_le (Nat.mul_pos (by decide) best.pos) hD
  have cut : (F.card:ℝ) ≤ 2 * Δ * D :=
    CostTrialRates.cut room hδ F.card (by positivity)
  have hΔ : 0 ≤ Δ := by unfold Δ; positivity
  have ht : 0 < h := by
    have hp := paid.tail.a_pos
    have sub : 0 < 0.500001-CostTrainTail.W δ v.t v.i := sub_pos.mpr paid.tail.W_lt
    exact lt_min (Nat.ceil_pos.mpr (by positivity)) (Nat.ceil_pos.mpr (by positivity))
  have hm : h ≤ m := min_le_left _ _
  have len : h+l=m := Nat.add_sub_of_le hm
  have hw : U / (0.9999 * (β * log n)) ≤ (↑(w+1:ℕ) : ℝ) := by
    rw [← mul_assoc]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ w))
  have narrow : U / (0.9999 * (α * log n)) ≤ (↑(m+1:ℕ) : ℝ) := by
    rw [← mul_assoc]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ m))
  have count {k : ℕ} (x : Fin k → Fin n) : log (peak F W x).card ≤ U := by
    by_cases he : (peak F W x).card = 0
    · rw [he,Nat.cast_zero,log_zero]
      exact hU.le
    exact (log_le_iff_le_exp (by positivity)).mpr (images x)
  obtain ⟨X,fin,ne,P,e,Ball,N,σ,τ,size,stable,ok⟩ :=
    selected_plan (t:=v.t) (m:=m) (h:=h) room best hD hd sym count (mul_pos hβ hl) hs hw
  have counts {k : ℕ} (x : Fin k → Fin n) :
      log (PromoInsert.imagesIn P.e P.B x).card ≤ U := by
    rw [e,Ball]
    exact count x
  have hB : ∀ g ∈ P.B, g.symm ∈ P.B := Ball.symm ▸ closed_image sym
  have neB : P.B.Nonempty := Ball.symm ▸ hW.image Subtype.val
  have dn : F.card ≤ n := by simpa using F.card_le_univ
  have hN : 1 < P.N := N.symm ▸ room.one
  have hc : (F.card:ℝ) ≤ P.N := N.symm ▸ Nat.cast_le.mpr dn
  have div := divs d (best.length.trans dn)
  have scale := CostTrialConcentration.scale room.long hk reclaim hu
  have err : error P.N Δ B ε u.val d l v.i ≤ (10:ℝ)^(-100:ℤ) := by
    rw [N]
    exact error_bound room best paid maxF div hU hu scale (m:=m) rfl (Nat.sub_le _ _)
  let K := allowance U P.N ε m h l
  let G := (draws P).filter ((actual P).Good len v.i F.card B (β*log n) K ε (Equiv.refl _))
  have large : (10:ℝ)^(-100:ℤ) * (draws P).card ≤ (G.card:ℝ) :=
    retention P σ τ best hd cut hΔ stable len ht paid.tail.index hN hc hB hε hU.le counts ok err
  have pos : 0 < (draws P).card := by
    have h₁ := card_pos.mpr neB
    have h₂ := card_pos.mpr best.positive
    rw [draws_card]
    positivity
  have ready : G.Nonempty := by
    apply card_pos.mp
    exact (Nat.cast_pos (α:=ℝ)).mp (lt_of_lt_of_le (by positivity) large)
  have success := PromoFinal.success P room best div maxF paid.tail.count paid.tail.zero (β:=β)
    (fun _ => rfl) σ τ hN (fun x => by rw [e]; rfl) stable hB neB hd cut hc len ht
    paid.tail.index hU.le hε counts (fun _ _ => counts) hα narrow
    (by rw [N]; exact smooth_cost room paid.row.alpha_low) (fun _ => err) ok G rfl ready
  refine ⟨{
    X := X, D := D, s := 2*h+v.t*w, w := w, h := h, l := l, m := m, P := P,
    β := B, δ := β*log n, K := K, J := ε, first := 1/(n:ℝ)^α,
    second := 1/exp (v.t * (β*log n)), G := G,
    shift := rfl, steps := σ, ball := Ball, letters := e, mass := hN, level := rfl,
    initial := rfl, wide := le_rfl, len := len, total := rfl, fee := ?_, overhead := ?_,
    last := le_rfl, size := size, sub := filter_subset _ _, portion := large, ready := ready,
    keep := fun _ y => (mem_filter.mp y).2, success := success }⟩
  · dsimp only [B,CostTrainTail.W,β,δ]
    exact le_of_eq (by ring)
  · unfold K
    rw [N]

/-- Every applicable entry of the training table admits its actual
finite experiment once n is sufficiently large. -/
theorem eventually_samples : ∀ᶠ n : ℕ in Filter.atTop, Samples n := by
  filter_upwards [eventually_room,CostTrialDivisor.eventually_divisors] with n hn hd
  exact samples hn hd

end Six.Training
#print axioms Six.Training.eventually_samples
