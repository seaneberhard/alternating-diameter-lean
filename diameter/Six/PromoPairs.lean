import Six.PromoBudget
import Six.PromoNoWide

/-! False answer bound on the entire training sample space,
paper.tex 3030–3040. -/

noncomputable section
open Finset Real
open Six.PromoMass Six.PromoBudget Six.PromoHistories Six.PromoDecoder
open Six.PromoAverage Six.PromoShift Six.PromoDistribution Six.PromoRecovery
open Six.CyclePredict Six.PromoCert Six.PromoCross Six.PromoRetention
open scoped Classical

namespace Six.PromoPairs

set_option maxHeartbeats 260000

variable {n s t w h m d D : ℕ} {X : Type}
  {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)]
  (P : Setup u d X D s t w h m) (Z : Original u d t w)

def accept (R : ℝ) (K : Kernel u d) (y : Fin n) :=
  univ.filter fun x => 1/R ≤ K.p y x

omit [Nonempty (colour u d)] in
theorem size {R : ℝ} (hr : 0 < R) (K : Kernel u d) (y : Fin n) :
    ((accept R K y).card:ℝ) ≤ R := by
  have he := (sum_le_sum (s:=accept R K y) (f:=fun _ => 1/R) (g:= K.p y)
    (fun _ h => (mem_filter.mp h).2)).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => K.nonneg _ x)).trans_eq (K.mass y))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hr,one_mul] at he
  exact he

variable (hσ : ∀ i, P.σ i = u ^ i.val)
  (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x)
  (hN : 1 < P.N)
  (L : Ranks P Z)

include hσ hτ in
theorem score {b : ℕ} {T : Type} (f : T ↪ colour u d) (g : Equiv.Perm (Fin n))
    (a : Fin b → colour u d) (l : Fin b → T) (i : Fin D)
    (hl : ∀ c, f (l c) = (P.τ i).symm (a c)) (x : colour u d) (y : Fin n) :
    checkTest P (encodeTest P.e P.σ (Equiv.refl _) f (i,g,l)) x y =
      (kernel P.e P.B hN (previous P.e g a b le_rfl)).p ((u ^ i.val) y) ((u ^ i.val) x) := by
  let rows := fun j : Fin b =>
    let z := record f P.e (l j)
    (z,z)
  change query P.e P.B P.N Prod.fst (P.τ i) (g ∘ P.σ i) (b,rows) (x,y) = _
  rw [hσ]
  refine (previous_eq P.e P.B P.N P.τ (restrict P hσ) g a le_rfl Prod.fst rows i ?_
    (x,y)).trans (shifted_kernel _ _ hN _ hτ _ _ _ _)
  intro j _
  simp only [rows,record,hl]

def bound (u : Equiv.Perm (Fin n)) (d t : ℕ) (Δ R K : ℝ) :=
  3 * R ^ 2 * ((colour u d).card * (1 + Real.log n) * d.divisors.card) +
    (n:ℝ) * (K * R ^ 2 * (3 * Δ) ^ (t + 1))

include hσ hτ hN in
theorem one_list (peak : Peak u d) {Δ R K : ℝ}
    (hn : 0 < D) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D)
    (hΔ : 0 ≤ Δ) (hR : 0 < R) (hK : 0 < K) (ht : t=0 → K=1)
    (b : TwoLists m X) :
    avg (fun v i j => pairs P (1/R) (1/K) (shiftedDraw P Z L v i j b)) ≤
      bound u d t Δ R K := by
  let A := fun l => kernel P.e P.B hN (wideRule P Z l)
  let B (v) (g) (x : Fin m → X) :=
    kernel P.e P.B hN (previous P.e g (P.select (broad P Z v) ∘ x) m le_rfl)
  let T := fun v => accept R (B v Z.g₁ b.1)
  let T' := fun v => accept R (B v Z.g₂ b.2)
  let allow := fun z v => univ.filter fun x => 1/K ≤ (panel hn A z).wide univ v x
  have hgate : ∀ z v x, x ∈ allow z v → 1 ≤ K * (panel hn A z).wide univ v x := by
    intro z v x hx
    rw [mul_comm]
    exact (div_le_iff₀ hK).mp (mem_filter.mp hx).2
  have ub : (narrow u d hn T).joint (narrow u d hn T') (fun _ => (D : ℝ)⁻¹ ^ t)
      (fun v i j => ∑ x, (((narrow u d hn T).answers (narrow u d hn T')
        allow v i j x).card : ℝ)) ≤ bound u d t Δ R K := by
    by_cases hp : 0 < t
    · simpa only [Fintype.card_fin, bound] using shifted_list peak hn hcut hΔ hR.le hK.le hp A T T'
        (fun _ _ => size hR _ _) (fun _ _ => size hR _ _) allow hgate
    · have eq : t=0 := Nat.eq_zero_of_not_pos hp
      subst t
      refine (PromoNoWide.shifted_list peak hn hcut hΔ hR.le T T'
        (fun _ _ => size hR _ _) (fun _ _ => size hR _ _) allow).trans_eq ?_
      rw [bound, ht rfl, Fintype.card_fin]
      ring
  refine le_trans ?_ ub
  change _ ≤ avg (fun v i j => ∑ x, (((narrow u d hn T).answers (narrow u d hn T')
    allow v i j x).card : ℝ))
  refine PromoSuccess.avg_mono fun v i j => ?_
  unfold PromoBudget.pairs
  refine sum_le_sum fun x _ => Nat.cast_le.mpr (card_le_card ?_)
  intro y hy
  let z := shiftedDraw P Z L v i j b
  obtain ⟨hz,hz',hw⟩ := (mem_filter.mp hy).2
  have tw (l) : checkTest P ((P.code (Equiv.refl _) z).1 l) x y =
      (panel hn A y).p l (v l) x :=
    score P hσ hτ hN (Function.Embedding.refl _) (Z.g l) (Z.x l)
      ((P.τ (v l)).symm ∘ Z.x l) (v l) (fun _ => rfl) x y
  have eq : (∏ l, checkTest P ((P.code (Equiv.refl _) z).1 l) x y) =
      (panel hn A y).wide univ v x := prod_congr rfl fun l _ => tw l
  let f := P.select (broad P Z v)
  have e₁ := score P hσ hτ hN f Z.g₁ (f ∘ b.1) (backLists P Z L v i j b).1 i
    (fun c => L.spec v i (b.1 c)) x y
  have e₂ := score P hσ hτ hN f Z.g₂ (f ∘ b.2) (backLists P Z L v i j b).2 j
    (fun c => L.spec v j (b.2 c)) x y
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hw.trans_eq eq⟩,
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hz.trans_eq e₁⟩⟩,
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hz'.trans_eq e₂⟩⟩⟩

variable [Fintype X]

theorem average_eq (hn : 0 < D) (f : Short t D m X → ℝ) :
    avg (fun v i j => ∑ b, f (v,i,j,b)) =
      (∑ z, f z) / ((D:ℝ)^t * D * D) := by
  have hd : (0:ℝ) < D := by positivity
  simp only [avg,Fintype.sum_prod_type, ← mul_sum,inv_pow,Short]
  field_simp

include hσ hτ hN in
theorem block (peak : Peak u d) {Δ R K : ℝ}
    (hn : 0 < D) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D)
    (hΔ : 0 ≤ Δ) (hR : 0 < R) (hK : 0 < K) (ht : t=0 → K=1)
    (stable : ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x)) :
    (∑ z : Short t D m X, PromoBudget.pairs P (1/R) (1/K)
      (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2)) ≤
      bound u d t Δ R K * Fintype.card (Short t D m X) := by
  obtain ⟨L⟩ := ranks_exist P Z (fun v => stable (broad P Z v))
  let f := fun z : Short t D m X => PromoBudget.pairs P (1/R) (1/K)
    (draw (fixed P Z z.1 z.2.1 z.2.2.1) z.2.2.2)
  have he (v i j) : (∑ b, f (v,i,j,b)) =
      ∑ b, PromoBudget.pairs P (1/R) (1/K) (shiftedDraw P Z L v i j b) :=
    (Equiv.sum_comp (backLists P Z L v i j) (fun b => f (v,i,j,b))).symm
  have hb := sum_le_sum (s:=univ) fun b _ =>
    one_list P Z hσ hτ hN L peak hn hcut hΔ hR hK ht b
  rw [← avg_sum, sum_const,card_univ,nsmul_eq_mul] at hb
  simp only [← he] at hb
  rw [average_eq hn,div_le_iff₀ (by positivity)] at hb
  refine hb.trans_eq ?_
  simp only [Short,Shifts,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  ring

include hσ hτ hN in
theorem all_pairs (peak : Peak u d) {Δ R K : ℝ}
    (hn : 0 < D) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * D)
    (hΔ : 0 ≤ Δ) (hR : 0 < R) (hK : 0 < K) (ht : t=0 → K=1)
    (stable : ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x)) :
    (∑ z ∈ draws P, PromoBudget.pairs P (1/R) (1/K) z) ≤
      bound u d t Δ R K * (draws P).card := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const,draws,
    sum_image (PromoMass.injective P).injOn,sum_image (PromoMass.injective P).injOn,
    sum_product,sum_product]
  refine sum_le_sum fun g _ => ?_
  rw [Fintype.sum_prod_type (α₁:=PromoTrials.Lists u d t w) (α₂:=Short t D m X),
    Fintype.sum_prod_type (α₁:=PromoTrials.Lists u d t w) (α₂:=Short t D m X)]
  refine sum_le_sum fun x _ => ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  exact block P ⟨g.1,x,g.2.1,g.2.2⟩ hσ hτ hN peak hn hcut hΔ hR hK ht stable

#print axioms all_pairs

end Six.PromoPairs
