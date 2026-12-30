import Ten.IntervalExits

/-!
# Three steps of a symmetric walk

The estimate works even if the average has negative eigenvalues.
The exact remainder is the quadratic form of 2+P at x-Px.
-/

open Real Filter Equiv Finset
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Three
open Ten.Charge

variable {G E : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem threeEnergy {P : E →ₗ[ℝ] E} (sym : Sym P) (x : E) :
    D (P^3) x ≤ 3*D P x := by
  have r (v : E) : 0 ≤ 2*‖v‖^2+⟪P v,v⟫ := by
    have m := (abs_real_inner_le_norm (P v) v).trans
      (mul_le_mul_of_nonneg_right (sym.short v) (norm_nonneg _))
    linarith only [neg_le_abs ⟪P v,v⟫,m,sq_nonneg ‖v‖]
  have e := r (x-P x)
  simp only [map_sub,norm_sub_sq_real,inner_sub_right,inner_sub_left,
    real_inner_self_eq_norm_sq] at e
  rw [sym.adj (P x) x,real_inner_self_eq_norm_sq,real_inner_comm x (P x)] at e
  have p : (P^3) x = P (P (P x)) := by
    rw [show 3=2+1 from rfl,pow_succ,pow_two,mul_apply_eq_comp,mul_apply_eq_comp]
  simp only [D,inner_sub_left,real_inner_self_eq_norm_sq,p]
  rw [sym.adj (P (P x)) x,real_inner_comm (P (P x)) (P x),real_inner_comm x (P x)]
  linarith only [e]

theorem energyCube (a : Acting G E) (ξ : E) (p : Law G) (sym : p.rev = p) :
    a.rmsSq ξ (p.power 3) ≤ 3*a.rmsSq ξ p := by
  rw [a.rmsIdentity,a.rmsIdentity,a.walkPow]
  linarith only [threeEnergy (a.sym p sym) ξ]

end Ten.Three
end

/-!
## Selecting the masks and signs

Put a penalty of four times the squared radius on a rejected middle
choice. One deterministic choice of the masks and signs then retains
at least half of the triples and also meets the required energy bound
after restriction.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three

variable {I : Type*} [Fintype I]

theorem strictChoice (p : Law I) (f : I → ℝ) {a : ℝ}
    (small : ∑ i, p.w i * f i < a) :
    ∃ i : I, 0 < p.w i ∧ f i < a := by
  by_contra! fail
  have e (i : I) : p.w i * a ≤ p.w i * f i := by
    rcases (p.nn i).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (fail i h) h.le
  have b := sum_le_sum (s:=univ) fun i _ => e i
  rw [← sum_mul,p.total,one_mul] at b
  exact small.not_ge b

theorem chooseSample (p : Law I) {H M : ℝ} (hp : 0 < H) (hm : 0 < M)
    (A B : I → ℝ) (nn : ∀ i, 0 ≤ A i) (bound : ∀ i, B i ≤ M)
    (cost : ∑ i, p.w i * A i ≤ M * (3*(1.0001*H)^2))
    (size : 0.9999*M ≤ ∑ i, p.w i * B i) :
    ∃ i, 0 < p.w i ∧ M/2 ≤ B i ∧ A i ≤ B i*(1.733*H)^2 := by
  let f := fun i => A i+4*H^2*(M-B i)-B i*(1.733*H)^2
  have mean : (∑ i, p.w i*f i) =
      (∑ i, p.w i*A i)+4*H^2*M-(∑ i, p.w i*B i)*(4*H^2+(1.733*H)^2) := by
    have e (i : I) : p.w i*f i = p.w i*A i+p.w i*(4*H^2*M)-
        p.w i*B i*(4*H^2+(1.733*H)^2) := by unfold f; ring
    simp only [e,sum_sub_distrib,sum_add_distrib,← sum_mul,p.total,one_mul]
  have s : ∑ i, p.w i*f i < 0 := by
    rw [mean]
    linarith only [cost,mul_le_mul_of_nonneg_right size
      (by positivity : 0 ≤ 4*H^2+(1.733*H)^2),show 0 < M*H^2 by positivity]
  obtain ⟨i,w,e⟩ := strictChoice p f s
  unfold f at e
  have half : M/2 ≤ B i := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < H^2)
    linarith only [nn i,e,show 0 < M*H^2 by positivity]
  refine ⟨i,w,half,?_⟩
  linarith only [e,mul_le_mul_of_nonneg_right (bound i) (sq_nonneg H)]

end Ten.Three
end

/-!
## Uniform sampling on retained triples

We count triples with multiplicity. Their products need not be
distinct. Both the energy and coset tests use the same law.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three
open Ten.Involution

variable {G X : Type*} [Fintype G] {S : Finset X} (F : X → G)

def empirical (F : X → G) (S : Finset X) (hs : S.Nonempty) : Law G where
  w g := (∑ x ∈ S, if F x = g then (1:ℝ) else 0)/S.card
  nn _ := by
    apply div_nonneg _ (by positivity)
    exact sum_nonneg fun _ _ => by split <;> norm_num
  total := by
    have h : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
    rw [← sum_div,sum_comm]
    simp [h.ne']

theorem observed (hs : S.Nonempty) (f : G → ℝ) :
    (∑ g, (empirical F S hs).w g*f g) = (∑ x ∈ S, f (F x))/S.card := by
  simp only [empirical,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp

theorem observedSet (hs : S.Nonempty) (P : G → Prop) [DecidablePred P] :
    (∑ g : G with P g, (empirical F S hs).w g) =
      ((S.filter fun x => P (F x)).card:ℝ)/S.card := by
  simp only [empirical,← sum_div]
  rw [sum_comm]
  simp

variable [Group G] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting G E) (ξ : E)

theorem observedRadius (hs : S.Nonempty) {R : ℝ}
    (h : ∀ x ∈ S, (a.gauge ξ).dist (F x) ≤ R) :
    (empirical F S hs).inside (a.gauge ξ) R := by
  intro g hg
  by_contra! bad
  apply hg
  change (∑ x ∈ S, if F x = g then (1:ℝ) else 0)/(S.card:ℝ) = 0
  rw [sum_eq_zero,zero_div]
  intro x hx
  split
  · rename_i e
    exact (bad.not_ge (e ▸ h x hx)).elim
  · rfl

theorem observedCost [Fintype X] (hs : S.Nonempty) {R : ℝ}
    (cost : (∑ x, (a.gauge ξ).dist (F x)^2) ≤ (S.card:ℝ)*R) :
    a.rmsSq ξ (empirical F S hs) ≤ R := by
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  unfold Acting.rmsSq
  rw [observed F hs (fun g => (a.gauge ξ).dist g^2),div_le_iff₀ hp,mul_comm R]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => sq_nonneg _)) cost

end Ten.Three
end

#print axioms Ten.Three.energyCube
#print axioms Ten.Three.chooseSample
#print axioms Ten.Three.observedSet
#print axioms Ten.Three.observedCost
