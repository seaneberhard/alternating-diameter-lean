import Improved.Overlap

/-!
# A truncated exponential moment for disjoint endpoints

Given the first permutation, all the matches whose second endpoints
fall outside the candidate segment already have disjoint endpoints.
Only subsets up to the target number of matches need to be sampled.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
open Classical
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}
variable {G : Type*} {B : Finset G} {μ : Babai.Law B} {σ : G → A n}
  {ε a : ℝ} {T : Finset (Fin n)}

def outside (T : Finset (Fin n)) (R : Finset (Fin n × Fin n))
    (f g : Perm (Fin n)) (V : A n) :=
  (matchesOn T R f g V).filter fun z => g z ∉ T.map f.toEmbedding

lemma power_sum (T : Finset (Fin n)) (a : ℝ) :
    ∑ U ∈ T.powerset, a^U.card = (1+a)^T.card := by
  simpa only [prod_const] using (Finset.prod_one_add (f:=fun _ => a) T).symm

lemma score_mean (h : Spread μ σ k ε) (he : 0 ≤ ε) (hk : 2*q ≤ k)
    (hp : 0 < (n:ℝ)) (f g : Perm (Fin n)) (R : Finset (Fin n × Fin n))
    (hgap : 200*q ≤ n) :
    (5:ℝ)^q * μ.prob (fun b => q ≤ (outside T R f g (σ b)).card) ≤
      (1+ε)*(1+4*R.card/(99/100*(n:ℝ))^2)^T.card := by
  let D := T.powerset.filter (fun U => Uncrossed f g U ∧ U.card ≤ q)
  let F (U : Finset (Fin n)) (b : G) := (4:ℝ)^U.card * bit (matched σ f g R U b)
  have pp (U : Finset (Fin n)) (b : G) : 0 ≤ F U b :=
    mul_nonneg (by positivity) (bit_pos _)
  refine le_trans (μ.markov (f:=fun b => ∑ U ∈ D, F U b)
    (fun b _ => sum_nonneg (fun U _ => pp U b)) ?_) ?_
  · intro b _ hb
    obtain ⟨X,hX,hc⟩ := exists_subset_card_eq hb
    have hM : X ⊆ matchesOn T R f g (σ b) := hX.trans (filter_subset _ _)
    have sub : X ⊆ T := hM.trans (filter_subset _ _)
    have hD : X.powerset ⊆ D := by
      intro U hu
      have u := mem_powerset.mp hu
      refine mem_filter.mpr ⟨mem_powerset.mpr (u.trans sub),?_,(card_le_card u).trans hc.le⟩
      intro x hx y hy eq
      exact (mem_filter.mp (hX (u hy))).2 (mem_map.mpr ⟨x,sub (u hx),eq⟩)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hD (fun U _ _ => pp U b))
    rw [show (5:ℝ) = 1+4 by norm_num,←hc,←power_sum]
    refine sum_le_sum fun U hu => ?_
    have yes : matched σ f g R U b := fun z hz =>
      (mem_filter.mp (hM (mem_powerset.mp hu hz))).2.2
    exact (show (4:ℝ)^U.card = F U b by unfold F;rw [bit_yes yes,mul_one]).le
  rw [μ.linear_sum D F,←power_sum,Finset.mul_sum]
  refine le_trans (b:=∑ U ∈ D, (1+ε)*(4*R.card/(99/100*(n:ℝ))^2)^U.card) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  refine sum_le_sum fun U hu => ?_
  obtain ⟨unc,le⟩ := (mem_filter.mp hu).2
  have z := h.matches he (by omega : 2*U.card ≤ k) rfl unc R
  have fall := falling (by omega : 200*U.card ≤ n)
  have dp : 0 < (n.descFactorial (2*U.card):ℝ) := lt_of_lt_of_le (by positivity) fall
  unfold F
  rw [μ.scale]
  apply le_trans (mul_le_mul_of_nonneg_left z (by positivity))
  rw [div_pow,mul_pow,div_eq_mul_inv]
  have iv := one_div_le_one_div_of_le (by positivity) fall
  rw [one_div,one_div] at iv
  calc
    _ ≤ (4:ℝ)^U.card * ((R.card:ℝ)^U.card * ((1+ε)*(((99/100*(n:ℝ))^2)^U.card)⁻¹)) := by
      gcongr
    _ = _ := by ring

lemma log_five : (16:ℝ)/10 ≤ log 5 := by
  have b : exp 1 ≤ 2719/1000 := by linarith only [exp_one_lt_d9]
  have p : (exp 1)^8 ≤ (5:ℝ)^5 :=
    (pow_le_pow_left₀ (exp_pos _).le b 8).trans (by norm_num)
  have z := log_le_log (by positivity) p
  rw [log_pow,log_pow,log_exp] at z
  push_cast at z
  linarith only [z]

end Diameter250.Code
