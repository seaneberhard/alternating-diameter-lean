import Six.CycleSignal

/-!
# Sampling the column belonging to a true row

Paper.tex, lines 132–136. The second mask is only queried at pairs and
triples. We count hits only on the event that the initial letter has a
suitable period, so that all the queried positions are distinct.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleSecond Six.CycleProof Six.CycleConcentration
namespace Six.CycleSample

variable {n m T N : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {u w : A n}
  {U : A n → A n} {D : Finset (Fin n)} {z : Fin n}

lemma right_mul (law : Opening μ) (c : A n) :
    Spread μ (fun V => V*c) (start n) (n:ℝ)⁻¹ := by
  intro j hj a b
  exact law j hj (c • a) b

def step (w : A n) (i : ℕ) (x : Fin n) := (w^(i+1)).val x

def point (w : A n) (z : Fin n) (i : ℕ) (V : A n) :=
  (V⁻¹).val (step w i (V.val z))

lemma step_ne {x : Fin n} (h : T < period w x) {i : ℕ} (hi : i < T) : x ≠ step w i x := by
  intro he
  have e : (w^0).val x = (w^(i+1)).val x := by rw [pow_zero]; exact he
  have := (period_inj (period_pos w x) (show i+1 < period w x by omega)).mp e
  omega

def Row (w : A n) (T N : ℕ) (D : Finset (Fin n)) (z : Fin n) (i : ℕ) (V : A n) :=
  V.val z ∈ eligible w T N ∧ point w z i V ∈ D

private lemma mem_prob {α : Type*} [DecidableEq α] (μ : Babai.Law B)
    (f : A n → α) (I : Finset α) :
    μ.prob (fun V => f V ∈ I) = ∑ y ∈ I, μ.prob (fun V => f V = y) := by
  rw [← μ.mean_count I (fun y V => f V = y)]
  apply μ.congr
  intro V _
  rw [Finset.filter_eq]
  by_cases e : f V ∈ I <;> simp [e]

lemma lower (hn : Room n) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (w : A n) (N : ℕ) (D : Finset (Fin n)) (z : Fin n) {i : ℕ} (hi : i < T) :
    (eligible w T N).card * ((D.erase z).card:ℝ) * ((1-(n:ℝ)⁻¹) * ((n:ℝ)^2)⁻¹) ≤
      μ.prob (fun V => Row w T N D z i (U V)) := by
  let I := eligible w T N ×ˢ D.erase z
  let f (V : A n) := ((U V).val z,point w z i (U V))
  have hk : 2 ≤ start n := by have := hn.start_low; omega
  have pos : 0 ≤ 1-(n:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn.one.le)
  have np : 0 < (n.descFactorial 2:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := hn.size; omega))
  have den : ((n:ℝ)^2)⁻¹ ≤ (n.descFactorial 2:ℝ)⁻¹ :=
    inv_anti₀ np (by exact_mod_cast Nat.descFactorial_le_pow n 2)
  have each (p : Fin n × Fin n) (hp : p ∈ I) :
      (1-(n:ℝ)⁻¹) * ((n:ℝ)^2)⁻¹ ≤ μ.prob (fun V => f V = p) := by
    obtain ⟨h,h'⟩ := mem_product.mp hp
    have a := step_ne (mem_filter.mp h).2.1 hi
    have b := (mem_erase.mp h').1.symm
    refine (mul_le_mul_of_nonneg_left den pos).trans ((Spread.lower law hk (pair z p.2 b)
      (pair p.1 (step w i p.1) a)).trans (μ.prob_mono ?_))
    intro V _ he
    obtain ⟨h₁,h₂⟩ := pair_eq.mp he
    refine Prod.ext h₁ ?_
    change (U V).val.symm (step w i ((U V).val z)) = p.2
    rw [h₁,Equiv.symm_apply_eq]
    exact h₂.symm
  refine le_trans ?_ (μ.prob_mono (P := fun V => f V ∈ I) (fun _ _ h =>
    ⟨(mem_product.mp h).1, (mem_erase.mp (mem_product.mp h).2).2⟩))
  rw [mem_prob μ f I]
  refine le_trans ?_ (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul,show I.card = _ from card_product _ _, Nat.cast_mul]

lemma upper (hn : Room n) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (w : A n) (N : ℕ) (D : Finset (Fin n)) (z : Fin n) {i j : ℕ}
    (hi : i < T) (hj : j < T) (ne : i ≠ j) :
    μ.prob (fun V => Row w T N D z i (U V) ∧ Row w T N D z j (U V)) ≤
      ((1+1/100000000000) * ((D.card:ℝ)/n)^2) := by
  let I := eligible w T N ×ˢ D ×ˢ D
  let f (V : A n) := ((U V).val z,point w z i (U V),point w z j (U V))
  have hk : 3 ≤ start n := by have := hn.start_low; omega
  have each (p : Fin n × Fin n × Fin n) (hp : p ∈ I) :
      μ.prob (fun V => f V = p) ≤ (1+1/100000000000)/(n:ℝ)^3 := by
    have h := (mem_filter.mp (mem_product.mp hp).1).2.1
    have a := step_ne h hi
    have b := step_ne h hj
    have d : step w i p.1 ≠ step w j p.1 := by
      intro he
      have := (period_inj (show i+1 < period w p.1 by omega)
        (show j+1 < period w p.1 by omega)).mp he
      omega
    have eq (V) (he : f V = p) : (U V).val z = p.1 ∧
        (U V).val p.2.1 = step w i p.1 ∧ (U V).val p.2.2 = step w j p.1 := by
      rw [←he]
      simp [f,point]
    by_cases e : ∃ V, f V = p
    · obtain ⟨V,hV⟩ := e
      obtain ⟨h₁,h₂,h₃⟩ := eq V hV
      have a' : z ≠ p.2.1 := by intro h'; rw [h',h₂] at h₁; exact a h₁.symm
      have b' : z ≠ p.2.2 := by intro h'; rw [h',h₃] at h₁; exact b h₁.symm
      have d' : p.2.1 ≠ p.2.2 := by intro h'; rw [h',h₃] at h₂; exact d h₂.symm
      exact (μ.prob_mono (fun V _ he => triple_eq.mpr (eq V he))).trans
        ((Spread.upper law hk (triple _ _ _ a' b' d') (triple _ _ _ a b d)).trans
          (falling hn (by decide)))
    apply μ.cap
    intro V _
    rw [bit_no (fun he => e ⟨V,he⟩)]
    positivity
  apply (μ.prob_mono (Q:=fun V => f V ∈ I)
    (fun V _ h => mem_product.mpr ⟨h.1.1,mem_product.mpr ⟨h.1.2,h.2.2⟩⟩)).trans
  rw [mem_prob μ f I]
  refine (sum_le_sum each).trans ?_
  simp only [sum_const,nsmul_eq_mul,I,card_product,Nat.cast_mul]
  have bound : ((eligible w T N).card:ℝ) ≤ n := by
    exact_mod_cast (show (eligible w T N).card ≤ n by simpa using card_le_univ (eligible w T N))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (by positivity))
    (by positivity)).trans_eq ?_
  have np := hn.pos
  field_simp

end Six.CycleSample
end
