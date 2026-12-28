import Six.NestCatalogue

/-!
# Catalogue cost for the longer routing walks

Paper.tex lines 1879–1891 and 2380–2391. We retain the alternating group
code and the cycle estimate of NestCatalogue. The new excess bound here
is a hypothesis on unlabelled realised patterns only.
-/
noncomputable section
open Equiv Finset Classical Babai.Alt
namespace Six.CycleCatalogue
open NestPattern NestGraph NestCodes NestKernel NestPass NestCatalogue

variable {n q r t : ℕ} [NeZero q] {ε : ℝ} {X : Type}

private lemma geometric {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) (m : ℕ) :
    ∑ j ∈ range m, x^(j+1) ≤ 2*x := by
  have nn : 0 ≤ ∑ j ∈ range m, x^j := sum_nonneg fun j _ => pow_nonneg hx j
  have cap : ∑ j ∈ range m, x^j ≤ 2 := by
    linarith only [geom_sum_mul x m, pow_nonneg hx m, mul_le_mul_of_nonneg_right h nn]
  simp only [pow_succ, ← sum_mul]
  exact mul_le_mul_of_nonneg_right cap hx

private lemma cycles (s : Script q) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (T : Finset (Pattern r q)) (hc : ∀ P ∈ T, Cycle s P) :
    (T.card : ℝ) ≤ 1 + (if s.Bad then 2*(q:ℝ)^2 else 0) := by
  let f : ↥T → {P : Pattern r q // Cycle s P} := fun x => ⟨x.val,hc _ x.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun y : {P : Pattern r q // Cycle s P} => y.val) h)
  have e := (Nat.card_le_card_of_injective f inj).trans (NestCycles.card s hr hr')
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at e
  by_cases bad : s.Bad
  · rw [ite_eq_left bad, add_comm]
    rw [ite_eq_left bad] at e
    exact_mod_cast e
  · rw [ite_eq_right bad, add_zero]
    rw [ite_eq_right bad] at e
    exact_mod_cast e

private theorem pay (s : Script q) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (T : Finset (Pattern r q))
    (branch : ∀ b : ℕ, 0 < b → ∀ T : Finset (Pattern r q),
      (∀ D ∈ T, Realised s D ∧ excess s D = b) → T.card ≤ (8*q)^(12*b))
    (hv : ∀ P ∈ T, Realised s P)
    (hc : ∀ P ∈ T, excess s P = 0 → Cycle s P)
    (n : ℕ) (hn : 1 ≤ n) (h : (8*(q:ℝ))^12 / n ≤ 1/2) :
    (∑ P ∈ T, 1/(n:ℝ)^(excess s P)) ≤
      1 + 2*((8*(q:ℝ))^12 / n) + (if s.Bad then 2*(q:ℝ)^2 else 0) := by
  let x := (8*(q:ℝ))^12 / n
  let b : Pattern r q → ℕ := excess s
  let m := T.sup b
  have hmap : ∀ P ∈ T, b P ∈ range (m+1) :=
    fun _ hP => mem_range.mpr (Nat.lt_succ_of_le (le_sup hP))
  have zero := cycles s hr hr' (T.filter fun P => b P = 0)
    (fun P hP => hc P (mem_filter.mp hP).1 (mem_filter.mp hP).2)
  have piece (j : ℕ) :
      ((T.filter fun P => b P = j+1).card : ℝ) * (1/(n:ℝ)^(j+1)) ≤ x^(j+1) := by
    have bound := branch (j+1) (show 0 < j+1 by omega) (T.filter fun P => b P = j+1)
      (fun P hP => ⟨hv P (mem_filter.mp hP).1,(mem_filter.mp hP).2⟩)
    have real : ((T.filter fun P => b P = j+1).card : ℝ) ≤
        (8*(q:ℝ))^(12*(j+1)) := by exact_mod_cast bound
    refine (mul_le_mul_of_nonneg_right real (by positivity)).trans_eq ?_
    unfold x
    rw [div_pow, pow_mul, mul_one_div]
  rw [← sum_fiberwise_of_maps_to' hmap (fun j => 1/(n:ℝ)^j),sum_range_succ']
  simp only [sum_const, nsmul_eq_mul, pow_zero, div_one, mul_one]
  have total := (sum_le_sum (s := range m) fun j _ => piece j).trans
    (geometric (div_nonneg (by positivity) (Nat.cast_pos.mpr (show 0 < n from hn)).le) h m)
  linarith only [total,zero]



variable (s : Script q) (h : Perm (Fin n))

theorem catalogue (hr : 1 ≤ r) (hr' : r ≤ 2) (hn : 1 ≤ n)
    (len : r*q ≤ t) (dist : ((r*q:ℕ):ℝ)^2 ≤ ε * n)
    (cap : (8*(q:ℝ))^12 / n ≤ 1/2)
    (branch : ∀ b : ℕ, 0 < b → ∀ T : Finset (Pattern r q),
      (∀ D ∈ T, Realised s D ∧ excess s D = b) → T.card ≤ (8*q)^(12*b))
    (Z : A n × A n → Finset X) (hz : Tours s h r Z) :
    ∃ c : Code h t ε Z, cost c ≤
      1 + 2*((8*(q:ℝ))^12 / n) + (if s.Bad then 2*(q:ℝ)^2 else 0) := by
  let := Fintype.ofFinite (Pattern r q)
  let T := univ.filter (fun P : Pattern r q => Realised s P)
  let N := Fintype.card ↥T
  let e : ↥T ≃ Fin N := Fintype.equivFin _
  have rt (P : ↥T) : Realised s P.val := (mem_filter.mp P.property).2

  let shape : Fin N → Shape n t ε := fun i =>
    let P := e.symm i
    ⟨E P.val, rules s P.val false, rules s P.val true, excess s P.val,
      volume s P.val (rt P), (edges P.val).trans len,
      le_trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (edges P.val)) 2) dist⟩
  have enc (g : A n × A n) : Nonempty (↥(Z g) ↪ Σ i, ↥((shape i).valid h g)) := by
    obtain ⟨f,walk⟩ := hz g
    let readStart : (Σ i, ↥((shape i).valid h g)) → Fin r → Fin n :=
      fun y a => y.2.val (index (e.symm y.1).val (a,0))
    have total (z : ↥(Z g)) : ∃ y, readStart y = f z := by
      obtain ⟨w,start,eq,hw⟩ := walk z
      let P : ↥T := ⟨Setoid.ker w, mem_filter.mpr ⟨mem_univ _,
        n,conj h left g,conj h right g,w,(fun _ _ => Iff.rfl),start,hw⟩⟩
      obtain ⟨i,hi⟩ := e.symm.surjective P
      have hw' : ∀ x y, (e.symm i).val.r x y ↔ w x = w y := by
        rw [hi]
        exact fun _ _ => Iff.rfl
      obtain ⟨y,hy,fit⟩ := recover s (e.symm i).val hw' hw
      have mem : y ∈ (shape i).valid h g := by
        change y ∈ NestDiagram.labels (rules s (e.symm i).val false)
          (rules s (e.symm i).val true) h g
        simp only [NestDiagram.labels,mem_filter]
        exact ⟨mem_univ _,fit false,fit true⟩
      exact ⟨⟨i,y,mem⟩,funext fun a => (hy (a,0)).trans (eq a)⟩
    choose a ha using total
    exact ⟨⟨a,fun x y hxy => f.injective (by rw [← ha,← ha,hxy])⟩⟩

  refine ⟨⟨N,shape,fun g => Classical.choice (enc g)⟩,?_⟩
  let fee (P : Pattern r q) : ℝ := 1/(n:ℝ)^excess s P
  change ∑ i, fee (e.symm i).val ≤ _
  rw [Equiv.sum_comp e.symm (fun P => fee P.val), sum_coe_sort T fee]
  exact pay s hr hr' T branch (fun P hP => rt ⟨P,hP⟩)
    (fun P hP => cycle s P (rt ⟨P,hP⟩)) n hn cap


end Six.CycleCatalogue
end
