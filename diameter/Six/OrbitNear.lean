import Six.OrbitOrdinary

/-! First and second moments of the fresh letters, paper.tex lines
949–966. At most two candidates can lie on the first path itself. -/
noncomputable section
open Real Finset Equiv Babai.Alt Diameter250 Classical
open Six.OrbitCount

namespace Six.OrbitNear

variable {n : ℕ} {I : Type*} [Fintype I] (p : I → ℝ)
    (Z : I → Finset (Fin n)) (P : I → Fin n → Finset (Fin n)) {M δ : ℝ}

def mean := ∑ i, p i * ((Z i).card:ℝ)

def second := ∑ i, p i * ((Z i).card:ℝ)^2

def root (x : Fin n) := event p (fun i => x ∈ Z i)

def outside (x y : Fin n) :=
  event p (fun i => x ∈ Z i ∧ y ∈ Z i ∧ y ∉ P i x)

lemma first_total : mean p Z = ∑ x, root p Z x := by
  unfold mean root event
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ x : Fin n, if x ∈ Z i then p i else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,mul_comm]
    _ = _ := sum_congr rfl fun x _ => by by_cases e : x ∈ Z i <;> simp [e]

lemma second_total (hp : ∀ i, 0 ≤ p i)
    (near : ∀ i x, x ∈ Z i → (Z i ∩ P i x).card ≤ 2) :
    second p Z ≤ 2 * mean p Z + ∑ x, ∑ y, outside p Z P x y := by
  have bound (i : I) (x : Fin n) (hx : x ∈ Z i) :
      p i * ((Z i).card:ℝ) ≤ 2*p i + ∑ y, if x ∈ Z i ∧ y ∈ Z i ∧ y ∉ P i x then p i else 0 := by
    have c := card_sdiff_add_card_inter (Z i) (P i x)
    have top : ((Z i).card:ℝ) ≤ 2 + ((Z i \ P i x).card:ℝ) := by
      exact_mod_cast (show (Z i).card ≤ 2 + (Z i \ P i x).card by have := near i x hx; omega)
    rw [← sum_filter,sum_const,nsmul_eq_mul,
      show (univ.filter fun y => x ∈ Z i ∧ y ∈ Z i ∧ y ∉ P i x) = Z i \ P i x by ext; simp [hx]]
    linarith only [mul_le_mul_of_nonneg_left top (hp i)]
  have card (i : I) :
      p i * ((Z i).card:ℝ)^2 ≤ 2*(p i*((Z i).card:ℝ)) +
        ∑ x, ∑ y, if x ∈ Z i ∧ y ∈ Z i ∧ y ∉ P i x then p i else 0 := by
    have a := sum_le_sum (s:=Z i) (fun x hx => bound i x hx)
    have extra := sum_le_sum_of_subset_of_nonneg (f:=fun x => ∑ y,
      if x ∈ Z i ∧ y ∈ Z i ∧ y ∉ P i x then p i else 0)
      (subset_univ (Z i)) (fun _ _ _ => sum_nonneg fun _ _ => by split <;> simp [hp i])
    rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at a
    linarith only [a,extra]
  unfold second mean outside event
  refine (sum_le_sum (s:=univ) fun i _ => card i).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_comm (s:=(univ : Finset I)) (t:=univ)]
  refine congrArg (2 * mean p Z + ·) ?_
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by
    by_cases e : x ∈ Z i ∧ y ∈ Z i ∧ y ∉ P i x <;> simp [e]

theorem concentration (hn : 0 < (n:ℝ)) (hp : ∀ i, 0 ≤ p i)
    (near : ∀ i x, x ∈ Z i → (Z i ∩ P i x).card ≤ 2)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (small : δ ≤ 1) (room : 100 ≤ δ*M)
    (first : ∀ x, (1-δ/100)*(M/n) ≤ root p Z x ∧ root p Z x ≤ (1+δ/100)*(M/n))
    (next : ∀ x y, outside p Z P x y ≤ (1+δ/100)*(M/n)*root p Z x) :
    (M - M*δ/4 ≤ mean p Z ∧ mean p Z ≤ 2*M) ∧
      second p Z ≤ M^2 + M^2*δ/2 := by
  have e (a : ℝ) : (∑ _x : Fin n, a*(M/n)) = a*M := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have lo : (1-δ/100)*M ≤ mean p Z := by
    rw [first_total,← e]
    exact sum_le_sum fun x _ => (first x).1
  have hi : mean p Z ≤ (1+δ/100)*M := by
    rw [first_total,← e]
    exact sum_le_sum fun x _ => (first x).2
  have alt : ∑ x, ∑ y, outside p Z P x y ≤ (1+δ/100)*M*mean p Z := by
    rw [first_total, mul_sum]
    refine sum_le_sum fun x _ => (sum_le_sum fun y _ => next x y).trans_eq ?_
    rw [← sum_mul,e]
  refine ⟨⟨by linarith only [lo,mul_nonneg hδ hM],by linarith only [hi,hM,mul_le_mul_of_nonneg_right small hM]⟩,?_⟩
  refine (second_total p Z P hp near).trans ?_
  linarith only [alt,hi,mul_le_mul_of_nonneg_left hi hM,
    mul_le_mul_of_nonneg_left hi (mul_nonneg hδ hM),
    mul_le_mul_of_nonneg_right room hM, mul_le_mul_of_nonneg_right small hM,
    mul_le_mul_of_nonneg_right small (mul_nonneg hδ (sq_nonneg M)),
    mul_nonneg hδ (sq_nonneg M),hM]

end Six.OrbitNear
