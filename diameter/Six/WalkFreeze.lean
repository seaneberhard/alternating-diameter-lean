import Six.WalkDecode

/-! From pointwise decoding and mean displacement to successful triples.
Paper.tex lines 2199–2231. The distribution of masks below is conditional
on a nonzero difference of exponents. The factor 10001/10000 pays for
discarding the zero difference in the displacement estimate. -/
noncomputable section
namespace Six.WalkFreeze

open Real Finset Babai.Alt Diameter250 RouteCoset WalkLift WalkDecode WalkState

variable {n k : ℕ} {z : OnAlt.Vector n k} {ord : Ordinary (A n)}
  {s t r ρ : ℝ} {w a P Q U : A n} {S T : Finset (A n)}

private theorem good_mass {ι : Type*} (I : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (h1 : ∑ i ∈ I, μ i = 1) (hn : 0 < (n:ℝ))
    (E : Finset (Fin n)) (he : 9*n ≤ 10*E.card) (Y : ι → Finset (Fin n))
    (hmiss : ∀ x ∈ E, ∑ i ∈ I, μ i * (if x ∈ Y i then 0 else 1) ≤ 2/1000000) :
    1 - 1/100000 ≤ ∑ i ∈ I, μ i * (if 3*n < 5*(Y i).card then 1 else 0) := by
  have expected : (∑ i ∈ I, μ i * ((E \ Y i).card : ℝ)) ≤ (n:ℝ) * (2/1000000) := by
    have h := sum_le_sum (s := E) hmiss
    rw [sum_comm] at h
    have he' : (E.card : ℝ) ≤ n := by exact_mod_cast card_le_univ E |>.trans_eq (Fintype.card_fin n)
    calc
      _ = ∑ i ∈ I, ∑ x ∈ E, μ i * (if x ∈ Y i then 0 else 1) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hs (x : Fin n) : (if x ∈ Y i then (0:ℝ) else 1) =
            (if x ∉ Y i then 1 else 0) := by by_cases h : x ∈ Y i <;> simp [h]
        have hf : E.filter (fun x => x ∉ Y i) = E \ Y i := by ext; simp
        simp_rw [hs]
        rw [← Finset.sum_filter,hf]
        simp
      _ ≤ ∑ _ ∈ E, (2:ℝ)/1000000 := h
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr


  have hpoint (i : ι) : (n:ℝ) / 4 - (n:ℝ) / 4 * (if 3*n < 5*(Y i).card then 1 else 0) ≤
      ((E \ Y i).card : ℝ) := by
    split
    · simp
    · rename_i hi
      rw [mul_zero,sub_zero,div_le_iff₀ (by norm_num)]
      have h : E.card ≤ (E \ Y i).card + (Y i).card := Finset.card_le_card_sdiff_add_card
      exact_mod_cast (show n ≤ (E \ Y i).card * 4 by omega)
  have h := (sum_le_sum (s := I) fun i hi => mul_le_mul_of_nonneg_left (hpoint i) (hμ i hi)).trans expected
  simp only [mul_sub, sum_sub_distrib] at h
  rw [← sum_mul, h1, one_mul] at h
  simp_rw [mul_left_comm (μ _) ((n:ℝ)/4)] at h
  rw [← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,hn]

/-- A finite distribution of the two opening masks and the nonzero power.
The only probabilistic assumptions are individual reading error, the
ordinary length budget and the second moment of the recorded product. -/
structure Experiment (z : OnAlt.Vector n k) (ord : Ordinary (A n))
    (w a u : A n) (S T : Finset (A n)) (s t : ℝ) where
  ι : Type
  I : Finset ι
  μ : ι → ℝ
  nn : ∀ i ∈ I, 0 ≤ μ i
  mass : ∑ i ∈ I, μ i = 1
  P : ι → A n
  Q : ι → A n
  U : ι → A n
  nonzero : ∀ i ∈ I, ∃ l : ℕ, 1 ≤ l ∧ l ≤ 10000*n ∧ (U i = u^l ∨ U i = (u^l)⁻¹)
  tests : ι → Tests n
  E : Finset (Fin n)
  many : 9*n ≤ 10*E.card
  error : ∀ p ∈ triples w a S T, ∀ x ∈ E,
    ∑ i ∈ I, μ i * (if x ∈ CycleRead.letters (tests i).first (tests i).second
      (masks a (P i) (Q i)) (convert a (U i) p) then 0 else 1) ≤ 2/1000000
  length : ∀ i ∈ I, ∀ p ∈ triples w a S T,
    ord.L (record (P i) (Q i) (U i) p) ≤ ord.R * radiusSq s t 0.01
  energy : (∑ i ∈ I, μ i * ∑ p ∈ triples w a S T,
    TraceFinal.D z (record (P i) (Q i) (U i) p)^2) ≤
    (radiusSq s t (1/20000) * (10001/10000)) * ((triples w a S T).card : ℝ)

variable {u : A n} {v : ℝ}

def good (e : Experiment z ord w a u S T s t) (i : e.ι) :=
  (triples w a S T).filter fun p => 3*n < 5 * hits (e.tests i) a (e.P i) (e.Q i) (e.U i) p


theorem good_total (e : Experiment z ord w a u S T s t) (hn : Room n) :
    (1 - 1/100000) * ((triples w a S T).card : ℝ) ≤
      ∑ i ∈ e.I, e.μ i * ((good e i).card : ℝ) := by
  have h := sum_le_sum (s := triples w a S T) fun p hp =>
    good_mass e.I e.μ e.nn e.mass hn.pos e.E e.many
      (fun i => CycleRead.letters (e.tests i).first (e.tests i).second
        (masks a (e.P i) (e.Q i)) (convert a (e.U i) p)) (e.error p hp)
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_comm] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem retained (e : Experiment z ord w a u S T s t) (hn : Room n)
    (test : Test z v ρ) (hv : 0 < v) (hr : ρ ≤ 0.808)
    (ha : a ∈ S) (hmax : maxSlice w S = (slice w S a).card)
    (hS : ∀ g ∈ S, TraceFinal.D z g ≤ 100*v) (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t)
    {M : ℕ} (hM : 0 < M) (hlift : ∀ l : ℕ, 1 ≤ l → l ≤ 10000*n → Lifts w (u^l) T M)
    {R : Finset (A n)} (hR : ∀ g, WalkStabiliser.len (metric z ord) g ≤
      √(radiusSq s t 0.01) → g ∈ R) :
    WalkReading.Retained w S T R (log M - log (1/20000)) := by
  obtain ⟨hpos,hgap⟩ := radius_slack hs ht (τ := 0.01) (.inl ⟨hst,rfl⟩)
  have hg : radiusSq s t (1/20000) * (10001/10000) +
      radiusSq s t 0.01 * (1/100000 + 1/20000) ≤ radiusSq s t 0.01 := by
    linarith only [hgap,hpos]

  obtain ⟨i,hi,hgood⟩ := freeze e.I e.μ (triples w a S T) (good e)
    (fun i p => TraceFinal.D z (record (e.P i) (e.Q i) (e.U i) p)^2)
    e.nn e.mass (fun _ _ => filter_subset _ _) (fun _ _ _ _ => sq_nonneg _)
    (good_total e hn) e.energy hpos hg
  have hu : Lifts w (e.U i) T M := by
    obtain ⟨l,h1,h2,hl|hl⟩ := e.nonzero i hi
    · rw [hl]; exact hlift l h1 h2
    · rw [hl]; exact (hlift l h1 h2).invert
  refine ⟨a,e.P i,e.Q i,e.U i,M,1/20000,_,ha,hmax,hM,by norm_num,le_rfl,hu,?_,?_,hgood,?_⟩
  · exact reads test hn hv hr ha hS
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) (e.tests i)
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
  · exact fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  · intro p hp
    obtain ⟨hp,hD⟩ := mem_filter.mp hp
    have hL := e.length i hi p (mem_filter.mp hp).1
    apply hR
    apply max_le
    · exact Real.le_sqrt_of_sq_le hD
    · apply Real.sqrt_le_sqrt
      change ord.L _ / ord.R ≤ _
      rw [div_le_iff₀ ord.pos,mul_comm]
      exact hL

end Six.WalkFreeze
