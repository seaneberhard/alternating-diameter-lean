import Reduction.OverlapBase

/-!
Bound the weighted collision with an arbitrary fixed inverse prefix.
Each realised overlap is covered by a set of at most k-h positions.
A sum over all subsets costs 2^p and needs just the ordinary pin estimate.
-/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p h q k : ℕ} {B : Finset (A n)} {μ : Law B}

private def windowIndex (I : Finset (Fin p)) : Fin I.card ↪ Fin p :=
  I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private lemma windowIndex_mem (I : Finset (Fin p)) (i : Fin I.card) :
    windowIndex I i ∈ I := (I.equivFin.symm i).property

private def test (P : Tuples n p) (x : Tuples n h) (w : A n)
    (I : Finset (Fin p)) (v : A n) : ℝ :=
  ((n:ℝ)^(96/100:ℝ))^I.card *
    bit (pin ((windowIndex I).trans P) (labels (w⁻¹ • P)) v ∧ v⁻¹ • x = w⁻¹ • x)

private lemma test_nn (P : Tuples n p) (x : Tuples n h) (w : A n)
    (I : Finset (Fin p)) (v : A n) : 0 ≤ test P x w I v :=
  mul_nonneg (by positivity) (bit_pos _)

private lemma test_bound (hk : k+2 ≤ n) (hn : 2*k ≤ n)
    (small : 2*(p:ℝ) ≤ (n:ℝ)^(4/100:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k)) (P : Tuples n p)
    (x : Tuples n h) (hx : Apart P x) (w : A n)
    (I : Finset (Fin p)) (hi : I.card + h ≤ k) :
    μ.mean (test P x w I) ≤ 2 * (slots n h)⁻¹ := by
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have pos := zero_lt_one.trans_le one
  have eps : 0 ≤ precision n k := by unfold precision; positivity
  have e : precision n k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
  have cardF : (labels (w⁻¹ • P)).card = p := by simp [labels]
  have pin' := pin_inversepoint (marginal hm hk hi) eps
    (labels (w⁻¹ • P)) (w⁻¹ • x)
    (show Apart ((windowIndex I).trans P) x from fun i => hx (windowIndex I i))
  rw [cardF] at pin'
  have g := pin'.trans (pay_slots (by omega) (by omega) p
    (by linarith only [eps]) (by linarith only [e] : 1 + precision n k ≤ (2:ℝ)))
  have top : (n:ℝ)^(96/100:ℝ) * (2*p/n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ pos,one_mul]
    refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (n:ℝ)^(96/100:ℝ))).trans_eq ?_
    rw [← Real.rpow_add pos,show (96/100:ℝ)+4/100 = 1 by norm_num,Real.rpow_one]
  have save : ((n:ℝ)^(96/100:ℝ))^I.card * chargePins n p I.card ≤ 1 := by
    rw [chargePins,← mul_pow]
    exact pow_le_one₀ (by positivity) top
  unfold test
  rw [μ.scale]
  refine (mul_le_mul_of_nonneg_left g (by positivity :
     0 ≤ ((n:ℝ)^(96/100:ℝ))^I.card)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right save (by norm_num : (0:ℝ) ≤ 2)).trans_eq (one_mul _))
    (by unfold slots; positivity)

private lemma cover (h1 : 1 ≤ n) (hh : h ≤ 2*q) (hp : 2*p+6*q ≤ 3*k)
    (P : Tuples n p) (x : Tuples n h) (w v : A n) :
    wt P (64/100) v w * bit (v⁻¹ • x = w⁻¹ • x) ≤
      ∑ I ∈ (univ : Finset (Finset (Fin p))).filter (fun I => I.card + h ≤ k),
        test P x w I v := by
  let U := (univ : Finset (Fin p)).filter (fun i => (v⁻¹ • P) i ∈ labels (w⁻¹ • P))
  have eq : U.map (v⁻¹ • P) = labels (v⁻¹ • P) ∩ labels (w⁻¹ • P) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,(mem_filter.mp hi).2⟩
    intro hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp a
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,b⟩,rfl⟩
  have size : hits P v w = U.card := by rw [hits,← eq,card_map]
  obtain ⟨I,sub,sz⟩ := exists_subset_card_eq (min_le_left U.card (k-h))
  have mem : I ∈ (univ : Finset (Finset (Fin p))).filter (fun I => I.card + h ≤ k) :=
    mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine le_trans ?_ (single_le_sum (f:=fun J => test P x w J v)
    (fun J _ => test_nn P x w J v) mem)
  have hpin : pin ((windowIndex I).trans P) (labels (w⁻¹ • P)) v := by
    intro i
    exact (mem_filter.mp (sub (windowIndex_mem I i))).2
  rw [test,bit_and,bit_yes hpin,one_mul]
  apply mul_le_mul_of_nonneg_right _ (bit_pos _)
  have up : U.card ≤ p := by simpa using card_le_univ U
  have keep : (2:ℝ) * hits P v w ≤ 3 * (I.card:ℝ) := by
    exact_mod_cast (by omega : 2 * hits P v w ≤ 3 * I.card)
  rw [wt,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h1) (by linarith only [keep])

theorem window_bound (hk : k+2 ≤ n) (hn : 2*k ≤ n) (hp : 2*p+6*q ≤ 3*k)
    (small : 2*(p:ℝ) ≤ (n:ℝ)^(4/100:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k)) (P : Tuples n p) :
    Window μ P q (2*(2:ℝ)^p) := by
  intro h hh x hx w
  let S := (univ : Finset (Finset (Fin p))).filter (fun I => I.card + h ≤ k)
  have cards : (S.card : ℝ) ≤ (2:ℝ)^p := by
    exact_mod_cast (by simpa using card_le_univ S : S.card ≤ 2^p)
  have avg := μ.mono (fun v _ => cover (by omega) hh hp P x w v)
  rw [μ.linear_sum S (fun I v => test P x w I v)] at avg
  refine avg.trans ((sum_le_sum (s:=S) (fun I hI =>
    test_bound hk hn small hm P x hx w I (mem_filter.mp hI).2)).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (S.card:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cards (by norm_num)) (by unfold slots; positivity)

end Babai.Alt.Overlap
end

