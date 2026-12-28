import Six.TrainingList
import Six.PromoInsert

/-! Pay for the tested tuple length from the list size, using the
ball mass of the current law. See short-conjugates.tex, line 1500. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving RouteExitKernel
variable {n t : ℕ} {μ : Law (A n)} {B : Finset (A n)} {F : Finset (Fin n)} {L : ℝ}

def peak (F : Finset (Fin n)) (B : Finset (A n)) (x : Fin t → Fin n) :=
  PromoInsert.imagesIn (Function.Embedding.subtype fun j => j ∈ F) (B.image Subtype.val) x

theorem count_peak (hn : Room n) (ht : t ≤ n)
    (mass : 0.001 ≤ ∑ g ∈ B, μ.mass g)
    (mix : (RandomPrefix.asMean μ).Mixes (Tuples n t) ((n:ℝ)^(-0.105*(t:ℝ))))
    (lists : ∀ x : Fin t → Fin n, ((peak F B x).card:ℝ) ≤ exp L) :
    (F.card.descFactorial t : ℝ) ≤ 2000 * exp L := by
  classical
  let T := (univ : Finset (Tuples n t)).filter fun y => ∀ i, y i ∈ F
  let hits (x : Tuples n t) := (B.image fun g => g • x) ∩ T
  have pos : (0:ℝ) < n.descFactorial t :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr ht)
  have many : F.card.descFactorial t ≤ T.card := by
    let f (x : Fin t ↪ F) := x.trans (Function.Embedding.subtype fun j => j ∈ F)
    have m : ∀ x ∈ (univ : Finset (Fin t ↪ F)), f x ∈ T :=
      fun x _ => mem_filter.mpr ⟨mem_univ _,fun i => (x i).property⟩
    have i : Function.Injective f := by
      intro x y eq
      apply Function.Embedding.ext
      intro j
      apply Subtype.ext
      exact congrArg (fun a : Tuples n t => a j) eq
    simpa only [card_univ,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin]
      using card_le_card_of_injOn f m i.injOn
  have few (x : Tuples n t) : ((hits x).card:ℝ) ≤ exp L := by
    have inj : Function.Injective (fun y : Tuples n t => (y : Fin t → Fin n)) :=
      fun _ _ h => DFunLike.coe_injective h
    apply le_trans _ (lists x)
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn _ ?_ inj.injOn
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_image.mpr ⟨g.val,mem_image_of_mem _ hg,rfl⟩,?_⟩
    exact fun i => ⟨⟨_,(mem_filter.mp hy').2 i⟩,rfl⟩
  have one : (n:ℝ)^(-0.105*(t:ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hn.one.le
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  let e (x y : Tuples n t) (g : A n) : ℝ := if g • x = y then 1 else 0
  have mx (x y : Tuples n t) : ∑ g ∈ B, μ.mass g * e x y g ≤ 2/(n.descFactorial t:ℝ) := by
    refine le_trans (sum_le_univ_sum_of_nonneg (fun g => mul_nonneg (μ.mass_nonneg _)
      (by unfold e; split <;> norm_num))) ?_
    rw [← Law.ex_eq_sum_mass]
    change (RandomPrefix.asMean μ).mean (e x y) ≤ _
    have hu := (abs_le.mp (Babai.Law.mixes_iff.mp (mix.weaken one) x y)).2
    rw [tuple_card,one_mul] at hu
    rw [div_eq_mul_inv,two_mul]
    exact sub_le_iff_le_add.mp hu
  have upper (x : Tuples n t) :
      ∑ y ∈ T, ∑ g ∈ B, μ.mass g * e x y g ≤ exp L * (2/(n.descFactorial t:ℝ)) := by
    rw [← sum_subset (show hits x ⊆ T from inter_subset_right)]
    · refine (sum_le_sum (fun y _ => mx x y)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (few x) (by positivity)
    intro y hy miss
    apply sum_eq_zero
    intro g hg
    have ne : g • x ≠ y := fun h => miss (mem_inter.mpr ⟨mem_image.mpr ⟨g,hg,h⟩,hy⟩)
    simp [e,ne]
  have lower (y : Tuples n t) :
      0.001 ≤ ∑ x : Tuples n t, ∑ g ∈ B, μ.mass g * e x y g := by
    rw [sum_comm]
    apply mass.trans
    refine sum_le_sum fun g _ => ?_
    refine le_trans ?_ (single_le_sum (f:=fun x => μ.mass g * e x y g)
      (fun x _ => mul_nonneg (μ.mass_nonneg _) (by unfold e; split <;> norm_num))
      (mem_univ (g⁻¹ • y)))
    have heq : g • g⁻¹ • y = y := smul_inv_smul g y
    simp [e,heq]
  have both := (sum_le_sum (fun y (_ : y ∈ T) => lower y))
  rw [sum_comm] at both
  have h := both.trans (sum_le_sum (fun x (_ : x ∈ univ) => upper x))
  rw [sum_const,nsmul_eq_mul,sum_const,card_univ,tuple_card,nsmul_eq_mul,
    mul_left_comm _ (exp L),mul_div_cancel₀ _ pos.ne'] at h
  linarith only [h,Nat.cast_le (α:=ℝ) |>.mpr many]

theorem reclaim (hn : Room n) (low : 1 ≤ t) (small : (t:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (large : (n:ℝ)^(499999/1000000:ℝ) ≤ F.card)
    (mass : 0.001 ≤ ∑ g ∈ B, μ.mass g)
    (mix : (RandomPrefix.asMean μ).Mixes (Tuples n t) ((n:ℝ)^(-0.105*(t:ℝ))))
    (lists : ∀ x : Fin t → Fin n, ((peak F B x).card:ℝ) ≤ exp L) :
    0.498*(t:ℝ)*log n ≤ L := by
  have tn : t ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact small.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (show (0.0158:ℝ) ≤ 1 by norm_num)).trans_eq (rpow_one _))
  have two : 2 ≤ log (n:ℝ)^10 := le_trans (by linarith only [hn.long])
    (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have upper := count_peak hn tn mass mix lists
  have p := rpow_pos_of_pos hn.pos (0.499:ℝ)
  have twice := (mul_le_mul_of_nonneg_right two p.le).trans
    ((hn.power (y:=499999/1000000) (by norm_num)).trans large)
  have sm := small.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (show (0.0158:ℝ) ≤ 0.499 by norm_num))
  have le : (n:ℝ)^(0.499:ℝ) ≤ ((F.card+1-t:ℕ):ℝ) := by
    have h : t ≤ F.card+1 := (Nat.cast_le (α:=ℝ)).mp (by
      push_cast
      linarith only [sm,twice,p])
    rw [Nat.cast_sub h]
    push_cast
    linarith only [sm,twice]
  have cnt : ((n:ℝ)^(0.499:ℝ))^t ≤ (F.card.descFactorial t:ℝ) := by
    apply (pow_le_pow_left₀ p.le le _).trans
    exact_mod_cast Nat.pow_sub_le_descFactorial F.card t
  have comp := log_le_log (pow_pos p t) (cnt.trans upper)
  rw [log_pow,log_rpow hn.pos,log_mul (by norm_num) (exp_pos _).ne',log_exp] at comp
  have a := le_mul_of_one_le_left hn.plus.le ((Nat.one_le_cast (α:=ℝ)).mpr low)
  linarith only [comp,a,hn.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000)]

end Six.Training
#print axioms Six.Training.reclaim
