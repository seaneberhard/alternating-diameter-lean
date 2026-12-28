import Six.NestSigned

/-!
# Exact routing with a variable depth and number of turns

Paper.tex lines 917–977, 1006–1033, 2469 and 3211–3226.
At the smaller fixed-letter threshold the relative variance allowance
is n^(-.01). The loss estimate takes account of all 2^e expansions,
including at the larger target .05295.
-/

noncomputable section
open Real Finset Equiv Babai.Alt Vtlean.NonVN

namespace Six.NestExact
open NestCodes NestSigned NestPass NestKernel NestTree NestSquare NestLoss NestSelection
  NestAssembly NestVolume NestMoments NestExponents NestScales NestChain NestRouting

variable {n k d e m : ℕ} {S B : Finset (A n)} {R u f : ℝ} {a : A n}

def accuracy (n e : ℕ) := ⌈1000 * (2:ℝ)^e * log (n:ℝ)⌉₊

structure Diagrams (a : A n) (k e : ℕ) : Prop where
  single : ∀ j ≤ e, Count a.val (accuracy n e) ((n:ℝ)^(-0.5:ℝ))
    (meeting (m := steps n) a.val j)
  pair : ∀ j ≤ e, Count a.val (accuracy n e) ((n:ℝ)^(-0.5:ℝ))
    (fun v w : Signs (steps n) => fun g => (meeting a.val j v w g).offDiag)

def Candidates (a : A n) (_k e : ℕ) : Prop :=
  ∀ {B : Finset (A n)} (μ : Babai.Law B),
    μ.Mixes (Tuples n (accuracy n e)) (n:ℝ)⁻¹ →
      ∃ Z, FreshAt a.val μ (steps n) e 0.01 Z

lemma enough_letters (hn : Large n)
    (hf : (n:ℝ)^f ≤ ((Babai.Alt.fixed a).card:ℝ))
    (hk : k ≤ ⌈(n:ℝ)^u⌉₊) (hu : 0 ≤ u) (enough : u+1+0.00002 ≤ 2*f) :
    (k:ℝ) ≤ (fixed a.val ^ 2 / n) / 3 := by
  have np := hn.pos
  have l : 1 ≤ (n:ℝ)^u := one_le_rpow hn.one.le hu
  have h : 6 ≤ (n:ℝ)^(0.00002:ℝ) := by
    rw [rpow_def_of_pos np]
    exact le_trans (by linarith only [hn.log]) (add_one_le_exp _)
  have high := (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one (by positivity)).le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3),le_div_iff₀ np,NestWords.fixed_val]
  calc
    _ ≤ (n:ℝ)^u * (n:ℝ)^(0.00002:ℝ) * n := by
      apply mul_le_mul_of_nonneg_right _ np.le
      linarith only [high,l,mul_le_mul_of_nonneg_left h (zero_le_one.trans l)]
    _ ≤ ((n:ℝ)^f)^2 := by
      rw [← rpow_add np,← rpow_add_one np.ne',← rpow_mul_natCast np.le]
      apply rpow_le_rpow_of_exponent_le hn.one.le
      push_cast
      linarith only [enough]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hf _

lemma sizes (hn : Large n) (hk : k ≤ ⌈(n:ℝ)^u⌉₊)
    (hu : 0 ≤ u) (hu' : u ≤ 0.05295) :
    (k:ℝ) * (204 * (n:ℝ)^(-0.08:ℝ)) < 1 ∧ (k:ℝ) ≤ 1 + (n:ℝ)/4 := by
  have np := hn.pos
  have l : 1 ≤ (n:ℝ)^u := one_le_rpow hn.one.le hu
  have h : 408 < (n:ℝ)^(0.02:ℝ) := by
    rw [rpow_def_of_pos np]
    exact lt_of_lt_of_le (by linarith only [hn.log]) (add_one_le_exp _)
  have high := (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one (by positivity)).le
  have hk' : 204 * (k:ℝ) < (n:ℝ)^(0.08:ℝ) := by
    calc
      _ ≤ 408 * (n:ℝ)^u := by linarith only [high,l]
      _ < (n:ℝ)^(0.02:ℝ) * (n:ℝ)^u := mul_lt_mul_of_pos_right h (by positivity)
      _ ≤ _ := by
        rw [← rpow_add np]
        exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hu'])
  constructor
  · rw [rpow_neg np.le, ← mul_assoc, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by rwa [mul_comm])
  · have b := rpow_le_rpow_of_exponent_le hn.one.le (show (0.08:ℝ) ≤ 1 by norm_num)
    rw [rpow_one] at b
    linarith only [hk',b,np]

local notation "M" => (fixed a.val ^ 2 / n)
local notation "I" => (A n × A n)

lemma score_bound (hn : Large n) (ht : (2:ℝ)^e ≤ (n:ℝ)^(0.01595:ℝ))
    (hf : 0 < fixed a.val)
    (hs : ((Babai.Alt.fixed (a^2)).card:ℝ) < (n:ℝ)^(0.804:ℝ))
    (μ : Babai.Law B) (htn : accuracy n e + 2 ≤ n)
    (mix : μ.Mixes (Tuples n (accuracy n e)) (n:ℝ)⁻¹)
    (diag : Diagrams a k e)
    {Z : I → ℕ → Finset (Fin n)} (fresh : FreshAt a.val μ (steps n) e 0.01 Z) :
    (∑ i, NestDiagram.weights μ i * score n ((n:ℝ)^(-0.085:ℝ)) ((n:ℝ)^(-0.08:ℝ))
      M e (firstK a.val left right (steps n) i) (secondK a.val left right (steps n) i)
        (Z i)) < 1 := by
  have np := hn.pos
  have lp := hn.plus
  have hineq : (n:ℝ)⁻¹ ≤ (n:ℝ)^(-0.5:ℝ) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have h100 : 100 * (n:ℝ)^(-0.5:ℝ) ≤ (n:ℝ)^(-0.18:ℝ) := by
    have h : 100 ≤ (n:ℝ)^(0.32:ℝ) := by
      rw [rpow_def_of_pos np]
      exact le_trans (by linarith only [hn.L]) (add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_right h (rpow_nonneg np.le _)).trans_eq
      (by rw [← rpow_add np]; congr 1; norm_num)
  have est := estimates μ htn mix (by positivity) hineq h100 diag.single diag.pair fresh
  have hn5 : 16 ≤ (n:ℝ)^(0.005:ℝ) := by
    rw [rpow_def_of_pos np]
    exact le_trans (by linarith only [hn.log]) (add_one_le_exp _)
  have he : (e:ℝ)+1 ≤ (n:ℝ)^(0.005:ℝ) := by
    have b := log_le_log (by positivity) ht
    rw [log_pow,log_rpow np] at b
    have ele : (e:ℝ) ≤ log n := by
      linarith only [b,lp,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
        (Nat.cast_nonneg (α:=ℝ) e)]
    nlinarith only [ele,lp,(NestWords.room hn (δ:=0.005) (by norm_num)).absorb,
      sq_nonneg (log n)]
  have hm : steps n + 1 = ⌈20 * log (n:ℝ)⌉₊ := Nat.sub_add_cancel
    (Nat.ceil_pos.mpr (by positivity))
  have high : (steps n:ℝ)+1 ≤ 20 * log n + 1 := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,hm]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hsq : NestSquare.fixed (a.val^2) < (n:ℝ)^(0.804:ℝ) := by
    rwa [← Subgroup.coe_pow,NestWords.fixed_val]
  have los := discarded_at a.val (NestWords.room hn (δ:=0.00005) (by norm_num))
    (by norm_num : (0.00005:ℝ)+0.01595 ≤ 0.016) high ht hsq
  have hb := score_at a.val left right (NestDiagram.weights μ) Z
    (by rw [Fintype.card_fin]; exact NestWords.room hn (by norm_num)) hf
    (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin];exact he)
    (by rw [Fintype.card_fin];exact los) (by rw [Fintype.card_fin];exact hm)
    (NestCodes.nonneg μ) (NestCodes.total μ) (by norm_num : (0.01:ℝ) ≤ 0.01) est
  rw [Fintype.card_fin] at hb
  exact hb

theorem route (hn : Large n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ R) (ha : a ∈ ball S R)
    (hf : (n:ℝ)^f ≤ ((Babai.Alt.fixed a).card:ℝ))
    (hs : ((Babai.Alt.fixed (a ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ))
    (hk : 0 < k) (hk' : k ≤ ⌈(n:ℝ)^u⌉₊) (hu : 0 ≤ u) (hu' : u ≤ 0.05295)
    (enough : u + 1 + 0.00002 ≤ 2*f)
    (tree : NestTree.Tree d e k) (ht : (2:ℝ)^e ≤ (n:ℝ)^(0.01595:ℝ))
    (lev : Level S R ⌈1000 * (2:ℝ)^e * log (n:ℝ)⌉₊)
    (diag : Diagrams a k e) (fresh : Candidates a k e) :
    ((n:ℝ)/2)^k ≤ ((ball S (4000 * (k:ℝ) * (2:ℝ)^d * log (n:ℝ) * R)).card:ℝ) := by
  have np := hn.pos
  have lp := hn.plus
  obtain ⟨htn,μ,hμ⟩ := lev
  have leng : 0 < accuracy n e := by unfold accuracy; positivity
  have hu0 : precision n (accuracy n e) ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ np (le_self_pow₀ hn.one.le (by omega))
  have mix := hμ.weaken hu0
  obtain ⟨Z,hZ⟩ := fresh μ mix
  have hp : 0 < fixed a.val := by
    rw [NestWords.fixed_val]
    exact (rpow_pos_of_pos np _).trans_le hf
  have en := enough_letters hn hf hk' hu enough
  have hscore := score_bound hn ht hp hs μ htn mix diag hZ
  obtain ⟨small,cap⟩ := sizes hn hk' hu hu'
  have scale := NestScales.scales (n := (n:ℝ))
    (by exact_mod_cast (by have := hn.size; omega : 2 ≤ n))
    (by rw [rpow_def_of_pos np]; exact le_trans (by linarith only [hn.log]) (add_one_le_exp _))
  let l := steps n
  have row : ∀ i j, j ≤ e → ∀ x,
      ∑ y, firstK a.val left right l i j x y ≤ 1 :=
    fun i j _ x => kernel_upper _ _ _ weight_nonneg (weight_total l) x univ
  obtain ⟨i,hi,size,hsq,loops⟩ := NestSelection.select (NestCodes.nonneg μ)
    (NestCodes.total μ) np (rpow_pos_of_pos np (-0.085)) scale.pos
    (by positivity) en row hscore
  let A' := colour a.val left i
  let C' := colour a.val right i
  let η := (n:ℝ)^(-0.08:ℝ)
  let U := fun j => goodLetters n η (firstK a.val left right l i j)
  let q := ⌊η * n⌋₊
  have hq : (q:ℝ) ≤ η * n := Nat.floor_le (by unfold η; positivity)
  have sz : ∀ j ≤ e, (U j)ᶜ.card ≤ q := fun j hj => Nat.le_floor (size j hj)
  have vol : (U 0).card.descFactorial k ≤ Nat.card ↥(balls (alternatingGroup (Fin n))
      (NestWords.length S) R (k * 2^d * (60 * (l+1) * 3))) := by
    have hc := NestWords.cost gen
    have ha' := (NestWords.length_iff gen hr a).mpr ha
    obtain ⟨h1,h2⟩ := NestCodes.support μ i hi
    have ac : A' ∈ balls (alternatingGroup (Fin n)) (NestWords.length S) R 3 :=
      short_conjugate hc a.property ha' i.1.property ((NestWords.length_iff gen hr i.1).mpr h1)
    have cc : C' ∈ balls (alternatingGroup (Fin n)) (NestWords.length S) R 3 :=
      short_conjugate hc a.property ha' i.2.property ((NestWords.length_iff gen hr i.2).mpr h2)
    refine volume_tree (U := U) (s := @signs l) (p := weight) (q := q) (η := η) (L := l+1)
      (budget hc hr) (at_zero hc) ac cc (by rw [Fintype.card_fin];exact scale.degree) tree
      le_rfl scale.pos.le scale.small (by rw [Fintype.card_fin];exact hq) small
      weight_nonneg (weight_total l) (fun x => (signs_length x).le) sz ?_ ?_
    · intro j hj
      refine ⟨_,loops j hj,fun x hx => ?_⟩
      obtain ⟨hz,hu⟩ := mem_inter.mp hx
      exact ⟨hu,hZ.valid i hi j hj x hz⟩
    · intro j hj x hx y hy hxy
      rw [Fintype.card_fin]
      have bound : KernelBound (pairsIn (U j)) (secondK a.val left right l i j)
          ((n:ℝ) * (n-1:ℝ)) ((n:ℝ)^(-0.085:ℝ)) η :=
        pairBound weight _ _ weight_nonneg (weight_total l)
          (card_pair (by rw [Fintype.card_fin])) (by linarith [scale.degree]) scale.norm
          scale.pos.le (size j hj) (fun _ hx => mem_goodLetters.mp hx) (hsq j hj)
      apply flat_of_kernel weight_nonneg bound (pairK_dominated weight _ _ weight_nonneg)
        scale.decay scale.gap (s := ⟨(x,y),hxy⟩)
      exact mem_filter.mpr ⟨mem_univ _,hx,hy⟩
  have out : ((n:ℝ)/2)^k ≤ ((U 0).card.descFactorial k:ℝ) := by
    have h' := tuples (U := U 0) (k := k) (η := η) scale.small
      (by rw [Fintype.card_fin]; exact size 0 (by omega)) (by rw [Fintype.card_fin]; exact cap)
    rwa [Fintype.card_fin] at h'
  apply out.trans
  apply Nat.cast_le.mpr
  apply vol.trans
  apply NestWords.ball_card gen (by positivity)
  apply mul_le_mul_of_nonneg_right _ hr
  have hl : (l:ℝ) + 1 ≤ 21 * log n := by
    have h : l + 1 = ⌈20 * log (n:ℝ)⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,h]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [hn.L])
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (k:ℝ) * 2^d),
    mul_nonneg (by positivity : 0 ≤ (k:ℝ)*2^d) lp.le]

end Six.NestExact
#print axioms Six.NestExact.route
