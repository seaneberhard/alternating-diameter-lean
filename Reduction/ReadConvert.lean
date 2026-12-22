import Reduction.Laws

/-! Section 2, Lemma 2.3. The transition law is uniform on one outer ball.
Summing translates of the inner ball gives the pointwise lower bound for
all starting points at once. We iterate the same transition law. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {S B C : Finset G} {N n t : ℕ} {d R : ℝ}

/-- Equality at the endpoint still gives a doubling step. -/
lemma convert_step (hN : 1 ≤ N) (hv : volume S (N*d) ≤ N*log 2) :
    ∃ i : ℕ, i < N ∧
      ((ball S ((i+1:ℕ)*d)).card : ℝ) ≤ 2*(ball S ((i:ℝ)*d)).card := by
  by_contra! bad
  have lower (i : ℕ) (hi : i ≤ N) :
      (2:ℝ)^i ≤ (ball S ((i:ℝ)*d)).card := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
    | succ i ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans
        (bad i hi).le
  cases N with
  | zero => omega
  | succ i =>
    have strict : (2:ℝ)^i.succ < (ball S ((i.succ:ℝ)*d)).card := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (lower i (by omega)) (by norm_num)).trans_lt
        (bad i (by omega))
    have hl := Real.log_lt_log (by positivity) strict
    rw [Real.log_pow] at hl
    exact hv.not_gt hl

/-- For any target y, a right translate of C gives the sum over all c • y.
Sum over y and use the bijectivity of every c. Point indicators give
each transition probability at least 1/(2|X|). -/
lemma convert_minorise (hb : B.Nonempty) (size : (B.card:ℝ) ≤ 2*C.card)
    (shift : ∀ x y : X, ∃ g : G, g • x = y ∧ ∀ c ∈ C, c*g ∈ B)
    (f : X → ℝ) (hf : ∀ y, 0 ≤ f y) (x : X) :
    unif f / 2 ≤ (Law.uniform hb).act f x := by
  classical
  have hx : Nonempty X := ⟨x⟩
  have pos : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have bp : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hb)
  have single (y : X) : ∑ c ∈ C, f (c • y) ≤ ∑ b ∈ B, f (b • x) := by
    obtain ⟨g,he,hg⟩ := shift x y
    have sub : C.image (fun c => c*g) ⊆ B := Finset.image_subset_iff.mpr hg
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => hf (b • x)))
    rw [Finset.sum_image (by intro c _ e _ h; exact mul_right_cancel h)]
    simp only [mul_smul,he,le_refl]
  have total := Finset.sum_le_sum (s:=univ) (fun y _ => single y)
  rw [Finset.sum_comm] at total
  have perm (c : G) : ∑ y, f (c • y) = ∑ y, f y := Equiv.sum_comp (MulAction.toPerm c) f
  simp only [perm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  change ((Fintype.card X:ℝ)⁻¹ * ∑ y, f y)/2 ≤ (B.card:ℝ)⁻¹ * ∑ b ∈ B, f (b • x)
  rw [le_inv_mul_iff₀ bp]
  apply le_of_not_gt
  intro gt
  have mult := mul_lt_mul_of_pos_left gt pos
  rw [show (Fintype.card X:ℝ) * ((B.card:ℝ) * (((Fintype.card X:ℝ)⁻¹ * ∑ y, f y)/2))
      = (B.card:ℝ) * (∑ y, f y) / 2 by field_simp] at mult
  linarith only [mult,total,mul_le_mul_of_nonneg_right size (Finset.sum_nonneg (s:=univ)
    (fun y _ => hf y))]

private lemma uniform_sub (f g : X → ℝ) :
    unif (fun y => f y - g y) = unif f - unif g := by
  simp only [unif,Finset.sum_sub_distrib,mul_sub]

omit [Fintype X] in
private lemma act_sub (ν : Law B) (f g : X → ℝ) (x : X) :
    ν.act (fun y => f y - g y) x = ν.act f x - ν.act g x :=
  map_sub ν.mean (fun b => f (b • x)) (fun b => g (b • x))

omit [Fintype X] in
private lemma act_const (ν : Law B) (c : ℝ) (x : X) : ν.act (fun _ => c) x = c :=
  ν.const c

/-- On centred functions the positive remainder after subtracting half the
uniform law has mass 1/2. -/
lemma convert_half {ν : Law B}
    (minor : ∀ f : X → ℝ, (∀ y, 0 ≤ f y) → ∀ x, unif f / 2 ≤ ν.act f x)
    {f : X → ℝ} {a D : ℝ} (avg : unif f = a) (bound : ∀ y, |f y - a| ≤ D) (x : X) :
    |ν.act f x - a| ≤ D / 2 := by
  have hx : Nonempty X := ⟨x⟩
  have low := minor (fun y => f y - (a-D))
    (fun y => by linarith only [(abs_le.mp (bound y)).1]) x
  have high := minor (fun y => (a+D) - f y)
    (fun y => by linarith only [(abs_le.mp (bound y)).2]) x
  rw [uniform_sub,act_sub,unif_const,act_const,avg] at low high
  rw [abs_le]
  constructor <;> linarith only [low,high]

/-- Independent copies of the same averaging law give the relative error
2⁻ᵐ times the size of the orbit. -/
lemma convert_copies [Fintype G] [MulAction.IsPretransitive G X]
    (hr : 0 ≤ R) (ν : Law (ball S R))
    (minor : ∀ f : X → ℝ, (∀ y, 0 ≤ f y) → ∀ x, unif f / 2 ≤ ν.act f x) (m : ℕ) :
    ∃ μ : Law (ball S (R*m)), μ.Mixes X ((2:ℝ)⁻¹^m * Fintype.card X) := by
  induction m with
  | zero =>
    refine ⟨Law.point (one_ball _ _),?_⟩
    intro f hf x
    have hx : Nonempty X := ⟨x⟩
    have c : 1 ≤ (Fintype.card X:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have p : (Fintype.card X:ℝ) ≠ 0 := by linarith
    have h₁ : f x ≤ Fintype.card X * unif f := by
      rw [unif,←mul_assoc,mul_inv_cancel₀ p,one_mul]
      exact Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ x)
    have h₂ := le_mul_of_one_le_left (unif_nonneg hf) c
    change |f ((1:G) • x) - unif f| ≤ _
    rw [one_smul,pow_zero,one_mul,abs_le]
    constructor <;> linarith only [h₁,h₂,hf x,unif_nonneg hf]
  | succ m ih =>
    obtain ⟨μ,hμ⟩ := ih
    have prod : ∀ a ∈ ball S (R*m), ∀ b ∈ ball S R, a*b ∈ ball S (R*m.succ) := by
      intro a ha b hb
      rw [Nat.cast_succ,mul_add,mul_one]
      exact mem_ball_mul (by positivity) hr ha hb
    refine ⟨μ.product ν prod,?_⟩
    intro f hf x
    have avg : unif (μ.act f) = unif f := by
      rw [← unif_orbit (G:=G) (μ.act f) x,μ.orbit_stationary,unif_orbit]
    have est := convert_half minor avg (hμ f hf) x
    change |(μ.product ν prod).act f x - unif f| ≤ _
    rw [Law.product_act]
    refine est.trans_eq ?_
    rw [pow_succ]
    ring

/-- The constant 20 suffices even after converting to relative errors. -/
lemma convert_price (hn : 1 ≤ n) {a : ℕ} (ha : a ≤ n^t) :
    (2:ℝ)⁻¹^⌈20*(t:ℝ)*log (n:ℝ)⌉₊ * a ≤ precision n t := by
  have hlog : (11:ℝ)/20 ≤ log 2 := by
    have h := add_le_add (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)/3))
      (Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ)/4))
    rw [←Real.log_mul (by norm_num) (by norm_num),
      show (2:ℝ)/3 * (3/4) = 2⁻¹ by norm_num,Real.log_inv] at h
    linarith
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have upper : (a:ℝ) ≤ (n:ℝ)^t := by exact_mod_cast ha
  refine (mul_le_mul_of_nonneg_left upper (by positivity :
      0 ≤ (2:ℝ)⁻¹^⌈20*(t:ℝ)*log (n:ℝ)⌉₊)).trans ?_
  unfold precision
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by positivity),log_pow,log_inv,log_pow,log_inv,log_pow]
  push_cast
  linarith only [Nat.le_ceil (20*(t:ℝ)*log (n:ℝ)),
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) ⌈20*(t:ℝ)*log (n:ℝ)⌉₊)]

/-- Lemma 2.3 on a single finite transitive space. The orbit need only
have at most n^t elements. -/
theorem convert_orbit [Fintype G] [tr : MulAction.IsPretransitive G X]
    (hn : 1 ≤ n) (size : Fintype.card X ≤ n^t)
    (hd : 0 < d) (hN : 1 ≤ N) (walk : Reaches (ball S d) X) :
    (N:ℝ)*log 2 < volume S (N*d) ∨
    ∃ μ : Law (ball S ((N:ℝ)*d*⌈20*(t:ℝ)*log (n:ℝ)⌉₊)), μ.Mixes X (precision n t) := by
  rcases lt_or_ge ((N:ℝ)*log 2) (volume S (N*d)) with high|low
  · exact .inl high
  obtain ⟨i,hi,step⟩ := convert_step hN low
  let B := ball S ((i+1:ℕ)*d)
  let C := ball S ((i:ℝ)*d)
  have hb : B.Nonempty := ⟨1,one_ball _ _⟩
  have shift : ∀ x y : X, ∃ g : G, g • x = y ∧ ∀ c ∈ C, c*g ∈ B := by
    intro x y
    obtain ⟨a,ha⟩ := MulAction.exists_smul_eq G x y
    obtain ⟨g,hg,he⟩ := walk x a
    refine ⟨g,he.trans ha,?_⟩
    intro c hc
    unfold B
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact mem_ball_mul (by positivity) hd.le hc hg
  have sub : B ⊆ ball S (N*d) :=
    ball_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd.le)
  let ν := (Law.uniform hb).enlarge sub
  have minor : ∀ f : X → ℝ, (∀ y, 0 ≤ f y) → ∀ x, unif f / 2 ≤ ν.act f x :=
    convert_minorise hb step shift
  obtain ⟨μ,hμ⟩ := convert_copies (by positivity) ν minor ⌈20*(t:ℝ)*log (n:ℝ)⌉₊
  exact .inr ⟨μ,hμ.weaken (convert_price hn size)⟩

/-- Equivalently, a single measure satisfies the relative error bound at
each pair of points. -/
theorem convert_points [Fintype G] [tr : MulAction.IsPretransitive G X] [DecidableEq X]
    (hn : 1 ≤ n) (size : Fintype.card X ≤ n^t)
    (hd : 0 < d) (hN : 1 ≤ N) (walk : Reaches (ball S d) X) :
    (N:ℝ)*log 2 < volume S (N*d) ∨
    ∃ μ : Law (ball S ((N:ℝ)*d*⌈20*(t:ℝ)*log (n:ℝ)⌉₊)), ∀ x y : X,
      |(Fintype.card X:ℝ) * μ.mean (fun g => if g • x = y then 1 else 0) - 1| ≤
        precision n t := by
  rcases convert_orbit (tr := tr) hn size hd hN walk with grow|⟨μ,mix⟩
  · exact .inl grow
  refine .inr ⟨μ,fun x y => ?_⟩
  have hx : Nonempty X := ⟨x⟩
  have p : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he := mul_le_mul_of_nonneg_left (Law.mixes_iff.mp mix x y) p.le
  rw [mul_left_comm _ (precision n t),mul_inv_cancel₀ p.ne',mul_one] at he
  have scale (z : ℝ) : |(Fintype.card X:ℝ)*z - 1| =
      (Fintype.card X:ℝ)*|z - (Fintype.card X:ℝ)⁻¹| := by
    rw [← mul_inv_cancel₀ p.ne',← mul_sub,abs_mul,abs_of_pos p]
  rw [scale]
  exact he

/-- Tuple form with precisely the cost in the reading version. -/
theorem convert_level {S : Finset (A n)} (ht : t+2 ≤ n) (hd : 0 < d) (hN : 1 ≤ N)
    (walk : Reaches (ball S d) (Tuples n t)) :
    (N:ℝ)*log 2 < volume S (N*d) ∨
      Level S ((N:ℝ)*d*⌈20*(t:ℝ)*log (n:ℝ)⌉₊) t := by
  have card : Fintype.card (Tuples n t) ≤ n^t := by
    rw [tuple_card]
    exact Nat.descFactorial_le_pow n t
  rcases convert_orbit (tr := transitive ht) (by omega : 1 ≤ n) card hd hN walk with grow|mix
  · exact .inl grow
  exact .inr ⟨ht,mix⟩

/-- The global radius follows by choosing N just above log₂ |G|. -/
theorem convert_global {S : Finset (A n)} (ht : t+2 ≤ n) (hd : 0 < d)
    (walk : Reaches (ball S d) (Tuples n t)) :
    Level S ((⌈log (2*Fintype.card (A n):ℝ)/log 2⌉₊:ℝ)*d*⌈20*(t:ℝ)*log (n:ℝ)⌉₊) t := by
  let N := ⌈log (2*Fintype.card (A n):ℝ)/log 2⌉₊
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have card : 0 < (Fintype.card (A n):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cap : log (Fintype.card (A n):ℝ) < (N:ℝ)*log 2 := by
    have h : log (2*Fintype.card (A n):ℝ) ≤ (N:ℝ)*log 2 :=
      (div_le_iff₀ h2).mp (Nat.le_ceil (log (2*Fintype.card (A n):ℝ)/log 2))
    rw [Real.log_mul (by norm_num) card.ne'] at h
    exact lt_of_lt_of_le (lt_add_of_pos_left _ h2) h
  have hN : 1 ≤ N := by
    by_contra! h
    have hz : N = 0 := by omega
    rw [hz,Nat.cast_zero,zero_mul] at cap
    exact (log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)).not_gt cap
  rcases convert_level ht hd hN walk with high|law
  · exact False.elim ((cap.trans high).not_ge (volume_order _ _))
  exact law

#print axioms convert_points
#print axioms convert_level
#print axioms convert_global

end Babai.Alt.Reading
end
