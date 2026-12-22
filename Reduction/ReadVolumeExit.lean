import Reduction.Terminal
import Reduction.ReadSmallFinish
import Reduction.ReadRatio
import Reduction.ReadDecode
import Reduction.ReadCondition
import Reduction.ReadPathMoments
import Reduction.ReadVolumeGain

/-! Section 7. At each radius the prediction and path arguments must
supply the same set of letters. The only enlargement during growth is
by nine. A small support at the stopping radius is paid for once. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Nest Finish Paths
variable {n b L : ℕ} {S : Finset (A n)} {δ ε r γ N : ℝ}

/-- The local growth conclusion needed for iteration. Far S r concerns
all the nonidentity words in the ball of radius 4r. -/
def VolumeGain : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
  ∃ (γ : ℝ) (N : ℕ), 0 < γ ∧ ∀ n ≥ N, ∀ (S : Finset (A n)) (r : ℝ),
    0 ≤ r → Far S r → Level S r (start n) → (n:ℝ)^δ ≤ volume S r →
      (1+γ)*volume S r < volume S (9*r)

/-- Actual radii in the original generators, with the opening law retained. -/
theorem termination (hn : Large n) (hr : 1 ≤ r)
    (hd : 0 < δ) (hg : 0 < γ)
    (step : ∀ x : ℝ, 0 ≤ x → Far S x → Level S x (start n) →
      (n:ℝ)^δ ≤ volume S x → (1+γ)*volume S x < volume S (9*x))
    (lev : Level S r (start n)) (low : (n:ℝ)^δ ≤ volume S r) :
    ∃ i : ℕ, (9:ℝ)^i ≤ (n:ℝ)^(Babai.Radius.cost (1+γ) 9) ∧
      Level S (9^i*r) (start n) ∧ ¬Far S (9^i*r) := by
  obtain ⟨t, count, price⟩ := Babai.Radius.steps (show (1:ℝ) ≤ 9 by norm_num)
    (show 1 < 1+γ by linarith) hn.pos (by linarith only [hn.L])
  have up (i : ℕ) : r ≤ (9:ℝ)^i*r :=
    le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ (by norm_num))
  by_contra fail
  have far (i : ℕ) (hi : i ≤ t) : Far S (9^i*r) := by
    by_contra bad
    exact fail ⟨i, (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9) hi).trans price,
      lev.radius (up i), bad⟩
  have growth (i : ℕ) (hi : i ≤ t) : (1+γ)^i ≤ volume S (9^i*r) := by
    induction i with
    | zero =>
      rw [pow_zero, pow_zero, one_mul]
      exact (one_le_rpow hn.one.le hd.le).trans low
    | succ i ih =>
      have small := Nat.le_of_succ_le hi
      have h := step _ (by positivity) (far i small) (lev.radius (up i))
        (low.trans (volume_le (ball_mono (up i))))
      rw [pow_succ', pow_succ' (9:ℝ), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih small) (by positivity)).trans h.le
  have cap := (far t le_rfl).cap hn (by positivity)
  linarith only [count.trans (growth t le_rfl), cap,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn.pos) hn.pos.le, hn.pos,
    pow_le_pow_right₀ hn.one.le (by decide : 2 ≤ 3), sq_nonneg (n:ℝ)]

/-- The chosen length is long enough to separate equal strings and short
enough to absorb their survival cost, uniformly for all large n. -/
private lemma path_scales (hn : 1 < (n:ℝ)) (hd : 0 < δ) (hd' : δ ≤ 1)
    (big : 10^16 ≤ δ^3*log (n:ℝ)) (deep : 100 ≤ δ*log (n:ℝ))
    (len : L = ⌈δ*log (n:ℝ)/100⌉₊) (long : exp (300/δ) ≤ (b:ℝ)) :
    (L:ℝ)+1 ≤ log (n:ℝ) ∧
    10^12*log (n:ℝ)^2 ≤ (n:ℝ)^(δ/4) ∧
    (16:ℝ)^L ≤ (n:ℝ)^(δ/4) ∧ (n:ℝ) ≤ (b:ℝ)^L := by
  have np := zero_lt_one.trans hn
  have lp := log_pos hn
  have low : δ*log (n:ℝ)/100 ≤ L := len.symm ▸ Nat.le_ceil _
  have high : (L:ℝ) < δ*log (n:ℝ)/100+1 := by
    rw [len]
    exact Nat.ceil_lt_add_one (by positivity)
  have bp := (exp_pos _).trans_le long
  have long' : 300 ≤ δ*log (b:ℝ) := by
    rw [mul_comm, ← div_le_iff₀ hd, le_log_iff_exp_le bp]
    exact long
  have lb : 0 < log (b:ℝ) := pos_of_mul_pos_right (by linarith only [long']) hd.le
  refine ⟨by linarith only [high,deep,mul_le_mul_of_nonneg_right hd' lp.le], ?_, ?_, ?_⟩
  · have t := pow_div_factorial_le_exp _ (show 0 ≤ log (n:ℝ)*(δ/4) by positivity) 3
    norm_num [Nat.factorial] at t
    rw [Real.rpow_def_of_pos np]
    linarith only [t, mul_le_mul_of_nonneg_right big (sq_nonneg (log (n:ℝ))),
      sq_nonneg (log (n:ℝ))]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow np]
    have a : log 16 ≤ 4 := by
      rw [show (16:ℝ) = 2^4 by norm_num, log_pow]
      norm_num
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) L), high, deep]
  · rw [← Real.log_le_log_iff np (by positivity), log_pow]
    linarith only [mul_le_mul_of_nonneg_right low lb.le, mul_le_mul_of_nonneg_right long' lp.le, lp]

/-- Explicit room and error for the path model. The only input concerning
the size of the chosen set is that N, its complement, has at least n/5 letters. -/
theorem path_budget (hn : 1 < (n:ℝ)) (hd : 0 < δ) (hd' : δ ≤ 1)
    (big : 10^16 ≤ δ^3*log (n:ℝ)) (deep : 100 ≤ δ*log (n:ℝ))
    (len : L = ⌈δ*log (n:ℝ)/100⌉₊) (long : exp (300/δ) ≤ (b:ℝ))
    (enough : (n:ℝ) ≤ 5*N) {err : ℝ} (loss : err ≤ ((n:ℝ)^4)⁻¹) :
    ∃ e : ℝ, Room (2*L+4) N e ∧ 10^7*((L:ℝ)+1)*e ≤ 1 ∧
      (n:ℝ)^(1-δ/2) * ((L:ℝ)*((L:ℝ)+1)*single N e + ((b:ℝ)^L)⁻¹ + err) ≤
        ((16:ℝ)^L)⁻¹/10^5 := by
  obtain ⟨time, huge, survival, splitCost⟩ := path_scales hn hd hd' big deep len long
  have np := zero_lt_one.trans hn
  have pN : 0 < N := by linarith only [np,enough]
  have lp : 1 ≤ log (n:ℝ) := by linarith only [time, Nat.cast_nonneg (α:=ℝ) L]
  have sqL : ((L:ℝ)+1)^2 ≤ log (n:ℝ)^2 := pow_le_pow_left₀ (by positivity) time _
  have nbig := huge.trans (Real.rpow_le_self_of_one_le hn.le (by linarith only [hd']))
  let e := (10^7*((L:ℝ)+1))⁻¹
  have ep : 0 < e := by unfold e; positivity
  have es : e ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) L])
  refine ⟨e, ⟨ep, es, ?_⟩, (mul_inv_cancel₀ (by positivity : (10:ℝ)^7*((L:ℝ)+1) ≠ 0)).le, ?_⟩
  · unfold e
    rw [le_inv_mul_iff₀ (by positivity)]
    push_cast
    linarith only [enough, nbig, sqL, Nat.cast_nonneg (α:=ℝ) L, sq_nonneg (L:ℝ)]
  have singleCost : single N e * n ≤ 10 := by
    rw [single, div_mul_eq_mul_div, div_le_iff₀ pN]
    linarith only [mul_le_mul_of_nonneg_right es np.le, enough]
  have strings : ((b:ℝ)^L)⁻¹ * n ≤ 1 := by
    rw [inv_mul_le_iff₀ (np.trans_le splitCost), mul_one]
    exact splitCost
  have transfer : err * n ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right loss np.le).trans ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_self_pow₀ hn.le (by decide)
  let H := (L:ℝ)*((L:ℝ)+1)*single N e + ((b:ℝ)^L)⁻¹ + err
  have cost : H*n*10^5 ≤ (n:ℝ)^(δ/4) := by
    refine le_trans ?_ huge
    unfold H
    linarith only [strings, transfer, sqL, Nat.cast_nonneg (α:=ℝ) L, sq_nonneg (L:ℝ),
      mul_le_mul_of_nonneg_left singleCost (by positivity : 0 ≤ (L:ℝ)*((L:ℝ)+1))]
  let M := (n:ℝ)^(1-δ/2)
  let T := (n:ℝ)^(δ/4)
  have collapse : M*T*T = (n:ℝ) := by
    unfold M T
    rw [← Real.rpow_add np, ← Real.rpow_add np, show 1-δ/2+δ/4+δ/4 = (1:ℝ) by ring, rpow_one]
  change M * H ≤ ((16:ℝ)^L)⁻¹/10^5
  rw [le_div_iff₀ (by norm_num), ← one_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ np
  calc
    _ = M*(H*n*10^5)*16^L := by ring
    _ ≤ M*T*T := mul_le_mul (mul_le_mul_of_nonneg_left cost (by unfold M; positivity))
      survival (by positivity) (by unfold M T; positivity)
    _ = _ := by rw [collapse,one_mul]


/-- Arbitrary positive exponents reduce to the common interval (0,1/4].
At the stopping radius the original small-support lemma uses only the
three-letter marginal of the opening law. -/
theorem volume_exit_of_gain (gain : VolumeGain) (δ : ℝ) (hd : 0 < δ) :
    ∃ (b : ℝ) (n₀ : ℕ), VolumeExit δ b n₀ := by
  let d := min δ (1/4)
  have dp : 0 < d := lt_min hd (by norm_num)
  obtain ⟨γ,N,pg,g⟩ := gain d dp (min_le_right _ _)
  obtain ⟨N₀,big⟩ := eventually_large
  refine ⟨22 + Babai.Radius.cost (1+γ) 9, max N N₀, ?_⟩
  intro n hn S gen r hr lev low
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  have h := big n h₂
  have startLow := h.start_low
  have r0 := zero_le_one.trans hr
  have low' : (n:ℝ)^d ≤ volume S r :=
    (Real.rpow_le_rpow_of_exponent_le h.one.le (min_le_left _ _)).trans low
  obtain ⟨i,price,level,bad⟩ := termination h hr dp pg (g n h₁ S) lev low'
  unfold Far at bad
  push Not at bad
  obtain ⟨u,hu,ne,supp⟩ := bad
  have up : 9^i*r ≤ 4*(9^i*r) := by linarith only [show (0:ℝ) ≤ 9^i*r by positivity]
  have three := (level.restrict (by omega : 3 ≤ start n)).radius up
  refine (small_alt_diameter h.size (by positivity) three gen hu ne supp).trans ?_
  rw [Real.rpow_add h.pos, show (n:ℝ)^(22:ℝ) = (n:ℝ)^22 by norm_num]
  have four : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by have := h.size; omega)
  calc
    _ = (n:ℝ)^21 * 4 * (9:ℝ)^i * r := by ring
    _ ≤ (n:ℝ)^21 * n * (n:ℝ)^(Babai.Radius.cost (1+γ) 9) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left four (by positivity)) price (by positivity) (by positivity)) r0
    _ = _ := by rw [← pow_succ]


open Classical Cube

variable {m t q : ℕ} {P : Finset (Fin n)} {h : Finset (Fin n) → A n}

/-- One and the same t-set has many restrictions and admits all the
moved-count and arrow tests used to build the path model. -/
private theorem common_set (μ : Law (ball S r)) (hr : 0 ≤ r) (far : Far S r)
    (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (sm : Smoothing n (start n) t q L)
    (sz : Sizes n t q ε (volume S r))
    (cutT : t = Finish.cut n ε (volume S r))
    (he : 0 < ε) (he1 : ε ≤ 1)
    (scale : 100*log (n:ℝ) ≤ ε^2*volume S r)
    (deep : 100 ≤ ε*log (n:ℝ)) (large : (m:ℝ)+100 ≤ log (n:ℝ))
    (count : 10^6 ≤ (m:ℝ)*ε^2) (pg : (m:ℝ)*γ = ε/10)
    (slow : volume S (9*r) ≤ (1+γ)*volume S r) (h : Finset (Fin n) → A n) :
    ∃ P : Finset (Fin n), P.card = t ∧
      exp ((1-6*ε)*volume S r) ≤ (((ball S r).image (viewAt P)).card:ℝ) ∧
      careful μ h q (2*L) ((n:ℝ)^(20*L))⁻¹ P := by
  have hn := sm.range.large
  have hn' : 1 < n := by omega
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have inv : (n:ℝ)⁻¹ ≤ ε/2 := by
    rw [← one_div, div_le_iff₀ np]
    linarith only [deep, he, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos np) he.le]
  have six : 2*log 6 ≤ ε*log (n:ℝ) := by
    linarith only [deep, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have lg : 100 ≤ log (n:ℝ) := by linarith only [large,Nat.cast_nonneg (α:=ℝ) m]
  have gap : log 2 < (ε/2-(m:ℝ)*γ)*volume S r := by
    rw [pg]
    have sqε := mul_le_of_le_one_right he.le he1
    rw [← sq] at sqε
    linarith only [lg,scale,mul_le_mul_of_nonneg_right sqε (volume_nonneg S r),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have no := false_votes_small hn' he count large six
  have wide := half_restrictions μ hr far hn' he he1 inv sm.size sm.range.ab.le cutT
    (by linarith only [scale,lg]) (sm.choose_accurate law) count no slow sz.top gap
  have bad := few_bad sm.range sm.degree law sm.rate h
  have fourth : (n:ℝ)⁻¹ ≤ 1/4 := by
    rw [← one_div, div_le_iff₀ np]
    linarith only [show (16:ℝ) ≤ n by exact_mod_cast hn]
  let ν := Law.uniform (layer_ready (sm.range.ab.trans sm.range.bn).le)
  let rich := fun P : Finset (Fin n) =>
    exp ((1-6*ε)*volume S r) ≤ (((ball S r).image (viewAt P)).card:ℝ)
  have rare : ν.prob (fun P => ¬rich P) ≤ 1/2 := by
    rw [ν.complement rich]
    change 1/2 ≤ ν.prob rich at wide
    linarith only [wide]
  obtain ⟨P,hP,a,c⟩ := Finish.choose_both ν rare (bad.trans fourth)
  exact ⟨P,layer_mem.mp hP,a,c⟩

/-- Lift each path sample back to one actual word, simultaneously for
every start. The transfer is used only before this choice. -/
private theorem common_words {μ : Law (ball S r)}
    (hr : 0 ≤ r) (sm : Smoothing n (start n) t q L) (hp : P.card = t)
    (fix : Fixers S (2*r) q h)
    (ok : careful μ h q (2*L) ((n:ℝ)^(20*L))⁻¹ P)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (big : 10^16 ≤ δ^3*log (n:ℝ)) (deep : 100 ≤ δ*log (n:ℝ))
    (len : L = ⌈δ*log (n:ℝ)/100⌉₊) (long : exp (300/δ) ≤ (b:ℝ))
    (hb : 10^6 ≤ (b:ℝ)) (a : b+b ≤ n) :
    ∃ Y : Fin (b+b) → A n, (∀ i, Y i ∈ ball S (4*r) ∧ Fixes P (Y i).val) ∧
      ∃ bad : Finset (Fin n), (bad.card:ℝ) ≤ (n:ℝ)/100 ∧
      ∀ x : Fin n, x ∉ P → x ∉ bad → (n:ℝ)^(1-δ/2) ≤
        ((Paths.endpoints (Babai.Alt.singleton x) L (Paths.produce Subtype.val Y)).card:ℝ) := by
  have hn := sm.range.large
  have small := sm.range.ab.trans sm.range.bn
  have space : (n:ℝ) ≤ 5*((n:ℝ)-P.card) := by
    have hs : 5*((t:ℝ)+1) ≤ 4*n := by exact_mod_cast sm.size
    rw [hp]
    linarith only [hs]
  obtain ⟨D,D',ρ,ρ',p,pp,_,model,transfer,get⟩ := conditioned hn sm.pos hr fix
    (above_ready (hp.le.trans sm.range.ab.le) sm.range.bn.le)
    (hp.le.trans_lt small) ok b
  have n1 : 1 < (n:ℝ) := Nat.one_lt_cast.mpr (by omega)
  obtain ⟨e,room,tiny,cost⟩ := path_budget n1 hd hd' big deep len long space
    (pathError_le hn a sm.pos)
  rw [mul_assoc (L:ℝ) ((L:ℝ)+1)] at cost
  have M : 1 ≤ (n:ℝ)^(1-δ/2) := one_le_rpow n1.le (by linarith only [hd'])
  obtain ⟨w,hw,bad,few,many⟩ := many_starts model room transfer hb (by omega)
    le_rfl (by omega) pp M tiny cost
  choose Y short eq keep using fun i => get (w i) (pool_mem.mp hw i)
  have tape : Paths.produce Subtype.val Y = Paths.produce (realTurn h) w := funext eq
  refine ⟨Y,fun i => ⟨short i, keep i⟩, bad, few, ?_⟩
  rw [tape]
  exact many


/-- Use the same constants at every radius. Once the degree is large,
slow growth gives both properties on a single t-set and hence contradicts
the count of restrictions multiplied by pointwise stabilisers. -/
theorem section_seven_gain : VolumeGain := by
  intro δ hd hd4
  have hd1 : δ ≤ 1 := by linarith only [hd4]
  let b := max (10^6 : ℕ) (⌈exp (300/δ)⌉₊ + 1)
  have bb : (10:ℝ)^6 ≤ b := by exact_mod_cast (show 10^6 ≤ b from le_max_left _ _)
  have long : exp (300/δ) ≤ (b:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
  have bp : 0 < (b:ℝ) := (exp_pos _).trans_le long
  let ε : ℝ := δ/(100000*(b:ℝ))
  have ep : 0 < ε := by unfold ε; positivity
  have small : 4*ε ≤ δ := by
    rw [show 4*ε = 4*δ/(100000*(b:ℝ)) by unfold ε; ring, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left bb hd.le, hd]
  have e1 : ε ≤ 1 := by linarith only [small,hd1]
  let m := ⌈(10:ℝ)^6/ε^2⌉₊
  have count : (10:ℝ)^6 ≤ (m:ℝ)*ε^2 :=
    (div_le_iff₀ (by positivity : 0 < ε^2)).mp (Nat.le_ceil _)
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  let γ := ε/(10*(m:ℝ))
  have pg : (m:ℝ)*γ = ε/10 := by unfold γ; field_simp
  have gp : 0 < γ := by unfold γ; positivity
  have ge : γ ≤ ε := by
    have one : (1:ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.cast_pos.mp mp)
    linarith only [pg, ep, mul_le_mul_of_nonneg_right one gp.le]
  obtain ⟨N₀,H₀⟩ := eventually_large
  obtain ⟨N₁,H₁⟩ := eventual_smoothing ep small hd1
  obtain ⟨N₂,H₂⟩ := volume_gain hd hd1
  let threshold := max ((m:ℝ)+100) (max (100/ε) (10^16/δ^3))
  let N := max N₀ (max N₁ (max N₂ (max (b+b) ⌈exp threshold⌉₊)))
  refine ⟨γ,N,gp,?_⟩
  intro n hn S r hr far lev low
  obtain ⟨n₀,h₁⟩ := max_le_iff.mp hn
  obtain ⟨n₁,h₂⟩ := max_le_iff.mp h₁
  obtain ⟨n₂,h₃⟩ := max_le_iff.mp h₂
  obtain ⟨banks,slack⟩ := max_le_iff.mp h₃
  have large := H₀ n n₀
  have d : threshold ≤ log (n:ℝ) :=
    (Real.le_log_iff_exp_le large.pos).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr slack))
  obtain ⟨lg,d'⟩ := max_le_iff.mp d
  obtain ⟨e',high⟩ := max_le_iff.mp d'
  have deep : 100 ≤ ε*log (n:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ ep).mp e'
  have deep' : 100 ≤ δ*log (n:ℝ) :=
    deep.trans (mul_le_mul_of_nonneg_right (by linarith only [ep,small]) large.plus.le)
  have big : 10^16 ≤ δ^3*log (n:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos hd 3)).mp high
  obtain ⟨scale,sz,_,sm⟩ := H₁ n n₁ _ low (far.cap large hr)
  have hp := (rpow_pos_of_pos large.pos _).trans_le low
  have short : (Finish.cut n (ε/2) (volume S r):ℝ)*log (n:ℝ) < volume S r :=
    sz.top.trans_lt (by linarith only [mul_pos ep hp])
  obtain ⟨h,fix⟩ := far.fixing (Nat.cast_pos.mp large.pos) hr short
  obtain ⟨_,μ,law⟩ := lev
  by_contra! slow
  obtain ⟨P,hP,many,ok⟩ := common_set μ hr far law sm sz rfl ep e1 scale deep lg count pg slow h
  obtain ⟨Y,valid,bad,few,orbits⟩ := common_words hr sm hP fix ok hd hd1 big deep' rfl long bb banks
  exact slow.not_gt (H₂ n n₂ S r ε γ b _ P hr far low (Nat.cast_pos.mp bp)
    le_rfl ge hP many Y valid bad few orbits)

/-- Assertion (c) for every fixed positive volume exponent. -/
theorem volume_exit (δ : ℝ) (hd : 0 < δ) : ∃ (b : ℝ) (n₀ : ℕ), VolumeExit δ b n₀ :=
  volume_exit_of_gain section_seven_gain δ hd

#print axioms Babai.Alt.Reading.volume_exit

end Babai.Alt.Reading
end
