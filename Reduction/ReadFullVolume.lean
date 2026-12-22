import Reduction.ReadVolumeExit

/-! Proposition 7.1 and assertion (iii) of the 40-page reading draft.
The constants are chosen before n. The probability of failure in the
choice of P in Lemma 7.4 is bounded by 1/n. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Redraft
open Classical Nest Paths

def bankSize (δ : ℝ) : ℕ := ⌊exp (300/δ)⌋₊ + 1
def voteEps (δ : ℝ) : ℝ := δ/(100000*(bankSize δ:ℝ))
def voteCount (δ : ℝ) : ℕ := ⌈(10:ℝ)^6/(voteEps δ)^2⌉₊
def growthGamma (δ : ℝ) : ℝ := voteEps δ/(10*(voteCount δ:ℝ))

theorem bank_bounds {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    exp (300/δ) < (bankSize δ:ℝ) ∧ (10:ℝ)^6 ≤ bankSize δ := by
  have h : exp (300/δ) < (bankSize δ:ℝ) := by
    rw [bankSize,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨h,le_trans ?_ h.le⟩
  have e : (300:ℝ) ≤ 300/δ := (le_div_iff₀ hd).mpr (by linarith only [hd'])
  have low := Real.pow_div_factorial_le_exp 300 (by norm_num : (0:ℝ) ≤ 300) 3
  norm_num [Nat.factorial] at low
  exact le_trans (by linarith only [low]) (Real.exp_le_exp.mpr e)

section Strict

/- The comparison of scalar powers from ReadPathMoments is local to that
file. We spell out the inequalities needed for its strict version. -/
variable {n a j k m L : ℕ} {P : Finset (Fin n)} {N p e δ M : ℝ}
  {B : Finset (Tape n (a+a))} {ν : Law B} {X : Tuples n 1}
  {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'}

/-- Relative prices for the two powers, by Bernoulli's inequality. -/
private lemma powers (hp : 1/4 ≤ p) (ep : 0 < e) (tiny : 10^7*((L:ℝ)+1)*e ≤ 1) :
    e ≤ p ∧ 99999/100000*p^L ≤ (p-e)^L ∧
    (p+e/2)^(2*L) ≤ 100001/100000*(p^L)^2 := by
  have x := mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) ep.le
  have et : e ≤ 1/10^7 := by linarith only [tiny,x]
  have pp : 0 < p := by linarith
  refine ⟨by linarith,?_,?_⟩
  · have q : 99999/100000 ≤ (1 + -(4*e))^L := by
      apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -(4*e)) _)
      linarith only [tiny,ep]
    refine (mul_le_mul_of_nonneg_right q (pow_nonneg pp.le _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) pp.le)
      (by linarith only [mul_le_mul_of_nonneg_right hp ep.le]) _
  have q : 100000/100001 ≤ (1 + -(2*e))^(2*L) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -(2*e)) _)
    push_cast
    linarith only [tiny,ep]
  have w := mul_le_mul_of_nonneg_right q (pow_nonneg (by positivity : 0 ≤ p+e/2) (2*L))
  rw [← mul_pow] at w
  have z := w.trans (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity))
    (by linarith only [mul_le_mul_of_nonneg_right hp ep.le,sq_nonneg e] :
      (1 + -(2*e))*(p+e/2) ≤ p) (2*L))
  rw [show p^(2*L)=(p^L)^2 by rw [Nat.mul_comm 2 L,pow_mul]] at z
  linarith only [z]

private lemma paid {c d : ℝ} (hp : 1/4 ≤ p) (p1 : p ≤ 1)
    (large : 10^6 ≤ (a:ℝ)) (hm : 1 ≤ M) (ep : 0 < e) (dd : 0 ≤ d) (cc : 0 ≤ c)
    (tiny : 10^7*((L:ℝ)+1)*e ≤ 1)
    (cost : M*(c+((a:ℝ)^L)⁻¹+d) ≤ ((16:ℝ)^L)⁻¹/10^5) :
    e ≤ p ∧ 99998/100000*p^L ≤ (p-e)^L-d ∧
    (p+e/2)^(2*L)/(1-4/(a:ℝ))+c+d ≤ 100005/100000*(p^L)^2 ∧
    M*(c+((a:ℝ)^L)⁻¹+d) ≤ (p^L)^2/10^5 := by
  have pp : 0 < p := by linarith
  have lower : ((16:ℝ)^L)⁻¹ ≤ (p^L)^2 := by
    rw [← inv_pow,← pow_mul,Nat.mul_comm L 2,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hp]) _
  have budget := cost.trans (div_le_div_of_nonneg_right lower (by norm_num))
  have x := (le_mul_of_one_le_left (by positivity : 0 ≤ c+((a:ℝ)^L)⁻¹+d) hm).trans budget
  have z : p^L ≤ 1 := pow_le_one₀ pp.le p1
  have pl := pow_nonneg pp.le L
  have l : 0 ≤ ((a:ℝ)^L)⁻¹ := by positivity
  obtain ⟨pe,lo,hi⟩ := powers hp ep tiny
  refine ⟨pe,by linarith only [lo,x,l,cc,mul_le_mul_of_nonneg_left z pl],?_,budget⟩
  have d4 : 4/(a:ℝ) ≤ 1/100000 := by
    rw [div_le_iff₀ (by linarith : 0 < (a:ℝ))]
    linarith
  have h : (p+e/2)^(2*L)/(1-4/(a:ℝ)) ≤ 100004/100000*(p^L)^2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-4/(a:ℝ))]
    exact hi.trans (by
      linarith only [mul_le_mul_of_nonneg_right d4 (sq_nonneg (p^L)),sq_nonneg (p^L)])
  linarith only [h,x,l]

private lemma simultaneous (ν : Law B) (hn : 1 ≤ n)
    (bound : ∀ x ∉ P, ν.prob (fun Y =>
      ((endpoints (Babai.Alt.singleton x) L Y).card:ℝ) < M) ≤ 1/1000) :
    ∃ Y ∈ B, ∃ bad : Finset (Fin n), (bad.card:ℝ) < (n:ℝ)/100 ∧
      ∀ x : Fin n, x ∉ P → x ∉ bad → M ≤ ((endpoints (Babai.Alt.singleton x) L Y).card:ℝ) := by
  let small (x : Fin n) (Y : Tape n (a+a)) :=
    ((endpoints (Babai.Alt.singleton x) L Y).card:ℝ) < M
  let bad (Y : Tape n (a+a)) := Pᶜ.filter (fun x => small x Y)
  have upper : ν.mean (fun Y => ((bad Y).card:ℝ)) ≤ (n:ℝ)/1000 := by
    unfold bad
    rw [ν.mean_count Pᶜ small]
    have t := sum_le_card_nsmul Pᶜ (fun x => ν.prob (small x)) (1/1000)
      (fun x hx => bound x (mem_compl.mp hx))
    rw [nsmul_eq_mul] at t
    have q : (Pᶜ.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ Pᶜ).trans_eq (Fintype.card_fin n)
    linarith only [t,q]
  have good : ∃ Y ∈ B, ((bad Y).card:ℝ) < (n:ℝ)/100 := by
    by_contra! neg
    have lo := ν.lower (fun Y => ((bad Y).card:ℝ)) ((n:ℝ)/100) (fun Y hY => neg Y hY)
    linarith only [lo,upper,Nat.one_le_cast (α:=ℝ) |>.mpr hn]
  obtain ⟨Y,hY,ok⟩ := good
  exact ⟨Y,hY,bad Y,ok,fun x hx hy => le_of_not_gt (fun e =>
    hy (mem_filter.mpr ⟨mem_compl.mpr hx,e⟩))⟩

/-- One choice works for the vast majority of starts. The explicit prices
control the exposure error and the chances of meeting and transfer. -/
private theorem strict_starts
    (h : Model (tapes κ' V' (a+a)) P N p) (u : Room m N e)
    (t : Transfer κ V κ' V' k (a+a) δ) (ha : 10^6 ≤ (a:ℝ))
    (hn : 1 ≤ n) (cap : 2*L+4 ≤ m) (hk : L+L ≤ k) (hp : 1/4 ≤ p)
    (hm : 1 ≤ M) (tiny : 10^7*((L:ℝ)+1)*e ≤ 1)
    (cost : M*((L:ℝ)*(((L:ℝ)+1)*single N e) + ((a:ℝ)^L)⁻¹ + δ) ≤ ((16:ℝ)^L)⁻¹/10^5) :
    ∃ w ∈ pool F (a+a), ∃ bad : Finset (Fin n), (bad.card:ℝ) < (n:ℝ)/100 ∧
      ∀ x : Fin n, x ∉ P → x ∉ bad →
        M ≤ ((endpoints (Babai.Alt.singleton x) L (produce V w)).card:ℝ) := by
  have a0 : 0 < a := Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [ha])
  have pp : 0 < p := by linarith
  have md : 0 ≤ M := zero_le_one.trans hm
  have dd : 0 ≤ δ := by
    obtain ⟨η,hη,_,bound⟩ := t.cert
    exact le_trans (by positivity) bound
  have cc : 0 ≤ meetingCost L N e := by
    have := u.prob h.pos
    unfold meetingCost
    positivity
  obtain ⟨pe,lo,hi,budget⟩ := paid hp h.one ha hm u.pos dd cc tiny cost
  have good (x : Fin n) (hx : x ∉ P) :
      (tapes κ V (a+a)).prob (fun Y =>
        ((endpoints (Babai.Alt.singleton x) L Y).card:ℝ) < M) ≤ 1/1000 := by
    have off : Disjoint (labels (Babai.Alt.singleton x)) P := by
      apply disjoint_left.mpr
      intro z hz hP
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact hx hP
    obtain ⟨f,g,c⟩ := path_moments h u t a0 (by linarith) hn cap hk hp pe off
    exact small_path_image a0 (pow_pos pp L) md (lo.trans f) (g.trans hi)
      ((mul_le_mul_of_nonneg_left c md).trans budget)
  obtain ⟨Y,hY,bad,few,large⟩ := simultaneous (tapes κ V (a+a)) hn good
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hY
  exact ⟨w,hw,bad,few,large⟩

end Strict

open Finish Cube
variable {n b m t q L : ℕ} {S : Finset (A n)} {δ ε r γ : ℝ}
  {P : Finset (Fin n)} {h : Finset (Fin n) → A n}

/-- A choice of short words with enough endpoints for all but strictly
fewer than one per cent of the starting letters outside P. -/
def HasPaths (S : Finset (A n)) (r δ : ℝ) (b L : ℕ) (P : Finset (Fin n)) : Prop :=
  ∃ Y : Fin (b+b) → A n, (∀ i, Y i ∈ ball S (4*r) ∧ Fixes P (Y i).val) ∧
    ∃ bad : Finset (Fin n), (bad.card:ℝ) < (n:ℝ)/100 ∧
      ∀ x : Fin n, x ∉ P → x ∉ bad → (n:ℝ)^(1-δ/2) ≤
        ((Paths.endpoints (Babai.Alt.singleton x) L (Paths.produce Subtype.val Y)).card:ℝ)

theorem HasPaths.orbits (ok : HasPaths S r δ b L P) :
    ∃ Y : Fin (b+b) → A n, (∀ i, Y i ∈ ball S (4*r) ∧ Fixes P (Y i).val) ∧
      ∃ bad : Finset (Fin n), (bad.card:ℝ) < (n:ℝ)/100 ∧
        ∀ x : Fin n, x ∉ P → x ∉ bad → (n:ℝ)^(1-δ/2) ≤
          ((Blocks.orb (Subgroup.closure (Set.range Y)) x).card:ℝ) := by
  obtain ⟨Y,short,bad,few,many⟩ := ok
  exact ⟨Y,short,bad,few,fun x hx hu =>
    (many x hx hu).trans (Nat.cast_le.mpr (path_orbit_card Y x L))⟩

/-- A uniform bound for the exceptional proportion in Lemma 7.4.
Choose the words after fixing P. -/
theorem paths_exception {μ : Law (ball S r)}
    (hr : 0 ≤ r) (sm : Smoothing n (start n) t q L)
    (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (fix : Fixers S (2*r) q h)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (big : 10^16 ≤ δ^3*log (n:ℝ)) (deep : 100 ≤ δ*log (n:ℝ))
    (len : L = ⌈δ*log (n:ℝ)/100⌉₊) (long : exp (300/δ) ≤ (b:ℝ))
    (hb : 10^6 ≤ (b:ℝ)) (a : b+b ≤ n) :
    (Law.uniform (layer_ready (sm.range.ab.trans sm.range.bn).le)).prob
      (fun P => ¬ HasPaths S r δ b L P) ≤ (n:ℝ)⁻¹ := by
  have check := few_bad sm.range sm.degree law sm.rate h
  refine le_trans (Law.prob_mono _ ?_) check
  intro P hP fail ok
  apply fail
  have hp := layer_mem.mp hP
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
  obtain ⟨w,hw,bad,few,many⟩ := strict_starts model room transfer hb (by omega)
    le_rfl (by omega) pp M tiny cost
  choose Y short eq keep using fun i => get (w i) (pool_mem.mp hw i)
  have tape : Paths.produce Subtype.val Y = Paths.produce (realTurn h) w := funext eq
  refine ⟨Y,fun i => ⟨short i, keep i⟩, bad, few, ?_⟩
  rw [tape]
  exact many


/-- The restriction event alone has probability at least one half. -/
private theorem restrictions (μ : Law (ball S r)) (hr : 0 ≤ r) (far : Far S r)
    (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (sm : Smoothing n (start n) t q L)
    (sz : Sizes n t q ε (volume S r))
    (cutT : t = Finish.cut n ε (volume S r))
    (he : 0 < ε) (he1 : ε ≤ 1)
    (scale : 100*log (n:ℝ) ≤ ε^2*volume S r)
    (deep : 100 ≤ ε*log (n:ℝ)) (large : (m:ℝ)+100 ≤ log (n:ℝ))
    (count : 10^6 ≤ (m:ℝ)*ε^2) (pg : (m:ℝ)*γ = ε/10)
    (slow : volume S (9*r) ≤ (1+γ)*volume S r) :
    1/2 ≤ (Law.uniform (layer_ready (sm.range.ab.trans sm.range.bn).le)).prob
      (fun P => exp ((1-6*ε)*volume S r) ≤ (((ball S r).image (viewAt P)).card:ℝ)) := by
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
  exact half_restrictions μ hr far hn' he he1 inv sm.size sm.range.ab.le cutT
    (by linarith only [scale,lg]) (sm.choose_accurate law) count no slow sz.top gap

private theorem full_of_near (hn : Large n) (hr : 0 ≤ r)
    (lev : Level S r (start n)) (near : ¬Far S r) :
    ball S ((n:ℝ)^22*r) = univ := by
  unfold Far at near
  push Not at near
  obtain ⟨u,hu,ne,supp⟩ := near
  have up : r ≤ 4*r := by linarith only [hr]
  have startLow := hn.start_low
  obtain ⟨_,μ,law⟩ := (lev.restrict (by omega : 3 ≤ start n)).radius up
  have cover := small_subgroup hn.size (hr.trans up) μ law hu ne supp
  have four : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by have := hn.size; omega)
  have cost : (n:ℝ)^21*(4*r) ≤ (n:ℝ)^22*r := by
    rw [← mul_assoc,show (n:ℝ)^22 = (n:ℝ)^21*n by rw [← pow_succ]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left four (by positivity)) hr
  apply eq_univ_of_forall
  intro v
  obtain ⟨x,hx,e⟩ := cover v
  exact (Subtype.ext e : x = v) ▸ ball_mono cost hx

/-- Proposition 7.1 with the specified integer ν and constants ε, m and γ.
The small-support alternative covers the whole alternating group. -/
theorem prop_7_1 (δ : ℝ) (hd : 0 < δ) (lt : δ < 1) :
    0 < growthGamma δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (S : Finset (A n)) (r : ℝ),
    0 ≤ r → Level S r (start n) → (n:ℝ)^δ ≤ volume S r →
      (1+growthGamma δ)*volume S r < volume S (9*r) ∨
        ball S ((n:ℝ)^22*r) = univ := by
  have hd1 := lt.le
  let b := bankSize δ
  have bb : (10:ℝ)^6 ≤ b := (bank_bounds hd hd1).2
  have long : exp (300/δ) ≤ (b:ℝ) := (bank_bounds hd hd1).1.le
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
  refine ⟨gp,N,?_⟩
  intro n hn S r hr lev low
  obtain ⟨n₀,h₁⟩ := max_le_iff.mp hn
  obtain ⟨n₁,h₂⟩ := max_le_iff.mp h₁
  obtain ⟨n₂,h₃⟩ := max_le_iff.mp h₂
  obtain ⟨banks,slack⟩ := max_le_iff.mp h₃
  have large := H₀ n n₀
  by_cases far : Far S r
  case neg => exact Or.inr (full_of_near large hr lev far)
  left
  change (1+γ)*volume S r < volume S (9*r)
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
  have wide := restrictions μ hr far law sm sz rfl ep e1 scale deep lg count pg slow
  have rare := paths_exception hr sm law fix hd hd1 big deep' rfl long bb banks
  have quarter : (n:ℝ)⁻¹ ≤ 1/4 := by
    rw [← one_div, div_le_iff₀ large.pos]
    linarith only [show (10000:ℝ) ≤ n by exact_mod_cast large.size]
  let ρ := Law.uniform (layer_ready (sm.range.ab.trans sm.range.bn).le)
  let rich := fun P : Finset (Fin n) =>
    exp ((1-6*ε)*volume S r) ≤ (((ball S r).image (viewAt P)).card:ℝ)
  have fail : ρ.prob (fun P => ¬rich P) ≤ 1/2 := by
    rw [ρ.complement rich]
    change 1/2 ≤ ρ.prob rich at wide
    linarith only [wide]
  obtain ⟨P,hP,many,Y,valid,bad,few,orbits⟩ :=
    Finish.choose_both ρ fail (rare.trans quarter)
  exact slow.not_gt (H₂ n n₂ S r ε γ b _ P hr far low (Nat.cast_pos.mp bp)
    le_rfl ge (layer_mem.mp hP) many Y valid bad few.le orbits)

/-- Assertion (iii) uses Proposition 7.1 directly at radii r, 9r, ... .
Decreasing δ is needed only when the input exponent is at least one. -/
theorem volume_exit (δ : ℝ) (hd : 0 < δ) :
    ∃ (b : ℝ) (n₀ : ℕ), VolumeExit δ b n₀ := by
  let d := if δ < 1 then δ else 1/2
  have dp : 0 < d := by unfold d; split <;> linarith
  have dl : d < 1 := by unfold d; split <;> linarith
  have ds : d ≤ δ := by unfold d; split <;> linarith
  obtain ⟨gp,N,step⟩ := prop_7_1 d dp dl
  obtain ⟨N₀,big⟩ := eventually_large
  refine ⟨22 + Babai.Radius.cost (1+growthGamma d) 9, max N N₀, ?_⟩
  intro n hn S gen r hr lev low
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  have h := big n h₂
  have small : (n:ℝ)^d ≤ volume S r :=
    (Real.rpow_le_rpow_of_exponent_le h.one.le ds).trans low
  rw [Real.rpow_add h.pos, show (n:ℝ)^(22:ℝ) = (n:ℝ)^22 by norm_num]
  refine Babai.Radius.polynomial (good:=fun x => r ≤ x) (P:=volume S) (r:=id)
    (by norm_num) (by linarith only [gp]) (by positivity) h.pos
    (by linarith only [h.L]) (fun x hx => zero_le_one.trans (hr.trans hx))
    ?_ r le_rfl ((one_le_rpow h.one.le dp.le).trans small)
  intro x hx
  have xp := zero_le_one.trans (hr.trans hx)
  rcases step n h₁ S x xp (lev.radius hx) (small.trans (volume_le (ball_mono hx))) with gain|full
  · refine Or.inr ⟨?_,9*x,hx.trans (by linarith),le_rfl,gain.le⟩
    have cap := (volume_order S x).trans (order_log n)
    linarith only [cap,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h.pos) h.pos.le,
      h.pos, pow_le_pow_right₀ h.one.le (by decide : 2 ≤ 3)]
  · let := simple (n:=n) (by have := h.size; omega)
    refine Or.inl ((Vtlean.FiniteSimple.diam_le_iff gen
      (by positivity : 0 ≤ (n:ℝ)^22*x)).mpr ?_)
    intro g
    rw [full]
    exact mem_univ _

#print axioms Babai.Alt.Reading.Redraft.prop_7_1
#print axioms Babai.Alt.Reading.Redraft.paths_exception
#print axioms Babai.Alt.Reading.Redraft.volume_exit

end Babai.Alt.Reading.Redraft
end

