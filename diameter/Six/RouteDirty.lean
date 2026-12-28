import Six.RouteShortage
import Six.RouteWords
import Six.RouteFreshMom

/-! The probability of two failed groups, tested either on an arbitrary
letter or under the candidate event. See paper.tex 1894–1914, 2380–2391
and 2664–2673. -/
noncomputable section
namespace Six.RouteDirty
open Real Finset Babai.Alt Diameter250 RouteLate RouteSetup RouteWords RouteExitTuple
  RouteFreshMom OrbitExpose
open scoped Classical
attribute [local irreducible] RouteBatch.batch

variable {n h i m : ℕ} {P : _root_.Law (A n)} {w : A n}

def size (n h : ℕ) := ⌈100000*(2:ℝ)^h * log (n:ℝ)⌉₊

def raw (w : A n) (i : ℕ) (x : Fin n) (F : Pair n → Prop) :=
  (weight n).mean (fun s => uniform (fun g => F g ∧ dirty w i s x g))

structure Tests (w : A n) (h : ℕ) : Prop where
  all : ∀ i ≤ h, (∑ x, raw w i x (fun _ => True)) ≤
    (n:ℝ)*((eta n)^2/(4*(log (n:ℝ))^2))
  root : ∀ i < h, ∀ x, raw w i x (OrbitRoots.root w.val i x) ≤
    (eta n*δ n/16) * uniform (OrbitRoots.root w.val i x)

def risk (w : A n) (i : ℕ) (j : A n × A n) (x : Fin n) :=
  (path (conj w j.1) (conj w j.2) i).failure x

lemma room (hn : Room n) (hi : i ≤ h) : 4*2^i ≤ size n h := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  push_cast
  have h1 : (2:ℝ)^i ≤ 2^h := pow_le_pow_right₀ (by norm_num) hi
  linarith only [h1, mul_le_mul_of_nonneg_right hn.long
    (show (0:ℝ) ≤ 2^h by positivity), show (0:ℝ) ≤ 2^h by positivity]

lemma fits (hn : Room n) (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ)) : size n h + 2 ≤ n := by
  have hl := hn.plus
  have hh := hn.power (x := 0.0748) (y := 1) (by norm_num)
  rw [rpow_one] at hh
  have hc : 300000 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have h9 : 300000 ≤ log (n:ℝ)^9 :=
      (show 300000 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    rw [show (10:ℕ) = 9+1 by rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right h9 hl.le
  have h1 := one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 0.0748)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add, Nat.cast_ofNat]
  unfold size
  linarith only [hh, hn.long, Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 100000*(2:ℝ)^h * log (n:ℝ)),
    mul_le_mul_of_nonneg_right ht hl.le, mul_le_mul_of_nonneg_right hc (zero_le_one.trans h1)
    ,mul_le_mul_of_nonneg_left h1 hl.le]

lemma risk_event (P : _root_.Law (A n)) (w : A n) (i : ℕ) (x : Fin n) (F : Pair n → Prop) :
    (RouteConj.law P).mean (fun j => if F (j.1.val,j.2.val) then risk w i j x else 0) =
    (weight n).mean (fun s => mixed (asMean P) (fun g => F g ∧ dirty w i s x g)) := by
  simp only [risk,failure,RouteLaw.Law.mean,mixed,OrbitCount.event]
  simp only [mul_sum]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : F (j.1.val,j.2.val)
  · simp only [h,ite_true,true_and,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases hd : dirty w i s x (j.1.val,j.2.val)
    · simp [hd,RouteConj.law,mul_comm]
    · simp [hd]
  · simp [h]

lemma transferred (hn : Room n) (htn : size n h + 2 ≤ n)
    (mix : (asMean P).Mixes (Tuples n (size n h)) (n:ℝ)⁻¹)
    (w : A n) (hi : i ≤ h) (x : Fin n)
    {F : Pair n → Prop} (hF : Exposed (2*2^i) F) :
    (RouteConj.law P).mean (fun j => if F (j.1.val,j.2.val) then risk w i j x else 0)
      ≤ 4 * raw w i x F := by
  rw [risk_event,raw,← RouteLaw.Law.scale]
  refine (weight n).mono fun s => ?_
  have hD := hF.inter (exposed hn hi w s x)
  have hlen : 2*2^i + (size n h - 2*2^i) ≤ size n h := by have := room hn hi; omega
  have e := (transfer (asMean P) htn mix (hD.mono hlen)).2
  have hi' : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn.one.le
  have hz : 0 ≤ (n:ℝ)⁻¹ := by positivity
  refine e.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hi',hz]) ?_)
  exact sum_nonneg fun j _ => by split <;> positivity

lemma avg (hn : Room n) (htn : size n h + 2 ≤ n)
    (mix : (asMean P).Mixes (Tuples n (size n h)) (n:ℝ)⁻¹)
    (tests : Tests w h) (i : ℕ) (hi : i ≤ h) :
    (RouteConj.law P).mean (fun j => across w loss j i) ≤
      (n:ℝ)*(eta n)^2 / (log (n:ℝ))^2 := by
  have he : Exposed (2*2^i) (fun _ : Pair n => True) :=
    .of_sets ∅ ∅ (by simp) (by simp) (fun _ _ _ _ h => h)
  change (RouteConj.law P).mean (fun j => ∑ x, risk w i j x) ≤ _
  simp only [RouteLaw.Law.mean,mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ x, 4 * raw w i x (fun _ => True)) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    simpa only [ite_true,RouteLaw.Law.mean] using transferred hn htn mix w hi x he
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (tests.all i hi) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    apply le_of_eq
    have := hn.plus
    field_simp

lemma conditional (hn : Room n) (htn : size n h + 2 ≤ n)
    (mix : (asMean P).Mixes (Tuples n (size n h)) (n:ℝ)⁻¹)
    (tests : Tests w h) (hi : i < h) (x : Fin n) :
    (RouteConj.law P).mean (fun j => if x ∈ OrbitFreshPath.Z w.val j i
      then risk w i j x else 0) ≤ eta n*δ n *
    (RouteConj.law P).mean (fun j => if x ∈ OrbitFreshPath.Z w.val j i
      then 1 else 0) := by
  let F := OrbitRoots.root w.val i x
  have hF : Exposed (2*2^i) F := OrbitFreshPath.exposed _ _ _ le_rfl
  have hFT := hF.mono (show 2*2^i ≤ size n h by have := room hn hi.le; omega)
  have lo := (transfer (asMean P) htn mix hFT).1
  have hc : (n:ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (Nat.ofNat_le_cast.mpr (by have := hn.size; omega))
  have ha : 1/4 * uniform F ≤ mixed (asMean P) F := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) lo
    · nlinarith only [hc]
    · exact sum_nonneg fun j _ => by split <;> positivity
  have hZ (j : A n × A n) : x ∈ OrbitFreshPath.Z w.val j i ↔ F (j.1.val,j.2.val) :=
    mem_filter.trans (and_iff_right (mem_univ _))
  have he : (RouteConj.law P).mean (fun j => if x ∈ OrbitFreshPath.Z w.val j i then 1 else 0) =
      mixed (asMean P) F := by
    unfold RouteLaw.Law.mean mixed OrbitCount.event
    refine sum_congr rfl fun j _ => ?_
    simp only [hZ,RouteConj.law]
    by_cases hj : F (j.1.val,j.2.val) <;> simp [hj]
  rw [he]
  simp only [hZ]
  refine (transferred hn htn mix w hi.le x hF).trans ?_
  have he' : 0 ≤ eta n*δ n := mul_nonneg
    (rpow_pos_of_pos hn.pos _).le (margin hn).pos
  apply (mul_le_mul_of_nonneg_left (tests.root i hi x) (by norm_num : (0:ℝ) ≤ 4)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ha he')

lemma supply (hn : Room n) (htn : size n h + 2 ≤ n)
    (mix : (asMean P).Mixes (Tuples n (size n h)) (n:ℝ)⁻¹)
    (hm : start n ≤ m) (hf : (m:ℝ) ≤ (NestSquare.fixed w.val)^2/(3*n))
    (t : RouteFreshMom.Tests w h) (tests : Tests w h) (i : ℕ) (hi : i < h) :
    (RouteConj.law P).mean (fun j => across w (scant m h) j i) ≤
      1 / (log (n:ℝ))^2 := by
  have hn' := hn.pos
  let M := NestSquare.fixed w.val ^ 2 / n
  have hm' : 3*(m:ℝ) ≤ M := by
    unfold M
    rw [le_div_iff₀ hn']
    linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 3*n)).mp hf]
  have hp : 0 < M := by
    have hm0 : 0 < m := by have := hn.start_low; omega
    exact lt_of_lt_of_le (by positivity) hm'
  have hd := (margin hn).pos
  obtain ⟨⟨h1,h2⟩,h3⟩ := moments hn htn mix hm hf t (fun _ hj => room hn hj.le) i hi
  have nonneg (j : A n × A n) (x : Fin n) : 0 ≤ risk w i j x :=
    RouteGiven.low hn _ _ i x
  have valid (j : A n × A n) (x : Fin n)
      (hx : x ∈ OrbitFreshPath.Z w.val j i) (hg : risk w i j x ≤ eta n) :
      x ∈ fresh (conj w j.1) (conj w j.2) i := by
    have hh := OrbitFreshPath.valid w.val j i x hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,?_⟩
    exact ((NestChain.mem_fresh_iff _ _ i x).mpr hh).1
  have a := RouteShortage.shortage (RouteConj.law P) _ _
    (risk w i) hm' (show 0 < eta n from rpow_pos_of_pos hn.pos _) hp hd
    nonneg valid h1 h2 h3 (conditional hn htn mix tests hi)
  simp only [across,scant,hi,true_and]
  apply a.trans
  have := hn.plus
  unfold δ
  field_simp
  exact le_rfl

end Six.RouteDirty
