import AdjustCases

/-!
The volume test at radius n² under separation on the tiny ball.
We keep the step exponent 1.9551 and the coefficient 2.000002 of
AdjustCases. The entropy bound, dyadic comparison and rounding estimates
adapt FineClose, SpeedSplit and SpeedBudget with a smaller allowance.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.LowAtTwo

section
open Equiv Finset GroupDiameter Vtlean.FiniteSimple

variable {n m : ℕ} {S : Finset (A n)} {r ε a b c H : ℝ} {μ : Law (Perm (Fin n))}

private lemma entropy (hn : Room n) : log (n.factorial:ℝ) ≤ (n:ℝ)^(10000000001/10000000000:ℝ) := by
  have pos : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have t := log_le_log pos (Nat.cast_le.mpr (Nat.factorial_le_pow n))
  rw [Nat.cast_pow,log_pow] at t
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have pow := hn.power (by norm_num : (1:ℝ) + 1/10^12 ≤ 10000000001/10000000000)
  rw [rpow_one,mul_comm] at pow
  exact t.trans ((mul_le_mul_of_nonneg_left
    (le_self_pow₀ L (by decide : (10:ℕ) ≠ 0)) hn.pos.le).trans pow)

private lemma fare (hn : Room n) (hm : (m:ℝ) ≤ (n:ℝ)^b) (hH : H ≤ (n:ℝ)^a)
    (p : (a+b)/2+1/10000000000 ≤ c) :
    (m:ℝ)*(2*((n:ℝ)^((a-b)/2))^2)+2*H ≤ (n:ℝ)^((a-b)/2)*(n:ℝ)^c := by
  have np := hn.pos
  have four : 4 ≤ log (n:ℝ)^10 :=
    (show 4 ≤ log (n:ℝ) by linarith only [hn.L]).trans
      (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  have eq : (n:ℝ)^b * ((n:ℝ)^((a-b)/2))^2 = (n:ℝ)^a := by
    rw [sq,← rpow_add np,← rpow_add np,show b+((a-b)/2+(a-b)/2)=a by ring]
  calc
    _ ≤ (n:ℝ)^b*(2*((n:ℝ)^((a-b)/2))^2)+2*(n:ℝ)^a := by gcongr
    _ = 4*(n:ℝ)^a := by linarith only [eq]
    _ ≤ log (n:ℝ)^10 * (n:ℝ)^a := mul_le_mul_of_nonneg_right four (by positivity)
    _ ≤ (n:ℝ)^((a-b)/2+c) := hn.power (by linarith only [p])
    _ = _ := rpow_add np _ _

private theorem cover (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 0 ≤ r)
    (support : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    (u : UniformUpToSign ε (symmetrize μ ^ m)) (small : ε < 1)
    (hm : (m:ℝ) ≤ (n:ℝ)^b) (hb : 10000000001/10000000000 ≤ b)
    (p : (10000000001/10000000000+b)/2+1/10000000000 ≤ c) :
    diam S ≤ (n:ℝ)^c*r := by
  have : IsSimpleGroup (A n) := simple (by have := hn.size; omega)
  have one : μ.ex sgn = 1 := by
    rw [← μ.ex_const 1]
    apply μ.ex_congr_support
    intro g hg
    obtain ⟨v,_,rfl⟩ := support g hg
    exact sgn_of_even v.property
  apply (diam_le_iff gen (by positivity)).mpr
  intro x
  have hit := Walk.even_hit u small (Walk.parity one m) x
  have smallZ : (n:ℝ)^((10000000001/10000000000-b)/2) ≤ 1 :=
    (rpow_le_rpow_of_exponent_le hn.one.le
      (show (10000000001/10000000000-b)/2 ≤ 0 by linarith only [hb])).trans_eq (rpow_zero _)
  obtain ⟨v,hv,e⟩ := Walk.short_word hr support hit
    (rpow_pos_of_pos hn.pos _) smallZ (fare hn hm (entropy hn) p)
  rw [smul_eq_mul,mul_one] at e
  exact (Subtype.ext e : v = x) ▸ hv

end

section
open Finset PowerBase WideRadius WideSplit

private abbrev roundsBound (n : ℕ) := FlatScale.K n (x+1/10000000000)

variable {n : ℕ} {S : Finset (A n)} {c : ℝ}

private theorem splitLaw (hn : Room n) (hc : 0 ≤ c) {b : Law (A n)}
    (s : b.support ⊆ ball S ((n:ℝ)^(c+y))) :
    ∃ ζ : Law (A n), ζ.support ⊆ ball S ((n:ℝ)^c) ∧ PowerBase.Symm ζ ∧
      Controls b ζ (2*(roundsBound n:ℝ)) := by
  have h : 1 ≤ (n:ℝ)^y := one_le_rpow hn.one.le (by norm_num [y])
  obtain ⟨i,hi,lt⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
  let N := ⌊(n:ℝ)^c⌋₊
  have unit : 1 ≤ (n:ℝ)^c := one_le_rpow hn.one.le hc
  have lower : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr (Nat.le_floor (by simpa using unit))
  have upper : (n:ℝ)^c ≤ 2*(N:ℝ) := by
    have bnd : (n:ℝ)^c < (N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [lower,bnd]
  have len : (n:ℝ)^(c+y) ≤ ((2^(i+2) * N : ℕ):ℝ) := by
    push_cast
    rw [rpow_add hn.pos, mul_comm ((n:ℝ)^c), pow_succ _ (i+1), mul_assoc]
    exact mul_le_mul lt.le upper (by positivity) (by positivity)
  obtain ⟨ζ,sζ,sym,cmp⟩ := dyadic (R:=N) (i+2) (s.trans (ball_mono len))
  have nr : (N:ℝ) ≤ (n:ℝ)^c := Nat.floor_le (by positivity)
  refine ⟨ζ,sζ.trans (ball_mono nr),sym,?_⟩
  have fee : 8 ≤ log (n:ℝ)^10 :=
    (show 8 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have room : 8*(n:ℝ)^x ≤ (roundsBound n:ℝ) :=
    (mul_le_mul_of_nonneg_right fee (by positivity)).trans
      ((hn.power (show x + 1/10^12 ≤ x+1/10000000000 by norm_num)).trans (Nat.le_ceil _))
  have cost : (4:ℝ)^(i+2) ≤ 2*(roundsBound n:ℝ) := by
    have q := pow_le_pow_left₀ (by positivity) hi 2
    rw [← pow_mul, mul_comm i, pow_mul, ← rpow_mul_natCast hn.pos.le,
      show y * ((2:ℕ):ℝ) = x by norm_num [x,y], show (2:ℝ)^2 = 4 by norm_num] at q
    rw [pow_add]
    linarith only [q,room]
  intro X _ _ f
  exact (cmp f).trans (mul_le_mul_of_nonneg_right cost (D_nonneg _ _))

end

section
variable {n t H : ℕ} {c x : ℝ}

private lemma ceil_power {j : ℕ} {y : ℝ} (hn : Room n) (hy : 0 ≤ y)
    (hj : j = ⌈(n : ℝ)^y⌉₊) : (j : ℝ) ≤ 2 * (n : ℝ)^y := by
  subst j
  have h := one_le_rpow hn.one.le hy
  exact (Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg n) y)).le.trans
    (by linarith only [h])

private theorem steps (hn : Room n) (lo : 1/100 ≤ x)
    (hH : H = ⌈(n : ℝ)^((898000001/10000000000:ℝ))⌉₊)
    (ht : t = ⌈(n : ℝ)^(x - 1/10000000000)⌉₊)
    (hc : 0 < c) (big : 8 / c ≤ log (n : ℝ)) :
    (⌈(H : ℝ) * t * log (n : ℝ)^3 / c⌉₊ : ℝ) ≤ (n : ℝ)^(x + 898000002/10000000000) := by
  let y := (898000001/10000000000:ℝ) + (x - 1/10000000000)
  let z := (n : ℝ)^y
  have z1 : 1 ≤ z := one_le_rpow hn.one.le (by unfold y; linarith only [lo])
  have zp := zero_lt_one.trans_le z1
  have l1 : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have lp := hn.plus
  have ht' := ceil_power (y := x - 1/10000000000) hn (by linarith only [lo]) ht
  have hH' := ceil_power (y := (898000001/10000000000:ℝ)) hn (by norm_num) hH
  have both : (H : ℝ) * t ≤ 4 * z := by
    apply (mul_le_mul hH' ht' (by positivity) (by positivity)).trans
    unfold z y
    rw [rpow_add hn.pos ((898000001/10000000000:ℝ)) (x - 1/10000000000)]
    exact le_of_eq (by ring)
  have mult : (H : ℝ) * t * log (n : ℝ)^3 / c ≤ log (n : ℝ)^4 * z / 2 := by
    rw [div_le_iff₀ hc]
    have B := (div_le_iff₀ hc).mp big
    linarith only [mul_le_mul_of_nonneg_right both (pow_nonneg lp.le 3),
      mul_le_mul_of_nonneg_right B (mul_nonneg (pow_nonneg lp.le 3) zp.le)]
  have two : 2 ≤ log (n : ℝ)^4 * z :=
    (show 2 ≤ log (n : ℝ) by linarith only [hn.L]).trans
      ((le_self_pow₀ l1 (by decide : 4 ≠ (0 : ℕ))).trans
        (le_mul_of_one_le_right (pow_nonneg lp.le 4) z1))
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  apply le_trans _ (hn.power (show y + 1/10^12 ≤ x + 898000002/10000000000 by unfold y; linarith))
  have scale := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ l1 (by decide : 4 ≤ (10 : ℕ))) zp.le
  change _ ≤ log (n : ℝ)^10 * z
  linarith only [mult, two, scale]

end

section
open Equiv GroupDiameter Diameter250.Fast
variable {n : ℕ}

private def Launch (S : Finset (A n)) : Prop :=
  ∃ (t m : ℕ) (a c d : ℝ) (μ : Law (Perm (Fin n))),
    PastThreshold n t ∧ 1/1000 ≤ a ∧ a*log (n:ℝ) ≤ log (t:ℝ) ∧
    c ≤ 399/100 ∧ 0 ≤ d ∧ (m:ℝ) ≤ (n:ℝ)^d ∧
    2*c + d + 2000002/1000000 * log (1/a) ≤ 89999999996/10000000000 ∧
    (∀ g ∈ μ.support, ∃ v ∈ ball S ((n:ℝ)^c), v.val = g) ∧
    collisions t (symmetrize μ ^ m) ≤ 2

private theorem finish_low : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → Launch S → diam S ≤ (n:ℝ)^(5:ℝ) := by
  obtain ⟨l,_,C,whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,absorb ((10^14+1)*(l:ℝ)) (by norm_num : (0:ℝ)<1/10000000000),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn small big
  intro S gen h
  obtain ⟨t,m,a,c,d,μ,past,ha,hl,hc,hd,hm,pay,supp,coll⟩ := h
  have ready : LowClimb.Ready n t := by
    unfold LowClimb.Ready
    linarith only [hl,mul_le_mul_of_nonneg_right ha hn.plus.le]
  obtain ⟨q,hq,all⟩ := LowClimb.climb hn past ready m
  let η := symmetrize μ ^ q
  have m1 : Mixes η (n/3) := all _ (positiveDefinite_symmetrize _) ⟨past.le,coll⟩
  have u := whole n (by have := hn.size;omega) (List.replicate l η)
    (by intro ν hν;rw [(List.mem_replicate.mp hν).2];exact m1) (by simp)
  rw [List.prod_replicate] at u
  unfold η at u
  rw [←pow_mul] at u
  rw [show (5:ℝ) = (5-c)+c by ring,rpow_add hn.pos]
  apply cover (b:=89999999997/10000000000-2*c) hn gen (rpow_pos_of_pos hn.pos c).le supp u
    ((div_lt_one hn.pos).mpr big) _ (by linarith only [hc]) (by linarith)
  have num := FineFinish.starting_power past (lt_of_lt_of_le (by norm_num) ha) hl hq
  have first : (m:ℝ)+10^14 ≤ (10^14+1)*(n:ℝ)^d := by
    linarith only [hm,one_le_rpow hn.one.le hd]
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right num (Nat.cast_nonneg l)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right first
    (rpow_pos_of_pos hn.pos _).le) (Nat.cast_nonneg l)).trans
  rw [show (10^14+1)*(n:ℝ)^d*(n:ℝ)^(2000002/1000000*log (1/a))*(l:ℝ) =
      (10^14+1)*(l:ℝ)*((n:ℝ)^d*(n:ℝ)^(2000002/1000000*log (1/a))) by ring]
  apply (mul_le_mul_of_nonneg_right small (by positivity)).trans
  rw [← rpow_add hn.pos,← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [pay])

end

section
open PowerBase PowerBudget WideSplit WideEnergy

def Price (u x : ℝ) : Prop :=
  2*u + (x+898000002/10000000000) + 2000002/1000000 * log (1/(x-1/10000000000)) ≤ 89999999996/10000000000

variable {n k K H : ℕ} {x c d : ℝ} {S : Finset (A n)} {ζ τ b : Law (A n)}

private theorem begin_walk (hn : Room n) {u : ℝ} (lo : 1/100 ≤ x) (hi : x ≤ 1)
    (top : u ≤ 2) (pay : Price u x)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hK : 1 ≤ K) (hKH : K ≤ H) (hH : H = ⌈(n:ℝ)^(898000001/10000000000:ℝ)⌉₊)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (big : 8 / cp k (ck c) d ≤ log n)
    (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (sζ : ζ.support ⊆ ball S ((n:ℝ)^u)) (sτ : τ.support ⊆ ball S ((n:ℝ)^u))
    (hb : Controls b ζ (2*(K:ℝ)))
    (pair : Gap τ (Tuples n 2) (1/(128*(H:ℝ))))
    (first : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2) →
      Gap (W₀ b V) (Tuples n k) c)
    (second : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k) →
      Gap (W₁ b V) (Tuples n ⌈(n:ℝ)^(x-1/10000000000)⌉₊) d) :
    Launch S := by
  let t := ⌈(n:ℝ)^(x-1/10000000000)⌉₊
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have fix := fixed hn hK hKH hc hζ hτ hb pair first
  have gap := growing hn hk hkn hK hKH hc hc' hd hζ hτ hb fix second
  have hp := cp_pos hk (ck_pos hc) hd
  have le := fixed_le_one (hK.trans hKH) (one_le_pow₀ L (n := 2))
    (cp_le_one hk (ck_pos hc) (ck_le_one hc') hd')
  have damps := PowerBridge.damps (PowerMix.M_symm hζ hτ)
    (PowerMix.M_pos ζ τ) le gap
  obtain ⟨past, lower⟩ := SpeedBudget.past (a := x-1/10000000000) hn
    (by linarith only [lo]) (by linarith only [hi])
  have count := steps (t := t) hn lo hH rfl hp big
  obtain ⟨ν, support, collision⟩ := PowerFinish.collision (hk.trans hkn) past.le le
    (PowerPrice.M_support sζ sτ) damps (PowerBudget.price hn (hK.trans hKH) t hp)
  exact ⟨t, _, x-1/10000000000, u, x+898000002/10000000000, ν, past, by linarith only [lo],
    lower, by linarith only [top], by linarith only [lo], count, pay, support, collision⟩

end

section
open Finset PowerBase PowerBudget FlatScale WideRadius

theorem by_law {u v : ℝ} (nneg : 0 ≤ u) (top : u ≤ 2)
    (lo : 1/100 ≤ v) (hi : v ≤ 1) (cover : u+y ≤ v+2)
    (pay : Price u v) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {b : Law (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2) →
    b.support ⊆ ball S ((n:ℝ)^(u+y)) →
    (∀ g, b.mass g ≤ exp (-(K n v:ℝ)/10)) → diam S ≤ (n:ℝ)^5 := by
  let cfg : ShortTest.Settings := ⟨v,1/5,by linarith only [lo],by norm_num,by norm_num⟩
  obtain ⟨c,hc,hu,start⟩ := ShortLists.fixed cfg (10^12)
  have second := WeightedScale.lift (η:=9/100000000000) (a:=v-1/10000000000) (x:=v)
    (k:=10^12) (by linarith only [lo]) hi (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  have flat := FinerBalls.by_law
  unfold FlatScale.At at flat
  filter_upwards [eventually_room, eventually_ge_atTop (10^12:ℕ), start, second,
    eventually_log (8 / cp (10^12) (ck c) (1/896)), combine_five, finish_low, flat]
    with n hn large small grow price trivialCase finish ready
  intro S b gen reach sb atom
  by_cases far : NeedsMixing S
  case neg => exact trivialCase gen (fun h => (far h).elim)
  have hK : 20 ≤ K n x := by
    have many : 20 ≤ log (n:ℝ)^10 :=
      (show 20 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    have h := many.trans (hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num [x] : 1/10^12 ≤ x)).trans (Nat.le_ceil _)))
    exact_mod_cast h
  have mono : K n x ≤ roundsBound n :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : x ≤ x+1/10000000000))
  have hH : 1 ≤ roundsBound n := by omega
  by_cases ok : Flat S (K n x)
  · exact ready gen ok
  have htop : (n:ℝ)^u ≤ (n:ℝ)^2 := by
    rw [← Real.rpow_ofNat (n:ℝ) 2]
    exact rpow_le_rpow_of_exponent_le hn.one.le top
  obtain ⟨τ,sτ,hτ,gap⟩ := SpeedPair.gap (by omega) hK htop reach ok
  have pair : Gap τ (Tuples n 2) (1/(128*(roundsBound n:ℝ))) := by
    intro f hf
    have h : 0 < (K n x:ℝ) := by exact_mod_cast (show 0 < K n x by omega)
    exact le_trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mono) (by norm_num)))
      (by unfold Babai.energy; positivity)) (gap f hf)
  obtain ⟨ζ,sζ,hζ,control⟩ := splitLaw hn nneg sb
  have len : (n:ℝ)^(u+y) ≤ (K n v:ℝ)*(n:ℝ)^2 := by
    apply (rpow_le_rpow_of_exponent_le hn.one.le cover).trans
    rw [rpow_add hn.pos, rpow_ofNat]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)
  have supp := sb.trans (ball_mono (S:=S) len)
  have moving := WeightedMove.moving far (by positivity)
    (WeightedSize.radius hn hi) supp
  rw [← Real.rpow_natCast]
  apply finish gen
  refine begin_walk (x:=v) hn lo hi top pay (by norm_num) large
    hH le_rfl (by norm_num [roundsBound,K,WideRadius.x]) hc hu (by norm_num : (0:ℝ) < 1/896) (by norm_num)
    price hζ hτ sζ sτ control pair ?_ ?_
  · intro V mix
    apply small
    refine ⟨fun g => (atom g).trans ?_,?_,mix⟩
    · change _ ≤ exp (-((n:ℝ)^v)/10)
      exact exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (Nat.le_ceil _)) (by norm_num))
    intro g hg h hh ne
    change (1/5:ℝ) * n ≤ _
    linarith only [moving g hg h hh ne]
  intro V mix
  exact grow far supp atom mix

theorem volume_test {u v : ℝ} (nneg : 0 ≤ u) (top : u ≤ 2)
    (lo : 1/100 ≤ v) (hi : v ≤ 1) (cover : u+y ≤ v+2)
    (pay : Price u v) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2) →
    (K n v:ℝ)/10 ≤ volume S ((n:ℝ)^(u+y)) → diam S ≤ (n:ℝ)^5 := by
  filter_upwards [by_law nneg top lo hi cover pay] with n finish
  intro S gen reach big
  apply finish (b:=Core.words S ((n:ℝ)^(u+y))) gen reach
  · exact (support_unifOn (ball S ((n:ℝ)^(u+y))) ⟨1,one_ball _ _⟩).subset
  intro g
  unfold Core.words
  erw [mass_unifOn]
  split
  · have pos : 0 < ((ball S ((n:ℝ)^(u+y))).card:ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
    rw [one_div, ← Real.exp_log pos, ← Real.exp_neg, Real.exp_le_exp]
    unfold volume at big
    linarith only [big]
  exact (exp_pos _).le

end

/-- Bound log z via log(z^25/(2^12 5^33)), for which the argument
lies within 0.0003 of one. -/
theorem cost : Price (19551/10000) (8567806/100000000) := by
  unfold Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(8567806/100000000-1/10000000000))^25/(2^12*5^33))
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow, log_pow, log_pow] at h
  push_cast at h
  linarith only [h, Real.log_two_lt_d9, Real.log_five_lt_d9]

theorem five : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (∀ g ∈ ball S (2*(n:ℝ)^(1/1000:ℝ)), g ≠ 1 →
      ((fixed g).card:ℝ) ≤ (n:ℝ)^(97655/100000:ℝ)) →
    (⌈(n:ℝ)^(8567806/100000000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^2) →
    diam S ≤ (n:ℝ)^5 := by
  have step := volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [WideRadius.y]) cost
  rw [show (19551:ℝ)/10000 + WideRadius.y = 2 by norm_num [WideRadius.y]] at step
  filter_upwards [eventually_room, SpeedCases.transport
    (by norm_num : (0:ℝ) ≤ 97655/100000), step] with n hn get finish
  intro S gen sep big
  rcases le_or_gt (diam S) (n:ℝ) with done|large
  · exact done.trans (le_self_pow₀ hn.one.le (by decide))
  have pair := get gen large sep
  rw [show (2:ℝ)*(97655/100000)+2/1000 = 19551/10000 by norm_num] at pair
  rw [← Real.rpow_ofNat (n:ℝ) 2] at big
  exact finish gen pair big

theorem five835 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    SpeedCases.Separated S (835/1000) →
    (⌈(n:ℝ)^(8567806/100000000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^2) →
    diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room, five] with n hn done
  intro S gen sep big
  apply done gen _ big
  intro g hg ne
  exact (sep g hg ne).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))


end Diameter250.Faster.Independent.LowAtTwo
end
