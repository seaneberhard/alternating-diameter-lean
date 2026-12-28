import Six.MomentMask
import Six.PromoPins

/-!
# The product mask under a rare prescription

Paper lines 1506–1515. Both factors have a nearly uniform law on the
queried tuples. We bound the two displacement costs before conditioning,
so the proof works directly with the original product measure.
-/

noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open Six.Training Six.RouteExitKernel.RandomPrefix Six.WalkStabiliser
open Six.MomentMask Six.TraceFinal
open Babai (bit bit_pos bit_yes bit_no)
open scoped Classical
namespace Six.MomentRare
variable {n d k i N : ℕ} {x : OnAlt.Vector n d} {ord : WalkState.Ordinary (A n)}
  {μ ν : Law (A n)} {r b c s p out R S : ℝ}

private lemma scalar {a b R S : ℝ} (hr : 0 < R) (hs : 0 < S) (h : R+S < a+b) :
    R*S*(R+S) ≤ S*a^2 + R*b^2 := by
  refine (mul_le_mul_iff_right₀ (add_pos hr hs)).mp ?_
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_pos hr hs).le h.le 2)
    (mul_pos hr hs).le
  linarith only [t,sq_nonneg (S*a - R*b)]

private lemma point {g h : A n} (hr : 0 < R) (hs : 0 < S)
    (hg : ord.L g ≤ ord.R*R^2) (hh : ord.L h ≤ ord.R*S^2) (P : Prop) :
    R*S*(R+S)*bit P ≤
      R*S*(R+S)*bit (P ∧ g*h ∈ ball (WalkState.metric x ord) (R+S)) +
      (S * (D x g ^ 2 * bit P) + R * (D x h ^ 2 * bit P)) := by
  by_cases hit : P
  · rw [bit_yes hit]
    by_cases ok : g*h ∈ ball (WalkState.metric x ord) (R+S)
    · rw [bit_yes (And.intro hit ok)]
      exact le_add_of_nonneg_right (by positivity)
    have far : R+S < D x (g*h) := by
      by_contra! bound
      apply ok
      apply (mem_ball _).mpr
      change max (D x (g*h)) (√(ord.L (g*h)/ord.R)) ≤ _
      refine max_le bound (sqrt_le_iff.mpr ⟨(add_pos hr hs).le,?_⟩)
      rw [div_le_iff₀ ord.pos]
      refine (ord.sub _ _).trans ((add_le_add hg hh).trans ?_)
      linarith only [mul_nonneg ord.pos.le (mul_pos hr hs).le]
    rw [bit_no (fun t => ok t.2),mul_zero,zero_add,mul_one,mul_one,mul_one]
    exact scalar hr hs (far.trans_le (D_mul x g h))
  rw [bit_no hit,bit_no (fun t => hit t.1)]
  simp

private lemma one_side {G H : Type} {B : Finset G} {C : Finset H}
    (U : Babai.Law B) (V : Babai.Law C) (f : G → ℝ) (P : G → H → Prop)
    {a b : ℝ} (ha : U.mean (fun g => f g ^ 2) ≤ a) (hb : 0 ≤ b)
    (lim : ∀ g, V.prob (P g) ≤ b) :
    U.mean (fun g => V.mean (fun h => f g ^ 2 * bit (P g h))) ≤ a*b := by
  simp_rw [V.scale]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  rw [← U.times]
  exact U.mono fun g _ => mul_le_mul_of_nonneg_left (lim g) (sq_nonneg _)

private lemma combine {G H : Type} {B : Finset G} {C : Finset H}
    (U : Babai.Law B) (V : Babai.Law C) (f : G → ℝ) (g : H → ℝ)
    (P Q : G → H → Prop) (hr : 0 < R) (hs : 0 < S)
    (test : ∀ u ∈ B, ∀ v ∈ C,
      R*S*(R+S)*bit (P u v) ≤ R*S*(R+S)*bit (Q u v) +
        (S * (f u ^ 2 * bit (P u v)) + R * (g v ^ 2 * bit (P u v))))
    (a : ℝ) (ha : 0 ≤ a)
    (cu : U.mean (fun u => f u ^ 2) ≤ (0.999*R)^2)
    (cv : V.mean (fun v => g v ^ 2) ≤ (0.999*S)^2)
    (lu : ∀ v, U.prob (fun u => P u v) ≤ 1.0001*a)
    (lv : ∀ u, V.prob (P u) ≤ 1.0001*a)
    (lo : 0.9999*a ≤ U.mean (fun u => V.prob (P u))) :
    0.001 * U.mean (fun u => V.prob (P u)) ≤ U.mean (fun u => V.prob (Q u)) := by
  let M := R*S*(R+S)
  have mp : 0 < M := by unfold M; positivity
  have ca := one_side U V f P cu (by positivity) lv
  simp only [V.scale] at ca
  have cb := one_side V U g (fun v u => P u v) cv (by positivity) lu
  rw [V.swap U (fun v u => g v ^ 2 * bit (P u v))] at cb
  have bound := U.mono (fun u hu => V.mono (fun v hv => test u hu v hv))
  simp only [V.mean_add,V.scale,U.mean_add,U.scale] at bound
  have t := bound.trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left ca hs.le) (mul_le_mul_of_nonneg_left cb hr.le)))
  refine (mul_le_mul_iff_right₀ mp).mp ?_
  unfold M
  unfold Babai.Law.prob at lo ⊢
  linarith only [t,mul_le_mul_of_nonneg_left lo mp.le,
    mul_nonneg mp.le ha]



private theorem conditioned {u v : ℕ} {ε : ℝ}
    (hr : 0 < R) (hs : 0 < S) (he : ε ≤ 0.0001)
    (orig : Accurate x ord S v μ) (prev : Accurate x ord R u ν)
    (mix : (asMean μ).Mixes (Tuples n i) ε)
    (earlier : (asMean ν).Mixes (Tuples n i) ε) :
    PromoPins.Condition (asMean (ν*μ)) i
      (fun y => y ∈ ball (WalkState.metric x ord) (R+S)) := by
  intro Y T
  let a := (Fintype.card (Tuples n i):ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  let P (g h : A n) := (g*h) • T = Y
  let Q (g h : A n) := P g h ∧ g*h ∈ ball (WalkState.metric x ord) (R+S)
  have lo : 0.9999*a ≤ (asMean (ν*μ)).prob (fun y => y • T = Y) := by
    have low := (abs_le.mp (mix_point (MomentMask.product earlier μ) T Y)).1
    unfold a at *
    linarith! only [low,mul_le_mul_of_nonneg_right he ha]
  have high {B : Finset (A n)} {η : Babai.Law B} (t : η.Mixes (Tuples n i) ε)
      (T Y : Tuples n i) : η.prob (fun y => y • T = Y) ≤ 1.0001*a := by
    have p := (abs_le.mp (mix_point t T Y)).2
    unfold a at *
    linarith! only [p,mul_le_mul_of_nonneg_right he ha]
  refine combine (asMean ν) (asMean μ) (D x) (D x) P Q hr hs ?_ a ha ?_ ?_ ?_ ?_ lo
  · intro g hg h hh
    exact point (x:=x) hr hs (prev.2.1 _ (Law.mem_support.mp hg))
      (orig.2.1 _ (Law.mem_support.mp hh)) _
  · exact (RouteExitEnergy.energy_expectation x ν).symm.trans_le prev.2.2.1
  · exact (RouteExitEnergy.energy_expectation x μ).symm.trans_le orig.2.2.1
  · intro h
    refine le_trans (le_of_eq ?_) (high earlier (h • T) Y)
    exact (asMean ν).congr fun g _ => congrArg bit (propext (by
      unfold P
      exact iff_of_eq (congrArg (· = Y) (mul_smul g h T))))
  · intro g
    refine le_trans (le_of_eq ?_) (high mix T (g⁻¹ • Y))
    exact (asMean μ).congr fun h _ => congrArg bit (propext (by
      unfold P
      exact (iff_of_eq (congrArg (· = Y) (mul_smul g h T))).trans eq_inv_smul_iff.symm))

theorem condition (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (hr : 1 ≤ r) (row : CostTrainRow.Valid b c s p out N) (ip : i = ⌊p*k⌋₊)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν) :
    PromoPins.Condition (mask p μ ν) i
      (fun y => y ∈ ball (WalkState.metric x ord) ((radius p s+1)*r)) := by
  have bk := MomentPayment.big hn hk
  have cap := (MomentPayment.room hn small).1
  have eps : MomentCheapRow.eps n k ≤ 0.0001 := by
    have lb : (200000:ℝ) ≤ k := by exact_mod_cast bk
    have n' : (10000:ℝ) ≤ n := by exact_mod_cast (show 10000 ≤ n by omega)
    refine (rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [lb] : -0.105*(k:ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one,show (0.0001:ℝ) = (10000:ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) n'
  have ik := (bounds row ip).1
  have mix := marginal orig.2.2.2 (by omega) ik
  have earlier := marginal (prior_mixes hn hk small row ip orig prev) (by omega)
    (show i ≤ 2*i by omega)
  have rp := zero_lt_one.trans_le hr
  have sp : 0 < radius p s := by
    unfold radius
    split
    · norm_num
    exact row.s_pos
  have acc : ∃ u, Accurate x ord (radius p s*r) u (prior p μ ν) := by
    by_cases hp : p = 0.5
    · rw [show radius p s = 1 from ite_eq_left hp,one_mul,
        show prior p μ ν = μ from ite_eq_left hp]
      exact ⟨_,orig⟩
    rw [show radius p s = s from ite_eq_right hp,show prior p μ ν = ν from ite_eq_right hp]
    exact ⟨_,prev⟩
  obtain ⟨u,acc⟩ := acc
  rw [add_mul,one_mul]
  exact conditioned (mul_pos sp rp) rp eps orig acc mix earlier

#print axioms condition
end Six.MomentRare
end
