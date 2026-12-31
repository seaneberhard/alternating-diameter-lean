import Formation.Step44
import Refine.SharedHeader

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/WalkTrain.lean -/
/-! Growth of each nonempty list of tuple images in a period class of
the large-order word. No distinctness assumption on the input letters
is needed. Paper.tex 1460–1498, 2193–2231 and 3102–3110. -/
noncomputable section
namespace Six.WalkTrain
open Real Finset Babai.Alt Diameter250 GroupDiameter OnAlt WalkState

variable {n k t : ℕ} {V : Law (A n)} {u : A n} {S : Finset (A n)}
  {z : OnAlt.Vector n k} {q : CostSaving.State} {v : CostTrain.Column}
  {row : CostTrainRow.Row}

theorem growth (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : TrainingSeed S V u z) (cap : PowerCap u)
    (good : Training.Good z (ordinary hn gen) q)
    (free : ¬ Training.Fixed z (ordinary hn gen) q.r)
    (selected : CostTrain.Selected n q v) (paid : CostTrain.Valid v row)
    (access : WalkTrainGrowth.ReadyFor z (ordinary hn gen) u q v)
    (d : ℕ) (hd : (CyclePredict.colour u.val d).Nonempty) (x : Fin t → Fin n)
    (hne : (Training.peak (CyclePredict.colour u.val d)
      (WalkBuild.ball z (ordinary hn gen) q.r) x).Nonempty) :
    ∃ g : TrainingTelescope.Growth row.N 10 20 q.U
      (log ((Training.peak (CyclePredict.colour u.val d)
        (WalkBuild.ball z (ordinary hn gen) q.r) x).card:ℝ)),
      g.A+g.B ≤ 0.000002*q.U ∧
      (CostTrain.Rapid v → (v.rounds:ℝ)*(log ((Training.peak (CyclePredict.colour u.val d)
        (WalkBuild.ball z (ordinary hn gen) q.r) x).card:ℝ)-0.000012*q.U) ≤
        Training.E z (ordinary hn gen) (CostTrain.largeRadius v * q.r) - q.U) ∧
      ∀ i, g.E i = Training.E z (ordinary hn gen) ((4.86*1.434^i-2.445)*q.r) := by
  obtain ⟨lo,top⟩ := WalkTrainPower.delta hn selected
  obtain ⟨a,b,m,prep⟩ := WalkTrainSource.filtered hn seed cap lo top
  obtain ⟨y,hy⟩ := hd
  have he : period u y = d := (WalkTrainImage.period_eq u y).symm.trans
    (CyclePredict.mem_colour.mp hy)
  have hd0 : 0 < d := (period_pos u y).trans_eq he
  have hd' : d ≤ ⌊(n:ℝ)^((v.delta:ℝ)/100)⌋₊ := by
    rw [← he]
    exact (Nat.cast_le (α := ℝ)).mp ((WalkTrainImage.period_cap hn seed cap y).trans
      ((Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans lo))
  rw [Training.peak,WalkBuild.ball,WalkTrainImage.image] at hne ⊢
  refine WalkTrainGrowth.train hn gen seed cap good (WalkTrainLower.lower hn good) free paid access.1
    (WalkTrainPower.big hn selected) access.2
    prep hd0 hd' x (filter_subset _ _) hne ?_
  exact fun y hy => WalkTrainImage.fixes u d y (mem_filter.mp hy).2

end Six.WalkTrain
#print axioms Six.WalkTrain.growth
end
end

section
/- Six/MomentMask.lean -/
/-!
# The actual unrestricted mask for a training row

Paper lines 1504–1515 and 3102–3151. When p=1/2 the first draw also
uses the original law. The second draw is always from the original law.
-/

noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open Six.Training Six.RouteExitKernel.RandomPrefix
open Six.MomentCheapRow (eps)
open scoped Classical
namespace Six.MomentMask
variable {n d k i N : ℕ} {x : OnAlt.Vector n d} {ord : WalkState.Ordinary (A n)}
  {μ ν : Law (A n)} {r b c s p out : ℝ}

def prior (p : ℝ) (μ ν : Law (A n)) := if p = 0.5 then μ else ν
def mask (p : ℝ) (μ ν : Law (A n)) := asMean ((prior p μ ν)^2)
def radius (p s : ℝ) := if p = 0.5 then 1 else 2*s-1

theorem product {ε : ℝ} (mix : (asMean ν).Mixes (Tuples n i) ε) (μ : Law (A n)) :
    (asMean (ν*μ)).Mixes (Tuples n i) ε := by
  intro f hf a
  let g (y : A n) := (asMean ν).mean (fun u => f (u • (y • a)))
  have eq : (asMean (ν*μ)).mean (fun v => f (v • a)) = (asMean μ).mean g := by
    exact congrFun (AmplifyPower.act_mul ν μ f) a
  have up (y : A n) : g y ≤ ε * Babai.unif f + Babai.unif f :=
    sub_le_iff_le_add.mp (abs_le.mp (mix f hf (y • a))).2
  have lo (y : A n) : -(ε * Babai.unif f) + Babai.unif f ≤ g y :=
    le_sub_iff_add_le.mp (abs_le.mp (mix f hf (y • a))).1
  refine le_trans (le_of_eq (congrArg (fun y => |y - Babai.unif f|) eq)) ?_
  rw [abs_le,sub_le_iff_le_add,le_sub_iff_add_le]
  exact ⟨(asMean μ).lower _ _ (fun y _ => lo y),(asMean μ).cap _ _ (fun y _ => up y)⟩

theorem bounds (row : CostTrainRow.Valid b c s p out N) (ip : i = ⌊p*k⌋₊) :
    i ≤ k ∧ 2*i ≤ ⌊b*k⌋₊ ∧ k ≤ ⌊b*k⌋₊ ∧ ⌊b*k⌋₊ ≤ 2*k := by
  have pp : 0 ≤ p := by linarith only [row.p_low]
  have pb : 0 ≤ b := by linarith only [row.two_p_le,pp]
  have ik : (i:ℝ) ≤ p*k := by rw [ip]; exact Nat.floor_le (by positivity)
  have kp := Nat.cast_nonneg (α:=ℝ) k
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp ?_,Nat.le_floor ?_,Nat.le_floor ?_,
    Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  · exact ik.trans (mul_le_of_le_one_left kp
      (by linarith only [row.p_high,row.b_hi]))
  · push_cast
    linarith only [ik,mul_le_mul_of_nonneg_right row.two_p_le kp]
  · exact le_mul_of_one_le_left kp (by linarith only [row.p_low,row.two_p_le])
  · push_cast
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right
      (by linarith only [row.p_high,row.b_hi]) kp)

theorem prior_mixes (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (row : CostTrainRow.Valid b c s p out N) (ip : i = ⌊p*k⌋₊)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν) :
    (asMean ((prior p μ ν)^2)).Mixes (Tuples n (2*i)) (eps n (CostTrainRow.input c k)) := by
  obtain ⟨_,two,low,hi⟩ := bounds row ip
  have bk := MomentPayment.big hn hk
  have room := (MomentPayment.room hn small).1
  by_cases he : p = 0.5
  · rw [show prior p μ ν = μ from ite_eq_left he]
    have ik : (i:ℝ) ≤ p*k := by rw [ip,he]; exact Nat.floor_le (by positivity)
    rw [CostTrainRow.input,row.prior_half he,one_mul,Nat.floor_natCast]
    exact marginal orig.2.2.2.top (by omega)
      (by exact_mod_cast (show 2*(i:ℝ) ≤ k by rw [he] at ik; linarith only [ik]))
  rw [show prior p μ ν = ν from ite_eq_right he]
  refine (marginal prev.2.2.2.top (by omega) two).weaken ?_
  exact rpow_le_rpow_of_exponent_le hn.one.le
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (row.input_bounds k).2.1) (by norm_num))

theorem mixes (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (row : CostTrainRow.Valid b c s p out N) (ip : i = ⌊p*k⌋₊)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν) :
    (mask p μ ν).Mixes (Tuples n (2*i)) (eps n (CostTrainRow.input c k)) :=
  prior_mixes hn hk small row ip orig prev

#print axioms mixes
end Six.MomentMask
end
end

section
/- Six/MomentState.lean -/
/-!
# Reduction of the training step to the masked reports

For the true short-word ball, the fixed-point alternative gives separation.
Its volume also absorbs one dummy record. The two input laws yield the
needed accuracy on every new harmonic layer. See paper lines 1504–1515,
1584–1592, 3102–3151 and 3230.
-/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open Six.Training Six.RouteExitKernel.RandomPrefix Six.CostSaving Six.WalkStabiliser
open Six.MomentMask (mask)
open scoped Classical
namespace Six.MomentState

variable {n d k N : ℕ} {x : OnAlt.Vector n d} {ord : WalkState.Ordinary (A n)}
  {μ ν : Law (A n)} {r b c s p out : ℝ}

theorem separation (hr : 1 ≤ r) (free : ¬ Fixed x ord r) :
    ∀ y ∈ ball (WalkState.metric x ord) r, ∀ y' ∈ ball (WalkState.metric x ord) r,
      y ≠ y' → (MomentGram.fixed (y'.val⁻¹ * y.val):ℝ) ≤ (n:ℝ)^(0.545:ℝ) := by
  intro y hy y' hy' diff
  let m := WalkState.metric x ord
  have inv : len m y'⁻¹ = len m y' := TraceQuotients.ell_inv _ _ _ m.inv _
  have reach : y'⁻¹*y ∈ ball m (M₀*r) := by
    rw [mem_ball]
    refine (len_mul m (inv.trans_le ((mem_ball m).mp hy')) ((mem_ball m).mp hy)).trans ?_
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [M₀]) (zero_le_one.trans hr)
  have eq : MomentGram.fixed (y'.val⁻¹ * y.val) = (fixed (y'⁻¹*y)).card := by
    rw [MomentGram.fixed,Fintype.card_subtype]
    congr 1
    ext
    simp only [mem_filter,mem_univ,true_and,mem_fixed]
    rfl
  rw [eq]
  exact le_of_not_gt fun h => free ⟨_,reach,fun he => diff (inv_mul_eq_one.mp he).symm,h.le⟩

theorem card (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (hr : 1 ≤ r) (orig : Accurate x ord r k μ) :
    (n:ℝ)^((k:ℝ)/2) ≤ ((ball (WalkState.metric x ord) r).card:ℝ) := by
  let W := ball (WalkState.metric x ord) r
  obtain ⟨space,cap,huge⟩ := MomentPayment.room hn small
  have bk := MomentPayment.big hn hk
  have fit : k ≤ n := by omega
  obtain ⟨sym,short,energy,mix⟩ := orig
  have hmass : 0.001 ≤ ∑ g ∈ W, μ.mass g :=
    (PromotionVolume.ball_mass hr μ short energy).trans_eq (μ.pr_mem W)
  have hcard := Column.population hn fit hmass sym mix
  have size : MomentWideArrow.Scale n 0 k :=
    ⟨by omega,huge,by simp; positivity,by linarith only [cap,Nat.cast_nonneg (α:=ℝ) k]⟩
  have sl : (n:ℝ)^k / 2 ≤ (n.descFactorial k:ℝ) := by
    simpa [slots] using MomentWideArrow.slot_bound size (show k ≤ 4*k by omega)
  have large : 4000000*(n:ℝ)^((k:ℝ)/2) ≤ (n:ℝ)^k := by
    rw [← rpow_natCast (n:ℝ) k]
    have a : 4000000 ≤ log (n:ℝ)^10 :=
      (by norm_num [MomentTraining.C₁] : 4000000 ≤ MomentTraining.C₁).trans (MomentPayment.log_big hn)
    refine (mul_le_mul_of_nonneg_right a (by positivity)).trans (hn.power ?_)
    linarith only [show 200000 ≤ (k:ℝ) by exact_mod_cast bk]
  change _ ≤ (W.card:ℝ)
  linarith only [large,sl,hcard]


/-- The remaining finite objects at a single row. The peak set can
depend on the tested layer, and mask probabilities are unrestricted. -/
def Reports (W : Finset (A n)) (μ ν : Law (A n)) (k : ℕ) (c p out : ℝ) : Prop :=
  ∀ l : ℕ, k < l → l ≤ ⌊c*k⌋₊ →
    let i := ⌊p*k⌋₊
    let q := ⌈CostTrainRow.z c p*k⌉₊
    ∃ F : Finset (Fin n), (n:ℝ)^(499999/1000000:ℝ) ≤ F.card ∧
      MomentPayment.tests W F (mask p μ ν) i (l-i-q) k c p out

theorem layers (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (hr : 1 ≤ r) (free : ¬ Fixed x ord r)
    (row : CostTrainRow.Valid b c s p out N)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν)
    (hb : (ball (WalkState.metric x ord) r).Nonempty)
    (data : Reports (ball (WalkState.metric x ord) r) μ ν k c p out) :
    Layers (drive c μ ν) hb k (CostTrainRow.input c k) ⌊c*k⌋₊ (CostTrainRow.gamma c out) := by
  intro l lo up
  have old := lt_of_le_of_lt (row.input_bounds k).1 lo
  obtain ⟨F,many,tests⟩ := data l old up
  exact MomentPayment.layer hn hk small row F many (asMean (drive c μ ν)) (mask p μ ν)
    (Column.input (driving row orig prev).1 (driving row orig prev).2.2.2)
    (MomentMask.mixes hn hk small row rfl orig prev) hb (fun _ _ _ _ => mem_univ _)
    (separation hr free) (card hn hk small hr orig) old up rfl rfl rfl tests

/-- The reports for the tested rows, in the precise state and growth
alternative of Training.Estimates. -/
def Batches (P : State → CostTrain.Column → Prop) (x : OnAlt.Vector n d) (ord : WalkState.Ordinary (A n)) : Prop :=
  ∀ q : State, Good x ord q → q.U < (n:ℝ)^(0.0241:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed x ord q.r →
    ∀ v, CostTrain.Selected n q v → P q v → ¬ Gain x ord q v →
    ∀ b ∈ CostTrain.tests v, CostTrain.Valid v b →
    ∀ t : ℕ, q.k = (t:ℝ) → start n ≤ t →
    ∀ ν, Accurate x ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ ν →
    ∀ μ, Accurate x ord q.r t μ →
      Reports (ball (WalkState.metric x ord) q.r) μ ν t (b.c/1000) (b.p/10000) (b.out/100)

theorem estimates (hn : Room n) {P : State → CostTrain.Column → Prop} (data : Batches P x ord) : Estimates P x ord := by
  intro q good small ku rad free v sel access ng b hb valid t ht hlow ν prev μ orig hw
  have cap : (t:ℝ) ≤ (n:ℝ)^(0.0241:ℝ) := ht ▸ ku.trans small.le
  exact layers hn hlow cap good.size free valid.row orig prev hw
    (data q good small ku rad free v sel access ng b hb valid t ht hlow ν prev μ orig)

#print axioms layers
#print axioms estimates
end Six.MomentState
end
end

section
/- Six/MomentRare.lean -/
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

theorem condition (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (hr : 1 ≤ r) (row : CostTrainRow.Valid b c s p out N) (ip : i = ⌊p*k⌋₊)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν) :
    PromoPins.Condition (mask p μ ν) i
      (fun y => y ∈ ball (WalkState.metric x ord) ((radius p s+1)*r)) := by
  have bk := MomentPayment.big hn hk
  have cap := (MomentPayment.room hn small).1
  have eps : (n:ℝ)^(-0.05*(k:ℝ)) ≤ 0.0001 := by
    have lb : (200000:ℝ) ≤ k := by exact_mod_cast bk
    have n' : (10000:ℝ) ≤ n := by exact_mod_cast (show 10000 ≤ n by omega)
    refine (rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [lb] : -0.05*(k:ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one,show (0.0001:ℝ) = (10000:ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) n'
  have rp := zero_lt_one.trans_le hr
  obtain ⟨_,two,low,hi⟩ := bounds row ip
  unfold mask radius prior
  by_cases hp : p = 0.5
  · rw [ite_eq_left hp,ite_eq_left hp,sq,add_mul,one_mul]
    have half : 2*i ≤ k := by
      have ik : (i:ℝ) ≤ 0.5*k := by rw [ip,hp]; exact Nat.floor_le (by positivity)
      exact_mod_cast (show 2*(i:ℝ) ≤ k by linarith only [ik])
    have mix := Column.small hn orig.1 orig.2.2.2 half
    exact conditioned rp rp eps orig orig mix mix
  rw [ite_eq_right hp,ite_eq_right hp,sq,show (2*s-1+1)*r=s*r+s*r by ring]
  have mix := Column.small hn prev.1 prev.2.2.2 two
  have e : (n:ℝ)^(-0.05*(⌊b*k⌋₊:ℝ)) ≤ 0.0001 := by
    apply le_trans _ eps
    exact rpow_le_rpow_of_exponent_le hn.one.le
      (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr low) (by norm_num))
  exact conditioned (mul_pos row.s_pos rp) (mul_pos row.s_pos rp) e prev prev mix mix

#print axioms condition
end Six.MomentRare
end
end

section
/- Six/MomentForecast.lean -/
/-!
# One finite forecast suffices for all harmonic levels of a row

Paper lines 1504–1515, 1584–1592, 3030–3040 and 3102–3151.
Use the actual product mask and keep the unrestricted marginal, including
the dummy record when this mask lies outside the short ball.
-/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open Six.Training Six.CostSaving Six.WalkStabiliser Six.MomentMask
open scoped Classical
namespace Six.MomentForecast

variable {n d k N : ℕ} {x : OnAlt.Vector n d} {ord : WalkState.Ordinary (A n)}
  {μ ν : Law (A n)} {r b c s p out : ℝ}

/-- A common predictor, independent of the harmonic level. Only short
masks in the support of the actual two draws need valid reports. -/
def Available (x : OnAlt.Vector n d) (ord : WalkState.Ordinary (A n))
    (r : ℝ) (μ ν : Law (A n)) (k : ℕ) (c s p out : ℝ) : Prop :=
  let W := ball (WalkState.metric x ord) r
  ∃ F : Finset (Fin n), (n:ℝ)^(499999/1000000:ℝ) ≤ F.card ∧
    Nonempty (PromoBatch.Forecast W ((prior p μ ν)^2).support F
      (fun y => y ∈ ball (WalkState.metric x ord) ((radius p s+1)*r))
      (W.card*(n:ℝ)^(-(c-p)*(k:ℝ))) (MomentTraining.width n c p out))

theorem reports (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0241:ℝ))
    (hr : 1 ≤ r) (row : CostTrainRow.Valid b c s p out N)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν)
    (data : Available x ord r μ ν k c s p out) :
    MomentState.Reports (ball (WalkState.metric x ord) r) μ ν k c p out := by
  obtain ⟨F,many,⟨f⟩⟩ := data
  intro l lo up
  exact ⟨F,many,PromoPayment.tests hn hk small row F many (mask p μ ν)
    (MomentMask.mixes hn hk small row rfl orig prev) lo up rfl rfl rfl
    (MomentRare.condition hn hk small hr row rfl orig prev) f⟩

def Forecasts (P : State → CostTrain.Column → Prop) (x : OnAlt.Vector n d) (ord : WalkState.Ordinary (A n)) : Prop :=
  ∀ q : State, Good x ord q → q.U < (n:ℝ)^(0.0241:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed x ord q.r →
    ∀ v, CostTrain.Selected n q v → P q v → ¬ Gain x ord q v →
    ∀ b ∈ CostTrain.tests v, CostTrain.Valid v b →
    ∀ t : ℕ, q.k = (t:ℝ) → start n ≤ t →
    ∀ ν, Accurate x ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ ν →
    ∀ μ, Accurate x ord q.r t μ →
      Available x ord q.r μ ν t (b.c/1000) (b.s/100) (b.p/10000) (b.out/100)

theorem batches (hn : Room n) {P : State → CostTrain.Column → Prop} (data : Forecasts P x ord) : MomentState.Batches P x ord := by
  intro q good small ku rad free v sel access ng b hb valid t ht hlow ν prev μ orig
  have cap : (t:ℝ) ≤ (n:ℝ)^(0.0241:ℝ) := ht ▸ ku.trans small.le
  exact reports hn hlow cap good.size valid.row orig prev
    (data q good small ku rad free v sel access ng b hb valid t ht hlow ν prev μ orig)

theorem estimates (hn : Room n) {P : State → CostTrain.Column → Prop} (data : Forecasts P x ord) : Estimates P x ord :=
  MomentState.estimates hn (batches hn data)

theorem rows (hn : Room n) {P : State → CostTrain.Column → Prop} (data : Forecasts P x ord) : RowStep P x ord :=
  Training.rows hn (estimates hn data)

#print axioms rows
end Six.MomentForecast
end
end

section
/- Six/TrainingLimits.lean -/
/-! The actual list and mask bounds at a peak of the seed. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving CyclePredict
variable {n d : ℕ} {u : A n}

theorem many (hn : Room n) (h : Peak u.val d) :
    (n:ℝ)^(499999/1000000:ℝ) ≤ (colour u.val d).card := by
  have H := h.multiples (show 0 < 1 by decide)
  simp only [one_dvd,filter_true,card_univ,Fintype.card_fin,Nat.cast_one,one_mul] at H
  have l : 1+log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have l : 2 ≤ log (n:ℝ) := by linarith only [hn.long]
    nlinarith only [l,pow_le_pow_right₀ (by linarith only [l] : 1 ≤ log (n:ℝ))
      (by decide : (2:ℕ) ≤ 10)]
  by_contra! small
  have hsq := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    ((Nat.cast_le.mpr h.length).trans small.le) small (Nat.cast_nonneg _)
    (rpow_pos_of_pos hn.pos _)
  rw [← rpow_add hn.pos] at hsq
  have bad := H.trans_lt (mul_lt_mul_of_pos_right hsq (by linarith only [hn.plus]))
  rw [mul_comm] at bad
  have ok := (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤
    (n:ℝ)^(499999/1000000+499999/1000000:ℝ))).trans (hn.power (y:=1) (by norm_num))
  rw [rpow_one] at ok
  exact bad.not_ge ok

variable {j t : ℕ} {z : OnAlt.Vector n j} {S : Finset (A n)}
  {q : State} {v : CostTrain.Column} {b : CostTrainRow.Row} {V μ ν : Law (A n)}

theorem peak_limits (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : TrainingSeed S V u z) (cap : PowerCap u)
    (good : Good z (ordinary hn gen) q) (small : q.U < (n:ℝ)^(0.0241:ℝ)) (ku : q.k ≤ q.U)
    (free : ¬ Fixed z (ordinary hn gen) q.r) (selected : CostTrain.Selected n q v)
    (access : WalkTrainGrowth.ReadyFor z (ordinary hn gen) u q v)
    (ng : ¬ Gain z (ordinary hn gen) q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z (ordinary hn gen) (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ ν)
    (orig : Accurate z (ordinary hn gen) q.r t μ) (best : Peak u.val d) :
    let F := colour u.val d
    let W := WalkBuild.ball z (ordinary hn gen) q.r
    (n:ℝ)^(499999/1000000:ℝ) ≤ F.card ∧
    (∀ {m : ℕ} (x : Fin m → Fin n), ((peak F W x).card:ℝ) ≤ exp (CostTrain.xi v b*q.U)) ∧
    0.498*(t:ℝ)*log n ≤ CostTrain.xi v b*q.U ∧
    E z (ordinary hn gen)
      ((MomentMask.radius (b.p/10000) (b.s/100) + 3.01)*q.r) - q.U ≤
        CostTrain.theta v b * q.U := by
  intro F W
  have size := many hn best
  have count {m : ℕ} (x : Fin m → Fin n) :
      ((peak F W x).card:ℝ) ≤ exp (CostTrain.xi v b*q.U) := by
    by_cases h : (peak F W x).Nonempty
    · obtain ⟨g,err,control,vol⟩ := WalkTrain.growth hn gen seed cap good free selected paid access
        d best.positive x h
      apply (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr h))).mp
      exact listBound hn good small ku ng paid ht lo mask g err control (fun i _ _ => (vol i).le)
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  refine ⟨size,count,?_,maskEnvelope hn good small ku ng paid ht lo mask μ orig⟩
  have mass : 0.001 ≤ ∑ g ∈ W, μ.mass g :=
    (PromotionVolume.ball_mass good.size μ orig.2.1 orig.2.2.1).trans_eq (μ.pr_mem W)
  exact reclaim hn (by have := hn.start_low; omega) (ht ▸ ku.trans small.le)
    size mass orig.1 orig.2.2.2 count

end Six.Training
#print axioms Six.Training.peak_limits
end
end

section
/- Six/CostRoomNarrow.lean -/
/-!
Ceilings in the price of the two narrow records, short-conjugates.tex,
lines 3056–3075. Here U is the quantity ξU of the paper, W is B_*,
m is the length of one full narrow record, and h is its initial length.
-/

namespace Six.CostRoomNarrow

open Real

private theorem full_cost {U L a w m : ℝ} (hl : 0 < L) (ha : 0 < a)
    (hw : 0 ≤ w) (hm : m ≤ U / (a*L) + 1) :
    2*m*w*L ≤ U*(2*w/a) + 2*w*L := by
  calc
    _ ≤ 2*(U / (a*L) + 1)*w*L := by gcongr
    _ = _ := by field_simp

/-- The rounding in the numerator of the logarithm costs at most 4L.
Rounding up in the denominator can only lower the price. -/
private theorem log_loss {U L A a m h : ℝ} (hu : 0 < U) (hl : 0 < L)
    (hA : 0 < A) (ha : 0 < a) (ha' : a ≤ 1)
    (hp : 0 < m) (hm : m ≤ U/(a*L) + 1) (hh : 2*U/(A*L) ≤ h) :
    4*U*log (m/h) ≤ 4*U*log (A/(2*a)) + 4*L := by
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hr : m/h ≤ A/(2*a) * (1+a*L/U) := by
    calc
      _ ≤ (U/(a*L)+1)/(2*U/(A*L)) := by gcongr
      _ = _ := by field_simp
  have ht : log (1+a*L/U) ≤ L/U := by
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [add_sub_cancel_left]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hl.le ha') hu.le
  have hs := log_le_log (div_pos hp hh') hr
  rw [log_mul (by positivity) (by positivity)] at hs
  calc
    _ ≤ 4*U*(log (A/(2*a)) + L/U) :=
      mul_le_mul_of_nonneg_left (hs.trans (add_le_add_right ht _)) (by positivity)
    _ = _ := by field_simp

theorem narrow {U L W a : ℝ} {m h l : ℕ}
    (hu : 0 < U) (hl : 0 < L) (hw : 0 ≤ W) (hw' : W < 0.500001)
    (ha : 0 < a) (ha' : a ≤ 1) (hm : m = ⌈U/(a*L)⌉₊)
    (hh : h = min m ⌈2*U/((0.500001-W)*L)⌉₊) (he : h+l=m) :
    2*h*0.500001*L + 2*l*W*L + 4*U*log ((m:ℝ)/h) ≤
      U*PeakTail.Cstar (0.500001-W) W a + 6*L := by
  have hA : 0 < 0.500001-W := sub_pos.mpr hw'
  have hp : 0 < (m:ℝ) := by
    rw [hm]
    exact lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have hmu : (m:ℝ) ≤ U/(a*L) + 1 := by
    rw [hm]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  unfold PeakTail.Cstar
  split
  · rename_i hcmp
    have hratio : U/(a*L) ≤ 2*U/((0.500001-W)*L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hcmp (mul_pos hu hl).le]
    have hh' : h = m := hh.trans (min_eq_left (hm.trans_le (Nat.ceil_mono hratio)))
    have hz : l = 0 := by omega
    rw [hh', hz, Nat.cast_zero, mul_zero, zero_mul, zero_mul, add_zero, div_self hp.ne',
      log_one, mul_zero, add_zero]
    linarith only [hl, full_cost hl ha (by norm_num : (0:ℝ) ≤ 0.500001) hmu]
  · rename_i hcmp
    have hratio : 2*U/((0.500001-W)*L) ≤ U/(a*L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hcmp) (mul_pos hu hl).le]
    have hh' : h = ⌈2*U/((0.500001-W)*L)⌉₊ :=
      hh.trans (min_eq_right ((Nat.ceil_mono hratio).trans_eq hm.symm))
    have hlow : 2*U/((0.500001-W)*L) ≤ (h:ℝ) := by
      rw [hh']
      exact Nat.le_ceil _
    have hhigh : (h:ℝ) ≤ 2*U/((0.500001-W)*L) + 1 := by
      rw [hh']
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hi : 2*(h:ℝ)*(0.500001-W)*L ≤ 4*U + 2*(0.500001-W)*L := by
      calc
        _ ≤ 2*(2*U/((0.500001-W)*L) + 1)*(0.500001-W)*L := by gcongr
        _ = _ := by field_simp; ring
    have hlin : (h:ℝ) + l = m := by exact_mod_cast he
    have hsum := congrArg (fun x : ℝ => x * W * L) hlin
    linarith only [hl, hi, hsum, full_cost hl ha hw hmu, log_loss hu hl hA ha ha' hp hmu hlow]

end Six.CostRoomNarrow
end

section
/- Six/CostRoomLoss.lean -/
/-!
Finite error terms in the retained-record cost (short-conjugates.tex,
lines 3030–3076). The bound includes ceiling, smoothing, the four loss
allowances and the remaining additive constants.
-/

namespace Six.CostRoomLoss

open Real

private theorem smooth {n : ℝ} (hn : 2 ≤ n) : -1 ≤ log (1 - 1/n) := by
  have hn' : 0 < n := by linarith
  have hd : 1/n ≤ 1/2 := by rw [div_le_div_iff₀ hn' (by norm_num)]; linarith
  have hp : 0 < 1 - 1/n := by linarith
  have ht : (1 - 1/n)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hp]
    linarith
  linarith only [ht, one_sub_inv_le_log_of_pos hp]

private theorem list_size {U V L a : ℝ} {m : ℕ}
    (hL : 10^60 ≤ L) (hu : 0 < U) (hu' : U ≤ 0.065 * V)
    (hV : 10^20 * L ≤ V) (ha : 0.0069 ≤ a) (hm : m = ⌈U/(a*L)⌉₊) :
    (m : ℝ) * L ≤ 10 * V ∧ (m : ℝ) ≤ 0.00001 * V := by
  have hL' : 0 < L := by linarith only [hL]
  have ha' : 0 < a := by linarith only [ha]
  have hv : 0 < V := by linarith only [hu,hu']
  have hc : (m : ℝ) ≤ U / (a*L) + 1 := by
    rw [hm]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hq : U/a ≤ 9.5 * V := by
    rw [div_le_iff₀ ha']
    linarith only [hu', hv, mul_le_mul_of_nonneg_left ha hv.le]
  have hml : (m : ℝ) * L ≤ 10 * V := by
    have hm' := mul_le_mul_of_nonneg_right hc hL'.le
    rw [add_mul, one_mul, ← div_div, div_mul_cancel₀ _ hL'.ne'] at hm'
    linarith only [hm', hq, hV, hv]
  refine ⟨hml, ?_⟩
  linarith only [hml, hv, mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) m)]

theorem loss {U V n a b v W K J : ℝ} {m h l i : ℕ}
    (hL : 10^60 ≤ log n) (hn : 2 ≤ n) (hu : 0 < U) (hu' : U ≤ 0.065*V)
    (hV : 10^20*log n ≤ V) (ha : 0.0069 ≤ a) (hm : m = ⌈U/(a*log n)⌉₊)
    (he : h+l=m) (hb : b + i*v ≤ (W+0.00005)*log n)
    (hK : K ≤ PromoRetention.allowance U n (0.0001*V) m h l)
    (hJ : J ≤ 0.0001*V) :
    2 * (l : ℝ) * (b+i*v) + 4*K + J + 24*(m : ℝ) + 300 ≤
      2 * (l : ℝ) * W * log n + 4*U*log ((m:ℝ)/h) + 0.0025*V := by
  obtain ⟨hml, hm'⟩ := list_size hL hu hu' hV ha hm
  have hl : (l : ℝ) ≤ m := by exact_mod_cast (show l ≤ m by omega)
  have hl' := mul_le_mul_of_nonneg_right hl (show 0 ≤ log n by linarith only [hL])
  have hi := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) l)
  have hs := mul_le_mul_of_nonneg_left (smooth hn) (Nat.cast_nonneg (α := ℝ) l)
  unfold PromoRetention.allowance at hK
  linarith only [hml, hm', hl, hl', hi, hs, hK, hJ, hL, hV]

end Six.CostRoomLoss
end

section
/- Six/CostRoomProduct.lean -/
/-!
The passage from the logarithmic training inequality to the comparison
of record counts in short-conjugates.tex, lines 3061–3076. The term
24m accounts for the smaller fibres on the two lists. The constant
300 accounts for the fixed factor in the lower bound for the pool.
-/

namespace Six.CostRoomProduct

open Real

private lemma log_ten : log 10 ≤ 2.4 := by
  have hu := (CostLog.bounds (a := 10) (b := 1) (by decide) (by decide)).2
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at hu
  have hr : (CostLog.upper 10 1 : ℝ) ≤ 2400000000000000 := by
    exact_mod_cast (show CostLog.upper 10 1 ≤ 2400000000000000 by decide +kernel)
  linarith

theorem product {C F X B D W pool n θ U p c b v K J : ℝ} {t w m h l k s a : ℕ}
    (hC : 0 < C) (hF : 0 < F) (hX : 0 < X) (hB : 0 < B) (hD : 0 < D)
    (hW : 0 < W) (hpool : 0 < pool) (hn : 0 < n)
    (hCB : C ≤ D * B) (hBW : log B ≤ (1 + θ) * log W)
    (hprod : (10 : ℝ)^(-100:ℤ) * (W^(t+2) * F^(w*t) * D^(t+2) * X^(2*m)) ≤ pool)
    (hFX : 0.00001 * F ≤ X) (hnF : log n - log F ≤ 0.500001 * log n)
    (hm : h + l = m) (hs : s = 2*h + t*w)
    (hscalar : ((t:ℝ)+2)*θ*log W + 0.500001*log n*(2*(h:ℝ)+t*(w:ℝ)) +
      U + 2*(l:ℝ)*(b+a*v) + 4*K + J + (c-p)*k*log n + 24*(m:ℝ) + 300 ≤ log W) :
    C^(t+2) * (n^s * exp U * exp (2*(l:ℝ)*log F + 2*(l:ℝ)*(b+a*v) + 4*K + J)) ≤
      pool * (W * n^(-(c-p)*(k:ℝ))) := by
  subst m
  subst s
  have hf : log F - 12 ≤ log X := by
    have q := log_le_log (by positivity) hFX
    rw [show (0.00001:ℝ) = (10:ℝ)^(-5:ℤ) by norm_num,
      log_mul (by positivity) hF.ne', log_zpow] at q
    push_cast at q
    linarith only [q, log_ten]
  have hc : log C ≤ log D + (1 + θ) * log W := by
    have q := log_le_log hC hCB
    rw [log_mul hD.ne' hB.ne'] at q
    exact q.trans (add_le_add_right hBW _)
  have hp := log_le_log (by positivity) hprod
  rw [log_mul (by positivity) (by positivity), log_zpow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow] at hp
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_exp, log_exp,
    log_mul hpool.ne' (by positivity), log_mul hW.ne' (by positivity), log_rpow hn]
  push_cast at hp hscalar ⊢
  linarith only [hp, hscalar, log_ten,
    mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 2 * ((h:ℝ)+l)),
    mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ (t:ℝ) + 2),
    mul_le_mul_of_nonneg_left hnF (by positivity : (0:ℝ) ≤ 2 * (h:ℝ) + t * (w:ℝ))]

end Six.CostRoomProduct
end

section
/- Six/TrainingRoom.lean -/
/-!
Counting the retained training records at the actual row parameters.
See short-conjugates.tex, lines 1995–2011 and 3056–3076. V denotes log |W|,
and U is the list budget ξV.
-/

noncomputable section
namespace Six.Training
open Real Finset Diameter250 Babai.Alt
open CyclePredict PromoHistories PromoMass PromoRetention
open CostTrainRow (Row)
open scoped Classical

private theorem wide_price {t w : ℕ} {L U β : ℝ}
    (ht : t ≤ 23) (hL : 0 < L) (hu : 0 < U) (hp : 0 < β)
    (hw : w ≤ ⌈U / (0.9999 * β * L)⌉₊) :
    0.500001 * L * t * (w : ℝ) ≤ U * (0.500001 * t / (0.9999 * β)) + 12 * L := by
  have ht' : (t:ℝ) ≤ 23 := by exact_mod_cast ht
  calc
    _ ≤ 0.500001 * L * t * (U / (0.9999 * β * L) + 1) :=
      mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hw).trans
        (Nat.ceil_lt_add_one (by positivity)).le) (by positivity)
    _ = U * (0.500001 * t / (0.9999 * β)) + 0.500001 * L * t := by field_simp
    _ ≤ _ := by linarith only [hL, mul_le_mul_of_nonneg_left ht' hL.le]

private theorem scalar_room {r : CostTrain.Column} {z : Row} {k m h l w : ℕ}
    {n U V b v K J : ℝ} (hn : 2 ≤ n) (hL : 10^60 ≤ log n)
    (paid : CostTrain.Valid r z) (hU : U = CostTrain.xi r z * V)
    (hk : (log n)^2 ≤ (k:ℝ)) (reclaim : 0.498*k*log n ≤ U)
    (hm : m = ⌈U/(CostTrain.rate z * log n)⌉₊)
    (hh : h = min m ⌈2 * U / ((0.500001 - PeakTail.W (r.delta/100) r.t r.i) * log n)⌉₊)
    (hw : w ≤ ⌈U / (0.9999 * PeakTail.beta (r.delta/100) r.t * log n)⌉₊)
    (he : h + l = m)
    (hb : b + r.i*v ≤ (PeakTail.W (r.delta/100) r.t r.i + 0.00005) * log n)
    (hK : K ≤ allowance U n (0.0001*V) m h l) (hJ : J ≤ 0.0001*V) :
    ((r.t:ℝ)+2) * CostTrain.combinedPrice r z * V + 0.500001 * log n * (2*(h:ℝ) + r.t*(w:ℝ)) +
      U + 2*(l:ℝ)*(b+r.i*v) + 4*K + J +
      ((z.c:ℝ)/1000 - (z.p:ℝ)/10000)*k*log n + 24*(m:ℝ) + 300 ≤ V := by
  have hl : 0 < log n := by linarith only [hL]
  have hk' : (10:ℝ)^40 ≤ k := by nlinarith only [hL,hk]
  have hu : 0 < U := by linarith only [reclaim,hl,mul_le_mul_of_nonneg_right hk' hl.le]
  have hv : 0 < V := pos_of_mul_pos_right (hU ▸ hu) paid.xi_pos.le
  have hu' : U ≤ 0.065*V := hU.le.trans (mul_le_mul_of_nonneg_right paid.xi_lt.le hv.le)
  have hV : 10^20 * log n ≤ V := by
    linarith only [reclaim,hl,hu',mul_le_mul_of_nonneg_right hk' hl.le]
  have ha : 0.0069 ≤ CostTrain.rate z := by
    unfold CostTrain.rate CostTrainRow.a
    linarith only [paid.row.alpha_low]
  have ha' : CostTrain.rate z ≤ 1 := by
    unfold CostTrain.rate CostTrainRow.a
    linarith only [paid.row.alpha_high]
  have cp : 0 ≤ (z.c:ℝ)/1000 - (z.p:ℝ)/10000 := by
    linarith only [paid.row.prev_low,paid.row.prev_high,paid.row.p_high]
  have hc := mul_le_mul_of_nonneg_left
    (show k * log n ≤ 2.015 * U by linarith only [hu,reclaim]) cp
  have loss := CostRoomLoss.loss hL hn hu hu' hV ha hm he hb hK hJ
  have wide := wide_price paid.tail.count hl hu paid.tail.beta_pos hw
  have narrow := CostRoomNarrow.narrow hu hl paid.tail.W_nonneg paid.tail.W_lt
    paid.tail.a_pos ha' hm hh he
  have fee := mul_le_mul_of_nonneg_right paid.price.le hv.le
  unfold CostTrain.fee PeakTail.tail at fee
  rw [add_mul, mul_right_comm (CostTrain.xi r z), ← hU] at fee
  linarith only [fee,narrow,wide,hc,loss,hV,hl]

/-- For a record consisting entirely of initial letters the two allowances
K,J can both be set to zero. -/
theorem no_tail {m : ℕ} {U V n : ℝ} (hv : 0 ≤ V) :
    0 ≤ allowance U n (0.0001*V) m m 0 ∧ 0 ≤ 0.0001*V := by
  unfold allowance
  by_cases hm : m = 0
  · simp only [hm, Nat.cast_zero, div_zero, log_zero, mul_zero, zero_mul, sub_zero, zero_add]
    constructor <;> positivity
  · rw [div_self (by positivity : (m:ℝ) ≠ 0), log_one, Nat.cast_zero, mul_zero, zero_mul,
      sub_zero, zero_add]
    constructor <;> positivity

/-- Count the records for the actual retained subset of the auxiliary draw
space. The right side reserves the factor needed by the joint comparison. -/
theorem hroom {n d D s w m h l k : ℕ} {X : Type} [Fintype X]
    {u : Equiv.Perm (Fin n)} [Nonempty (colour u d)]
    {r : CostTrain.Column} {z : Row} {U B b v K J : ℝ}
    {W : Finset (A n)} {C : ℝ}
    {pool : Finset (PromoRecovery.Draw (colour u d) (Fin n) (Fin D) X r.t w m)}
    (P : Setup u d X D s r.t w h m)
    (hn : Room n) (paid : CostTrain.Valid r z)
    (hU : U = CostTrain.xi r z * log W.card)
    (hk : (log n)^2 ≤ (k:ℝ)) (reclaim : 0.498*k*log n ≤ U)
    (hm : m = ⌈U/(CostTrain.rate z * log n)⌉₊)
    (hh : h = min m ⌈2 * U / ((0.500001 - PeakTail.W (r.delta/100) r.t r.i) * log n)⌉₊)
    (hw : w ≤ ⌈U / (0.9999 * PeakTail.beta (r.delta/100) r.t * log n)⌉₊)
    (he : h + l = m) (hs : s = 2*h + r.t*w)
    (hb : b + r.i*v ≤ (PeakTail.W (r.delta/100) r.t r.i + 0.00005) * log n)
    (hK : K ≤ allowance U n (0.0001*log W.card) m h l) (hJ : J ≤ 0.0001*log W.card)
    (hW : W.Nonempty) (hBW : P.B.card = W.card)
    (hc' : 0 < C) (hC : C ≤ D*B) (hB : log B ≤ (1 + CostTrain.combinedPrice r z)*log W.card)
    (hF : log n - log (colour u d).card ≤ 0.500001*log n)
    (hX : 0.00001*(colour u d).card ≤ (Fintype.card X:ℝ))
    (hp : (10:ℝ)^(-100:ℤ) * (draws P).card ≤ (pool.card:ℝ)) :
    C^(r.t+2) * ((n:ℝ)^s * exp U *
      exp (2 * l * log (colour u d).card + 2 * l * (b + r.i * v) + 4 * K + J)) ≤
      pool.card * ((W.card:ℝ) * (n:ℝ)^(-((z.c:ℝ)/1000 - (z.p:ℝ)/10000)*(k:ℝ))) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (by have := hn.size; omega : 2 ≤ n)
  have hn0 := hn.pos
  have hW' : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hW)
  have hB' := pos_of_mul_pos_right (hc'.trans_le hC) (Nat.cast_nonneg D)
  have hD' := pos_of_mul_pos_left (hc'.trans_le hC) hB'.le
  have hF' : (0:ℝ) < (colour u d).card :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_coe_sort.mp inferInstance))
  have hX' : 0 < (Fintype.card X:ℝ) := lt_of_lt_of_le (by positivity) hX
  rw [draws_card, hBW] at hp
  push_cast at hp
  have hp' : 0 < (pool.card:ℝ) := lt_of_lt_of_le (by positivity) hp
  exact CostRoomProduct.product hc' hF' hX' hB' hD' hW' hp' hn0 hC hB hp hX hF he hs
    (scalar_room hn' hn.long paid hU hk reclaim hm hh hw he hb hK hJ)

end Six.Training
#print axioms Six.Training.hroom
end
end

section
/- Six/TrainingHeader.lean -/
/-! The masked words of all t+2 tests lie in the single enlarged ball.
See short-conjugates.tex, lines 1312–1316, 1950–1954 and 3076. -/

noncomputable section
open Finset Babai.Alt
open scoped Classical
namespace Six.Training
open PromoMass PromoHistories PromoRecovery PromoMoment PromoSplit CyclePredict
open WalkStabiliser

variable {n d D s t w h m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Metric (A n) E} {x y u : A n} {r R : ℝ}

/-- The recorded permutation is g·uⁱ·(x⁻¹y)⁻¹. -/
private theorem header_word (hr : 0 ≤ r) (hy : y ∈ ball M ((R+1)*r)) (hx : x ∈ ball M r)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ (ball M r).image Subtype.val)
    {i : ℕ} (hp : len M (u^i) ≤ r/10^80) :
    outputMap (hidden y x) (u.val^i) g ∈ (ball M ((R+3.01)*r)).image Subtype.val := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  have inv (v : A n) : len M v⁻¹ = len M v := TraceQuotients.ell_inv _ _ _ M.inv _
  have hm := (inv (x⁻¹*y)).trans_le
    (len_mul M ((inv x).trans_le ((mem_ball M).mp hx)) ((mem_ball M).mp hy))
  refine mem_image.mpr ⟨a * u^i * (x⁻¹*y)⁻¹, (mem_ball M).mpr ?_, ?_⟩
  · exact (len_mul M (len_mul M ((mem_ball M).mp ha) hp) hm).trans (by linarith only [hr])
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv,
      Subgroup.coe_mul, Subgroup.coe_inv]
    rfl

/-- Apply the short-power estimate to the recorded output of every sampled
test. The shift zero also occurs among the draws. -/
theorem header_bound {X : Type} [Fintype X]
    {z : Draw (colour u.val d) (Fin n) (Fin D) X t w m}
    (P : Setup u.val d X D s t w h m)
    (hr : 0 ≤ r) (hσ : ∀ i, P.σ i = u.val ^ i.val)
    (hpow : ∀ l : ℕ, 0 < l → l ≤ 10000 * D → len M (u^l) ≤ r/10^80)
    (hB : P.B = (ball M r).image Subtype.val)
    (hy : y ∈ ball M ((R+1)*r)) (hx : x ∈ ball M r) (hz : z ∈ draws P) :
    header (P.code (hidden y x) z) ∈
      PromoPrefix.pool (univ ×ˢ (ball M ((R+3.01)*r)).image Subtype.val) t := by
  have step (i : Fin D) (g : Equiv.Perm (Fin n)) (hg : g ∈ P.B) :
      (i, outputMap (hidden y x) (P.σ i) g) ∈
        univ ×ˢ (ball M ((R+3.01)*r)).image Subtype.val := by
    rw [hσ]
    rw [hB] at hg
    refine mem_product.mpr ⟨mem_univ _, header_word hr hy hx hg ?_⟩
    by_cases hi : i.val = 0
    · rw [hi,pow_zero]
      exact (mem_ball M).mp (ball_one M (by positivity))
    exact hpow _ (Nat.pos_of_ne_zero hi) (by omega)
  obtain ⟨⟨g,aux⟩,hg,rfl⟩ := mem_image.mp hz
  obtain ⟨hw,hn⟩ := mem_product.mp (mem_product.mp hg).1
  obtain ⟨h₁,h₂⟩ := mem_product.mp hn
  exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr
    (fun i => step (aux.2.1 i) (g.1 i) (Fintype.mem_piFinset.mp hw i)),
    mem_product.mpr ⟨step aux.2.2.1 g.2.1 h₁,step aux.2.2.2.1 g.2.2 h₂⟩⟩

end Six.Training
#print axioms Six.Training.header_bound
end
end

section
/- Six/TrainingRecords.lean -/
/-! The report prices at one training row. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving CyclePredict PromoHistories PromoMass PromoRetention
open PromoCert PromoMoment PromoKernel PromoSplit PromoPrefix MomentTraining
open scoped Classical

variable {n d : ℕ} {u : A n} {v : CostTrain.Column} {b : CostTrainRow.Row}

structure Trial (u : A n) (d : ℕ) (v : CostTrain.Column) (b : CostTrainRow.Row)
    (W : Finset (A n)) (U : ℝ) [Nonempty (colour u.val d)] [NeZero n] where
  X : Type
  [fin : Fintype X]
  D : ℕ
  s : ℕ
  w : ℕ
  h : ℕ
  l : ℕ
  m : ℕ
  P : Setup u.val d X D s v.t w h m
  β : ℝ
  δ : ℝ
  K : ℝ
  J : ℝ
  first : ℝ
  second : ℝ
  G : Finset (Aux (colour u.val d) (Fin D) X v.t w m)
  shift : D = ⌊(n:ℝ)^((v.delta:ℝ)/100)⌋₊
  steps : ∀ i, P.σ i = u.val ^ i.val
  ball : P.B = W.image Subtype.val
  letters : P.e = Function.Embedding.subtype fun j => j ∈ colour u.val d
  mass : 1 < P.N
  level : m = ⌈U/(CostTrain.rate b * log n)⌉₊
  initial : h = min m ⌈2 * U / ((0.500001-PeakTail.W (v.delta/100) v.t v.i) * log n)⌉₊
  wide : w ≤ ⌈U / (0.9999 * PeakTail.beta (v.delta/100) v.t * log n)⌉₊
  len : h+l=m
  total : s = 2*h + v.t*w
  fee : β + v.i*δ ≤ (PeakTail.W (v.delta/100) v.t v.i + 0.00005) * log n
  overhead : K ≤ allowance U n (0.0001*log W.card) m h l
  last : J ≤ 0.0001*log W.card
  size : 0.00001*(colour u.val d).card ≤ (Fintype.card X:ℝ)
  sub : G ⊆ draws P
  portion : (10:ℝ)^(-100:ℤ) * (draws P).card ≤ (G.card:ℝ)
  ready : G.Nonempty
  keep : ∀ y ∈ G, (actual P).Good len v.i (colour u.val d).card β δ K J (Equiv.refl _) y
  success : 1000 / C₁ ≤ (Babai.Law.uniform ready).prob
    (fun y => ((colour u.val d).card:ℝ) ≤
      (certified P first second (width n (b.c/1000) (b.p/10000) (b.out/100)) y).card * C₁)

end Six.Training
end
end

section
/- Six/TrainingUse.lean -/
/-! Convert a retained sample and its successful tests to all the
harmonic estimates of one training row. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving CyclePredict PromoHistories PromoMass PromoRetention
open PromoCert PromoMoment PromoKernel PromoSplit PromoPrefix MomentTraining
open scoped Classical

variable {n d : ℕ} {u : A n} {v : CostTrain.Column} {b : CostTrainRow.Row}
variable {j t : ℕ} {z : OnAlt.Vector n j} {S : Finset (A n)}
  {q : State} {V μ ν : Law (A n)}

theorem use_trial (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : TrainingSeed S V u z) (cap : PowerCap u)
    (good : Good z (ordinary hn gen) q) (small : q.U < (n:ℝ)^(0.0241:ℝ)) (ku : q.k ≤ q.U)
    (free : ¬ Fixed z (ordinary hn gen) q.r) (selected : CostTrain.Selected n q v)
    (access : WalkTrainGrowth.ReadyFor z (ordinary hn gen) u q v)
    (ng : ¬ Gain z (ordinary hn gen) q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z (ordinary hn gen) (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ ν)
    (orig : Accurate z (ordinary hn gen) q.r t μ) (best : Peak u.val d)
    [NeZero n] [Nonempty (colour u.val d)]
    (y : Trial u d v b (WalkBuild.ball z (ordinary hn gen) q.r) (CostTrain.xi v b*q.U)) :
    MomentForecast.Available z (ordinary hn gen) q.r μ ν t
      (b.c/1000) (b.s/100) (b.p/10000) (b.out/100) := by
  let _ := y.fin
  let M := WalkState.metric z (ordinary hn gen)
  let W := WalkStabiliser.ball M q.r
  let R := MomentMask.radius (b.p/10000) (b.s/100)
  let B := WalkStabiliser.ball M ((R+3.01)*q.r)
  let B' := WalkStabiliser.ball M (2.01*q.r)
  let C := QuotientHeader.family B B' y.D v.t
  let price := exp ((1+CostTrain.combinedPrice v b)*log W.card)
  let U := CostTrain.xi v b*q.U
  obtain ⟨size,list,reclaim,vol⟩ :=
    peak_limits hn gen seed cap good small ku free selected access ng paid ht lo mask orig best
  have hW : W.Nonempty := ⟨1,WalkStabiliser.ball_one _ q.hr.le⟩
  have same : q.U = log (W.card:ℝ) := good.vol
  have budget : log (B.card:ℝ) ≤ (1 + CostTrain.theta v b)*log W.card := by
    change log (B.card:ℝ) - q.U ≤ CostTrain.theta v b * q.U at vol
    rw [←same]
    linarith only [vol]
  have hD : 0 < (y.D:ℝ) := by
    rw [y.shift]
    exact lt_of_lt_of_le (rpow_pos_of_pos hn.pos _) (WalkTrainPower.delta hn selected).1
  have budget' : log (B'.card:ℝ) ≤ (1 + CostTrain.relativePrice v)*log W.card := by
    have rel := relativeBound good ng paid ht orig
    change log (B'.card:ℝ) - q.U ≤ CostTrain.relativePrice v * q.U at rel
    rw [←same]
    linarith only [rel]
  have R0 : 0 ≤ R := by
    unfold R MomentMask.radius
    split <;> linarith only [paid.row.s_one]
  have hr := q.hr
  have bill : (C.card:ℝ) ≤ ((y.D:ℝ)*price)^(v.t+2) :=
    QuotientHeader.bill y.D v.t
      (Nat.cast_pos.mpr (card_pos.mpr ⟨1,WalkStabiliser.ball_one _ (by positivity)⟩))
      (Nat.cast_pos.mpr (card_pos.mpr ⟨1,WalkStabiliser.ball_one _ (by positivity)⟩))
      budget budget'
  have big : log n - log (colour u.val d).card ≤ 0.500001*log n := by
    have h := log_le_log (rpow_pos_of_pos hn.pos _) size
    rw [log_rpow hn.pos] at h
    linarith only [h]
  have wcard : y.P.B.card = W.card := by
    rw [y.ball,card_image_of_injective _ Subtype.val_injective]
  have charge := hroom y.P hn paid (show U = CostTrain.xi v b * log W.card by rw [←same])
    ((start_sq n).trans (Nat.cast_le.mpr lo)) reclaim y.level y.initial y.wide y.len
    y.total y.fee y.overhead y.last hW wcard (show 0<(y.D:ℝ)*price from mul_pos hD (exp_pos _))
    (by rfl : (y.D:ℝ)*price ≤ y.D*price) (log_exp _).le big y.size y.portion
  have inv : ∀ g ∈ y.P.B, g.symm ∈ y.P.B := by
    rw [y.ball]
    intro g hg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    refine mem_image.mpr ⟨a⁻¹,?_,rfl⟩
    change a⁻¹ ∈ W
    rw [WalkStabiliser.mem_ball M, WalkStabiliser.len,
      TraceQuotients.ell_inv _ _ _ M.inv]
    exact (WalkStabiliser.mem_ball M).mp ha
  refine ⟨_,size,⟨PromoCert.sharedForecast y.P y.G y.len paid.tail.index y.mass inv C (U:=U) bill
    y.β y.δ y.K y.J y.keep ?_ ?_ charge y.first y.second
    (by unfold MomentTraining.width; positivity) y.ready y.success⟩⟩
  · intro Y _ short x hx w hw
    have cost := access.2
    rw [← y.shift] at cost
    exact shared_header_bound y.P q.hr.le y.steps cost y.ball short hx (y.sub hw)
  · intro i _ x
    rw [y.letters,y.ball]
    change log ((peak (colour u.val d) W x).card:ℝ) ≤ U
    by_cases p : (peak (colour u.val d) W x).Nonempty
    · exact (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr p))).mpr (list x)
    rw [not_nonempty_iff_eq_empty.mp p,card_empty,Nat.cast_zero,log_zero]
    exact mul_nonneg paid.xi_pos.le q.hU.le

end Six.Training
#print axioms Six.Training.use_trial
end
end

section
/- Six/TrainingColour.lean -/
/-! Bound the training alphabet using the short powers of the seed and
the absence of a fixed-letter exit. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
variable {n d j : ℕ} {u : A n} {v : CostTrain.Column} {z : OnAlt.Vector n j}
  {S : Finset (A n)} {V : Law (A n)} {q : State}

theorem colour_bound (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : TrainingSeed S V u z) (cap : PowerCap u)
    (free : ¬ Fixed z (ordinary hn gen) q.r) (selected : CostTrain.Selected n q v)
    (access : WalkTrainGrowth.ReadyFor z (ordinary hn gen) u q v)
    (best : CyclePredict.Peak u.val d) :
    ((CyclePredict.colour u.val d).card:ℝ) ≤ (n:ℝ)^(0.545:ℝ) := by
  have sub : CyclePredict.colour u.val d ⊆ fixed (u^d) := by
    intro x hx
    rw [mem_fixed]
    rw [period_dvd,← WalkTrainImage.period_eq,CyclePredict.mem_colour.mp hx]
  have hdn : d ≤ n := best.length.trans (by simpa using
    (CyclePredict.colour u.val d).card_le_univ)
  have ne : u^d ≠ 1 := fun h => seed.order.not_ge
    ((Nat.le_of_dvd best.pos (orderOf_dvd_of_pow_eq_one h)).trans
      (hdn.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)))
  have hd : d ≤ ⌊(n:ℝ)^((v.delta:ℝ)/100)⌋₊ := by
    obtain ⟨y,hy⟩ := best.positive
    have he : period u y = d := (WalkTrainImage.period_eq u y).symm.trans
      (CyclePredict.mem_colour.mp hy)
    rw [← he]
    exact (Nat.cast_le (α:=ℝ)).mp ((WalkTrainImage.period_cap hn seed cap y).trans
      ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans
        (WalkTrainPower.delta hn selected).1))
  have h := access.2 d best.pos (by omega)
  refine (Nat.cast_le.mpr (card_le_card sub)).trans (le_of_not_ge fun f =>
    free ⟨_,(WalkStabiliser.mem_ball _).mpr (h.trans ?_),ne,f⟩)
  unfold M₀
  linarith only [q.hr]

end Six.Training
#print axioms Six.Training.colour_bound
end
end

section
/- Six/TrainingSamples.lean -/
/-! The training construction reduces to a finite experiment involving
only the seed permutation, a symmetric set of permutations, and the row. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
open scoped Classical
variable {n : ℕ}

def Samples (n : ℕ) : Prop :=
  ∀ [NeZero n] (u : A n) (d : ℕ) [Nonempty (CyclePredict.colour u.val d)]
      (v : CostTrain.Column) (b : CostTrainRow.Row) (t : ℕ) (W : Finset (A n)),
    let F := CyclePredict.colour u.val d
    let U := CostTrain.xi v b * log W.card
    v ∈ CostTrain.available → b ∈ CostTrain.tests v → CostTrain.Valid v b →
    0.56 ≤ (v.delta:ℝ)/100 → (v.delta:ℝ)/100 ≤ 1 →
    CyclePredict.Peak u.val d → ((F.card):ℝ) ≤ (n:ℝ)^(0.507:ℝ) →
    (n:ℝ)^(499999/1000000:ℝ) ≤ F.card →
    W.Nonempty → (∀ g ∈ W, g⁻¹ ∈ W) →
    (∀ {m : ℕ} (x : Fin m → Fin n), ((peak F W x).card:ℝ) ≤ exp U) →
    0.498*(t:ℝ)*log n ≤ U → log (n:ℝ)^2 ≤ t →
    log (W.card:ℝ) < (n:ℝ)^(0.0241:ℝ) →
    Nonempty (Trial u d v b W U)

theorem forecasts {k : ℕ} {S : Finset (A n)} {z : OnAlt.Vector n k}
    {V : Law (A n)} {g : A n}
    (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : TrainingSeed S V g z) (cap : PowerCap g) (samp : Samples n)
    (smallClass : ∀ d, ((CyclePredict.colour g.val d).card:ℝ) ≤ (n:ℝ)^(0.507:ℝ)) :
    MomentForecast.Forecasts (WalkTrainGrowth.ReadyFor z (ordinary hn gen) g) z (ordinary hn gen) := by
  intro q good small ku _ free v sel access ng b hb paid t ht lo ν mask μ orig
  have inst : NeZero n := ⟨by have := hn.size; omega⟩
  obtain ⟨d,best⟩ := CyclePredict.peak_exists g.val
  have letters : Nonempty (CyclePredict.colour g.val d) :=
    nonempty_coe_sort.mpr best.positive
  let W := WalkBuild.ball z (ordinary hn gen) q.r
  have same : q.U = log (W.card:ℝ) := good.vol
  obtain ⟨size,lists,price,_⟩ := peak_limits hn gen seed cap good small ku free sel access ng
    paid ht lo mask orig best
  have closed (y : A n) (hy : y ∈ W) : y⁻¹ ∈ W := by
    let M := WalkState.metric z (ordinary hn gen)
    change y⁻¹ ∈ WalkStabiliser.ball M q.r
    rw [WalkStabiliser.mem_ball M, WalkStabiliser.len,
      TraceQuotients.ell_inv _ _ _ M.inv]
    exact (WalkStabiliser.mem_ball M).mp hy
  obtain ⟨l,h⟩ := WalkTrainPower.range sel
  have up := smallClass d
  suffices Nonempty (Trial g d v b W (CostTrain.xi v b*q.U)) from
    this.elim (use_trial hn gen seed cap good small ku free sel access ng paid ht lo mask orig best)
  rw [same] at lists price small ⊢
  exact samp g d v b t W sel.1 hb paid l h best up size
    ⟨1,WalkStabiliser.ball_one _ q.hr.le⟩ closed lists price ((start_sq n).trans
      (Nat.cast_le.mpr lo)) small

end Six.Training
#print axioms Six.Training.forecasts
end
end

section
/- Six/CostTrialPlan.lean -/
/-!
Initial plan for the two narrow draws and the wide draws,
short-conjugates.tex, lines 3023–3028 and 3076. The shifts are genuine
powers of the peak permutation. The argument with wide draws will replace
the initial rank selection by the choice based on the wide outcomes.
-/

noncomputable section
namespace Six.CostTrialPlan
open CyclePredict PromoHistories

variable {n d D t w h m : ℕ} {u : Equiv.Perm (Fin n)}

/-- Restriction of each shift to the period-d letters. -/
private def shift (u : Equiv.Perm (Fin n)) (d D : ℕ) (i : Fin D) :
    Equiv.Perm (colour u d) :=
  Equiv.subtypeEquiv (u ^ i.val) (fun x => by
    have hp : x ∈ Function.periodicPts u := by
      rw [Function.injective_iff_periodicPts_eq_univ.mp u.injective]
      trivial
    rw [mem_colour, mem_colour, Equiv.Perm.coe_pow]
    unfold period
    rw [Function.minimalPeriod_apply_iterate hp])

variable [Nonempty (colour u d)] [NeZero n]

/-- The wide score is filled in by PromoKernel.actual after selection. -/
private def base {X : Type} (B : Finset (Equiv.Perm (Fin n))) (f : X ↪ colour u d)
    (D t w h m : ℕ) : Setup u d X D (2*h+t*w) t w h m :=
  let x : colour u d := Classical.arbitrary _
  { e := Function.Embedding.subtype (fun j => j ∈ colour u d)
    B := B
    N := n
    σ := fun i => u ^ i.val
    τ := shift u d D
    restrict := fun _ _ => rfl
    select := fun _ => f
    π := PromoSplit.layout t w h
    pad := fun _ => ((x,0),(x,0))
    wide := fun _ _ _ _ => 0 }

theorem plan (peak : Peak u d) (B : Finset (Equiv.Perm (Fin n))) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (P : Setup u d X D (2*h+t*w) t w h m),
      P.e = Function.Embedding.subtype (fun j => j ∈ colour u d) ∧
      P.B = B ∧ P.N = (n:ℝ) ∧ (∀ i, P.σ i = u ^ i.val) ∧
      (∀ i x, (P.τ i x).val = (u ^ i.val) x) ∧
      0.00001*(colour u d).card ≤ (Fintype.card X:ℝ) ∧
      ((t > 0 ∧ Fintype.card X = ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d) ∨
       (t = 0 ∧ Fintype.card X = (colour u d).card ∧
        ∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x))) := by
  classical
  by_cases ht : t = 0
  · let P : Setup u d (colour u d) D (2*h+t*w) t w h m :=
      base B (Function.Embedding.refl _) D t w h m
    refine ⟨colour u d, inferInstance, inferInstance, P, rfl, rfl, rfl, fun _ => rfl,
      fun _ _ => rfl, ?_, Or.inr ⟨ht, Fintype.card_coe _, ?_⟩⟩
    · rw [Fintype.card_coe]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    · exact fun _ i x => ⟨P.τ i x, rfl⟩
  · let K := ⌈0.00001 * (colour u d).card / (d : ℝ)⌉₊ * d
    have hd : 0 < (d:ℝ) := by exact_mod_cast peak.pos
    have hs : 0.00001 * (colour u d).card ≤ (K:ℝ) := by
      unfold K
      rw [Nat.cast_mul, ← div_le_iff₀ hd]
      exact Nat.le_ceil _
    have hf : 0 < (colour u d).card := Finset.card_pos.mpr peak.positive
    have hk : 0 < K := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hs)
    let _ : NeZero K := ⟨hk.ne'⟩
    have he : Fintype.card (Fin K) = K := Fintype.card_fin K
    obtain ⟨f, _, _⟩ := PromoSelector.choose_ranks peak.pos (le_refl (4*d))
      (shift u d (4*d)) (fun _ _ => rfl) he (fun _ => 0) (fun _ => le_rfl)
      (by norm_num : (0:ℝ) < 1) (by simp; positivity)
    refine ⟨Fin K, inferInstance, inferInstance, base B f D t w h m,
      rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_, Or.inl ⟨Nat.pos_of_ne_zero ht, he⟩⟩
    rwa [he]

end Six.CostTrialPlan
end
end

section
/- Six/CostTrialZero.lean -/
/-!
The last training column, short-conjugates.tex lines 3016–3028. There
are no wide tests, so the selected alphabet is the entire colour class.
The shift average preserves the sum on that class, and hence a lower
bound on the sum gives one on the sum of squares.
-/

namespace Six.CostTrialZero

open Finset Real PromoHistories PromoSuccess CyclePredict PromoTrials PromoStrong

private theorem shifted_sum {n d D : ℕ} {u : Equiv.Perm (Fin n)}
    (τ : Fin D → Equiv.Perm (colour u d)) (hn : 0 < D)
    (hτ : ∀ i x, (τ i x).val = (u ^ i.val) x)
    (p : Fin n → ℝ) :
    (∑ x : colour u d, PromoCycles.shifted u D p x) =
      ∑ x : colour u d, p x := by
  unfold PromoCycles.shifted
  rw [← sum_div, sum_comm]
  have hshift (j : ℕ) (hj : j ∈ range D) :
      (∑ x : colour u d, p (u^[j] x)) = ∑ x : colour u d, p x := by
    let i : Fin D := ⟨j, mem_range.mp hj⟩
    refine Eq.trans ?_ (Equiv.sum_comp (τ i) (fun y => p y.val))
    refine sum_congr rfl fun x _ => ?_

    rw [hτ, Equiv.Perm.coe_pow]
  rw [sum_congr rfl hshift, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr hn.ne'

theorem zero {n d D t s w h m : ℕ} {u : Equiv.Perm (Fin n)}
    [Nonempty (colour u d)] {X : Type} [Fintype X]
    (P : Setup u d X D s t w h m) (hn : 0 < D) (ht : t = 0)
    (hs : Fintype.card X = (colour u d).card)
    (hτ : ∀ i x, (P.τ i x).val = (u ^ i.val) x) (V : ℝ) :
    ∀ g : Fin t → Equiv.Perm (Fin n), (∀ i, g i ∈ P.B) →
      ∃ S : Finset (Lists u d t w),
      0.00002 * Fintype.card (Lists u d t w) ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, ∀ g₁ g₂ v, eligible P ⟨g,x,g₁,g₂⟩ hn V v ∧
        Cover P (broad P ⟨g,x,g₁,g₂⟩ v) V := by
  subst t
  intro g _
  refine ⟨univ, ?_, ?_⟩
  · rw [card_univ]
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (Lists u d 0 w))]
  intro x _ g₁ g₂ v
  constructor
  · simp [eligible]
  intro p _ _ hmean
  let A := broad P ⟨g,x,g₁,g₂⟩ v
  have hb : Function.Bijective (P.select A) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(P.select A).injective, by rw [Fintype.card_coe, hs]⟩
  let e := Equiv.ofBijective (P.select A) hb
  have he : (∑ y : X, p (P.select A y)) = ∑ y : colour u d, p y :=
    Equiv.sum_comp e (fun y => p y.val)
  change 0.00009 * (Fintype.card X:ℝ) ≤ ∑ y : X, p (P.select A y) at hmean
  rw [hs, he, ← shifted_sum P.τ hn hτ] at hmean
  simp only [PromoSelector.loss, Fintype.prod_empty, log_one, neg_zero, Nat.cast_zero,
    zero_mul, le_refl, ite_true]
  let f (y : colour u d) := PromoCycles.shifted u D p y
  have hsquare : ∑ y, 2 * 0.00001 * f y ≤ ∑ y, ((f y)^2 + 0.00001^2) := by
    apply sum_le_sum
    intro y _
    linarith only [sq_nonneg (f y - 0.00001)]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul] at hsquare
  unfold f at hsquare
  rw [show (10:ℝ)^(-24:ℤ) = 1 / 10^24 by norm_num]
  linarith only [hsquare, hmean, Nat.cast_nonneg (α := ℝ) (colour u d).card]

end Six.CostTrialZero
end

section
/- Six/CostTrialRates.lean -/
/-!
Uniform estimates for the wide tests (paper lines 3011–3027, 3127–3149).
A positive β is bounded away from zero because δ is a whole percentage
and the number of tests is at most 23. The choice of Room leaves enough
space for the length of a shift interval even after rounding down.
-/

namespace Six.CostTrialRates

open Real Diameter250 PeakTail

theorem beta_lower {d t : ℕ} (ht : t ≤ 23) (hb : 0 < beta (d / 100) t) :
    0.00000001 ≤ beta (d / 100) t := by
  by_cases ht0 : t = 0
  · norm_num [PeakTail.beta, ht0]
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
  have h : beta (d / 100) t * t * 100000 + (50700 * t + 100005) =
      d * 1000 * ((t : ℝ) + 1) := by
    rw [PeakTail.beta, ite_eq_right ht0]
    field_simp
    ring
  have hlt : (50700 : ℝ) * t + 100005 < d * 1000 * ((t : ℝ) + 1) := by
    rw [← h]
    exact lt_add_of_pos_left _ (by positivity)
  have hn : 50700 * t + 100005 < d * 1000 * (t + 1) := by exact_mod_cast hlt
  have hstep := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hn)
  push_cast at hstep
  have hmax : (t : ℝ) ≤ 23 := by exact_mod_cast ht
  linarith only [hstep, h, mul_le_mul_of_nonneg_left hmax hb.le]

private theorem shift_size {n : ℕ} {δ : ℝ} (hn : Room n) (hδ : 0.56 ≤ δ) :
    4 * (n : ℝ) ^ (0.507 : ℝ) ≤ (n : ℝ) ^ δ := by
  have hlog : 4 ≤ (log (n : ℝ))^10 :=
    le_trans (by linarith only [hn.L]) (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  exact (mul_le_mul_of_nonneg_right hlog (rpow_pos_of_pos hn.pos _).le).trans
    (hn.power (by linarith only [hδ]))

theorem rates {n d : ℕ} {v : CostTrain.Column} {t : ℕ}
    (hn : Room n) (hδ : 0.56 ≤ (v.delta : ℝ) / 100)
    (hf : (d : ℝ) ≤ (n : ℝ) ^ (0.507 : ℝ))
    (ht : t ≤ 23) (hb : 0 < beta (v.delta / 100) t) :
    4 * d ≤ ⌊(n : ℝ) ^ ((v.delta : ℝ) / 100)⌋₊ ∧
    100000 / ((n : ℝ) - 1) ≤ beta (v.delta / 100) t * log n ∧
    0.00000001 ≤ beta (v.delta / 100) t := by
  have low := beta_lower ht hb
  refine ⟨?_, ?_, low⟩
  · rw [Nat.le_floor_iff (rpow_pos_of_pos hn.pos _).le]
    push_cast
    exact (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 4)).trans
      (shift_size hn hδ)
  · have hsize : (10000 : ℝ) ≤ n := by exact_mod_cast hn.size
    have hu : 100000 / ((n : ℝ) - 1) ≤ 100000 := by
      apply (div_le_iff₀ (sub_pos.mpr hn.one)).mpr
      linarith only [hsize]
    exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right low hn.plus.le, hn.long])

theorem cut {n : ℕ} {v : CostTrain.Column} (hn : Room n)
    (hδ : 0.56 ≤ (v.delta : ℝ) / 100) (F : ℝ) (hf : 0 ≤ F) :
    F ≤ 2 * (F / (n : ℝ) ^ ((v.delta : ℝ) / 100)) *
      ⌊(n : ℝ) ^ ((v.delta : ℝ) / 100)⌋₊ := by
  let x := (n : ℝ) ^ ((v.delta : ℝ) / 100)
  have hx : 2 ≤ x := by
    have h : 1 ≤ (n : ℝ) ^ (0.507 : ℝ) := one_le_rpow hn.one.le (by norm_num)
    exact le_trans (by linarith only [h]) (shift_size hn hδ)
  have hfloor : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one x, hx]
  have hx' : 0 < x := by linarith only [hx]
  calc
    F = F / x * x := (div_mul_cancel₀ _ hx'.ne').symm
    _ ≤ F / x * (2 * (⌊x⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left hfloor (by positivity)
    _ = 2 * (F / x) * (⌊x⌋₊ : ℝ) := by ring

end Six.CostTrialRates
end

section
/- Six/CostTrialConcentration.lean -/
/-!
Uniform concentration estimates for the independent training lists in
short-conjugates.tex, lines 1995–2011 and 3021–3056, with the parameters of
lines 3126–3149. After dividing by the number of samples, both variance
terms of PromoRetention.failed_count fit a single small error allowance.
-/

namespace Six.CostTrialConcentration

open Real

/-- The reclaim inequality forces the volume to be large compared with log n. -/
theorem scale {U V n : ℝ} {k : ℕ} (hL : 10^60 ≤ log n)
    (hk : (log n)^2 ≤ (k:ℝ)) (reclaim : 0.498*(k:ℝ)*log n ≤ U)
    (hu' : U ≤ 0.065*V) : 10^119*log n ≤ V := by
  have h₀ : 0 ≤ log n := by linarith only [hL]
  have hsize : ((10:ℝ)^60)^2 ≤ k :=
    (pow_le_pow_left₀ (by norm_num) hL 2).trans hk
  linarith only [mul_le_mul_of_nonneg_right hsize h₀, h₀, reclaim, hu']

/-- Bounds both the four narrow training losses and the wide probability
cost. The table has at most 23 tests in any column. -/
theorem concentration {U V n a : ℝ} {m l i : ℕ}
    (hL : 10^60 ≤ log n) (hu : 0 < U) (hu' : U ≤ 0.065*V)
    (hV : 10^119*log n ≤ V) (ha : 0.0069 ≤ a) (hm : m = ⌈U/(a*log n)⌉₊)
    (he : l ≤ m) (hi : i ≤ 23) :
    4 * (l:ℝ) * (2 * log n)^2 / (0.0001*V)^2 +
      (l:ℝ) * (2 * ((i:ℝ) * (2 * log n)))^2 / (0.0001*V)^2 ≤ (10:ℝ)^(-102:ℤ) := by
  have h₀ : 0 < log n := by linarith only [hL]
  have hv : 0 < V := by linarith only [hu, hu']
  have ha' : 0 < a := by linarith only [ha]
  have hl : (l:ℝ) * log n ≤ 10 * V := by
    have hc : (l:ℝ) ≤ U/(a*log n) + 1 := by
      apply (Nat.cast_le.mpr he).trans
      rw [hm]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hq : U/a ≤ 9.5 * V := by
      rw [div_le_iff₀ ha']
      linarith only [hu', hv, mul_le_mul_of_nonneg_left ha hv.le]
    have hprod := mul_le_mul_of_nonneg_right hc h₀.le
    rw [add_mul, one_mul, ← div_div, div_mul_cancel₀ _ h₀.ne'] at hprod
    linarith only [hprod, hq, hV, hv]
  have hi' : (i:ℝ)^2 ≤ 23^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg i) (by exact_mod_cast hi) _
  have hb := mul_le_mul_of_nonneg_right hi' (show 0 ≤ (l:ℝ)*(log n)^2 by positivity)
  rw [← add_div, div_le_iff₀ (by positivity)]
  norm_num
  linarith only [hb, mul_le_mul_of_nonneg_right hl h₀.le,
    mul_le_mul_of_nonneg_left hV hv.le, sq_nonneg V]

end Six.CostTrialConcentration
end

section
/- Six/CostTrialDivisor.lean -/
/-!
Uniform divisor bound for the prediction sums, paper.tex lines 3045–3056.
Use the existing divisor moment bound with k = 3,000,000.
-/
namespace Six.CostTrialDivisor

open Real Filter Diameter250 Babai.Alt.Decoder

theorem eventually_divisors :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ n →
      (d.divisors.card : ℝ) ≤ (n:ℝ)^(0.000001:ℝ) := by
  filter_upwards [eventually_log ((2 : ℝ)^3000000)] with n hn
  intro d hd
  rcases d.eq_zero_or_pos with h | h
  · subst d
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity
  have he : d.divisors = Factors.divisors d := by
    ext i
    rw [Nat.mem_divisors, Factors.mem h]
    exact and_iff_left h.ne'
  rw [he]
  exact Factors.divisor_bound h hd hn (by norm_num)

end Six.CostTrialDivisor
end

section
/- Six/CostTrialLimit.lean -/
/-!
The normalisation of the prediction estimate in paper.tex, lines
3045–3056. Both summands fit the same exponent. The added 0.00005
in the denominator absorbs the divisor count and all fixed factors.
-/

namespace Six.CostTrialLimit
open Real Diameter250 CyclePredict

private lemma constants {L : ℝ} (hl : 10^60 ≤ L) :
    3 * (1 + L) + 3^24 ≤ (10 : ℝ)^(-102 : ℤ) * L^10 := by
  have hp : 0 ≤ L := by linarith only [hl]
  have h9 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^60) hl 9
  have h10 := mul_le_mul_of_nonneg_right h9 hp
  rw [← pow_succ] at h10
  norm_num at h10 ⊢
  linarith only [hl, h10]

private lemma wide {x F δ y : ℝ} {a : ℕ} (hx : 1 ≤ x) (hF : 0 < F)
    (hf : F ≤ x^(0.507:ℝ)) (ha : a ≤ 23)
    (hy : 1 - δ - a * (δ - 0.507) ≤ y) :
    x * (3 * (F / x^δ)) ^ (a + 1) ≤ 3^24 * F * x^y := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hratio : F / x^δ ≤ x^((0.507:ℝ)-δ) := by
    rw [rpow_sub hp]
    exact div_le_div_of_nonneg_right hf (by positivity)
  have hr := pow_le_pow_left₀ (by positivity) hratio a
  have h3 : (3:ℝ)^(a+1) ≤ 3^24 := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    x * (3 * (F / x^δ)) ^ (a + 1) =
      3^(a+1) * F * (x^(1-δ) * (F / x^δ)^a) := by
        rw [mul_pow, pow_succ (F / x^δ), rpow_sub hp, rpow_one]
        ring
    _ ≤ 3^24 * F * (x^(1-δ) * (x^((0.507:ℝ)-δ))^a) := by gcongr
    _ ≤ 3^24 * F * x^y := by
      rw [← rpow_mul_natCast hp.le, ← rpow_add hp]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx
        (by linarith only [hy])) (by positivity)

theorem normalizer {n d a : ℕ} {u : Equiv.Perm (Fin n)} {δ : ℝ}
    (hn : Room n) (peak : Peak u d)
    (hf : ((colour u d).card:ℝ) ≤ (n:ℝ)^(0.507:ℝ)) (ha : a ≤ 23)
    (hd : (d.divisors.card:ℝ) ≤ (n:ℝ)^(0.000001:ℝ)) :
    PromoHistories.limit u d a ((colour u d).card / (n:ℝ)^δ) /
      exp (log (colour u d).card +
         (max 0 (1-δ-a*(δ-0.507))+0.00005)*log n) ≤ (10:ℝ)^(-102:ℤ) := by
  let F := ((colour u d).card : ℝ)
  let y := max 0 (1-δ-a*(δ-0.507))
  have hy : 0 ≤ y := le_max_left _ _
  have hp := hn.pos
  have hl := hn.plus
  have hF : 0 < F := Nat.cast_pos.mpr (Finset.card_pos.mpr peak.positive)
  have hw := wide (δ := δ) hn.one.le hF hf ha
    (show 1-δ-a*(δ-0.507) ≤ y + 0.000001 by
      have : 1-δ-a*(δ-0.507) ≤ y := le_max_right _ _
      linarith)
  have hd' : (d.divisors.card:ℝ) ≤ (n:ℝ)^(y + 0.000001) :=
    hd.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
  have hpow := hn.power (x := y + 0.000001) (y := y + 0.00005) (by linarith)
  rw [div_le_iff₀ (exp_pos _)]
  unfold PromoHistories.limit
  rw [Fintype.card_fin, exp_add, exp_log hF, mul_comm (y + 0.00005),
    ← rpow_def_of_pos hp]
  calc
    _ ≤ 3 * (F * (1 + log (n:ℝ)) * (n:ℝ)^(y + 0.000001)) +
         3^24 * F * (n:ℝ)^(y + 0.000001) := by
         apply add_le_add _ hw
         exact mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_left hd' (by positivity)) (by norm_num)
    _ = (3 * (1 + log (n:ℝ)) + 3^24) * (F * (n:ℝ)^(y + 0.000001)) := by ring
    _ ≤ ((10:ℝ)^(-102:ℤ) * log (n:ℝ)^10) * (F * (n:ℝ)^(y + 0.000001)) :=
      mul_le_mul_of_nonneg_right (constants hn.long) (by positivity)
    _ = (10:ℝ)^(-102:ℤ) * (F * (log (n:ℝ)^10 * (n:ℝ)^(y + 0.000001))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hF.le)
      (by positivity)

end Six.CostTrialLimit
end

section
/- Six/TrainingFactory.lean -/
/-! The actual rank selector and finite error bound in the training
construction, short-conjugates.tex lines 3011–3076 and 3102–3149. -/

noncomputable section
namespace Six.Training
open Real Finset Babai.Alt Diameter250
open PromoMass PromoHistories CyclePredict PromoCert PromoRetention
open PromoStrong PromoKernel PromoSuccess PromoTrials MomentTraining
open scoped Classical

variable {n d D t w h m : ℕ} {u : A n} [Nonempty (colour u.val d)]
  {W : Finset (A n)} {V U : ℝ}

private theorem smooth_cost (hn : Room n) {α : ℝ} (ha : 0.007 < α) :
    100000/((n:ℝ)-1) ≤ α*log n := by
  have hsize : (10000:ℝ) ≤ n := by exact_mod_cast hn.size
  apply le_trans (b:=100000)
  · rw [div_le_iff₀ (sub_pos.mpr hn.one)]
    linarith only [hsize]
  linarith only [hn.long,mul_le_mul_of_nonneg_right ha.le hn.plus.le]

private theorem closed_image (sym : ∀ g ∈ W, g⁻¹ ∈ W) :
    ∀ g ∈ W.image Subtype.val, g.symm ∈ W.image Subtype.val := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  exact mem_image.mpr ⟨a⁻¹,sym a ha,rfl⟩

theorem selected_plan [NeZero n] (hn : Room n)
    (best : Peak u.val d) (hD : 4*d ≤ D) (hd : 0 < D)
    (sym : ∀ g ∈ W, g⁻¹ ∈ W)
    (images : ∀ {i : ℕ} (y : Fin i → Fin n),
      log (peak (colour u.val d) W y).card ≤ U)
    (hV : 0 < V) (hs : 100000/((n:ℝ)-1) ≤ V)
    (hw : U / (0.9999 * V) ≤ (↑(w+1:ℕ) : ℝ)) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X)
        (P : Setup u.val d X D (2*h+t*w) t w h m),
      P.e = Function.Embedding.subtype (fun j => j ∈ colour u.val d) ∧
      P.B = W.image Subtype.val ∧ P.N = (n:ℝ) ∧ (∀ i, P.σ i = u.val ^ i.val) ∧
      (∀ i x, (P.τ i x).val = (u.val ^ i.val) x) ∧
      0.00001*(colour u.val d).card ≤ (Fintype.card X:ℝ) ∧
      (∀ A i x, ∃ y, P.select A y = P.τ i (P.select A x)) ∧ Coverage P hd V := by
  obtain ⟨X,fin,ne,P,e,B,N,σ,τ,size,choice⟩ :=
    CostTrialPlan.plan (D:=D) (t:=t) (w:=w) (h:=h) (m:=m) best (W.image Subtype.val)
  rcases choice with ⟨ht,small⟩ | ⟨ht,full,stable⟩
  · have hB : ∀ g ∈ P.B, g.symm ∈ P.B := B.symm ▸ closed_image sym
    have hi (y : Fin (w+1) → Fin n) : log (PromoInsert.imagesIn P.e P.B y).card ≤ U := by
      rw [e,B]
      exact images y
    have hN : 1 < P.N := by rw [N]; exact hn.one
    obtain ⟨sel,stable,cover⟩ := PromoStrong.wide_trials P best.pos hD σ τ hN small ht hB
      (one_lt_exp_iff.mpr hV)
      (by rw [log_exp]; exact hw) (by rw [log_exp,N]; exact hs) hi
    rw [log_exp] at cover
    exact ⟨X,fin,ne,{P with select := sel},e,B,N,σ,τ,size,stable,cover⟩
  · exact ⟨X,fin,ne,P,e,B,N,σ,τ,size,stable,CostTrialZero.zero P hd ht full τ V⟩

omit [Nonempty (colour u.val d)] in
theorem error_bound {v : CostTrain.Column} {b : CostTrainRow.Row} {l : ℕ}
    (hn : Room n) (best : Peak u.val d) (paid : CostTrain.Valid v b)
    (hf : ((colour u.val d).card:ℝ) ≤ (n:ℝ)^(0.507:ℝ))
    (divs : (d.divisors.card:ℝ) ≤ (n:ℝ)^(0.000001:ℝ))
    (hU : 0 < U) (hu : U ≤ 0.065*V) (hV : 10^119*log n ≤ V)
    (hm : m = ⌈U/(CostTrain.rate b * log n)⌉₊) (hl : l ≤ m) :
    let δ := (v.delta:ℝ)/100
    error n ((colour u.val d).card/(n:ℝ)^δ)
      ((max 0 (1-δ-v.i*(δ-0.507))+0.00005)*log n) (0.0001*V) u.val d l v.i ≤ (10:ℝ)^(-100:ℤ) := by
  intro δ
  have ha : 0.0069 ≤ CostTrain.rate b := by
    unfold CostTrain.rate CostTrainRow.a
    linarith only [paid.row.alpha_low]
  have hi := paid.tail.index.trans paid.tail.count
  exact (add_le_add (CostTrialConcentration.concentration hn.long hU hu hV ha hm hl hi)
    (CostTrialLimit.normalizer (δ:=δ) hn best hf hi divs)).trans (by norm_num)

theorem samples (room : Room n)
    (divs : ∀ d : ℕ, d ≤ n → (d.divisors.card : ℝ) ≤ (n:ℝ)^(0.000001:ℝ)) : Samples n := by
  intro _ u d _ v b k W F U _ _ paid hδ _ best maxF _ hW sym images reclaim hk _
  let δ := (v.delta:ℝ)/100
  let β := PeakTail.beta δ v.t
  let α := CostTrainRow.alpha (b.c/1000) (b.p/10000) (b.out/100)
  let D := ⌊(n:ℝ)^δ⌋₊
  let V := log (W.card:ℝ)
  let ε := 0.0001*V
  let m := ⌈U/(CostTrain.rate b * log n)⌉₊
  let h := min m ⌈2*U/((0.500001-PeakTail.W δ v.t v.i)*log n)⌉₊
  let l := m-h
  let w := ⌈U / (0.9999*β*log n)⌉₊
  let Δ := (F.card:ℝ)/(n:ℝ)^δ
  let B := (max 0 (1-δ-v.i*(δ-0.507))+0.00005)*log n
  have hl := room.plus
  have hp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hU : 0 < U := lt_of_lt_of_le (by positivity) reclaim
  have hV : 0 < V := pos_of_mul_pos_right hU paid.xi_pos.le
  have hε : 0 < ε := mul_pos (by norm_num) hV
  have hu : U ≤ 0.065*V := mul_le_mul_of_nonneg_right paid.xi_lt.le hV.le
  have hα : 0 < α := lt_trans (by norm_num) paid.row.alpha_low
  have hβ : 0 < β := paid.tail.beta_pos
  have dm : (d:ℝ) ≤ (n:ℝ)^(0.507:ℝ) := (Nat.cast_le.mpr best.length).trans maxF
  obtain ⟨hD,hs,_⟩ := CostTrialRates.rates room hδ dm paid.tail.count hβ
  have hd : 0 < D := lt_of_lt_of_le (Nat.mul_pos (by decide) best.pos) hD
  have cut : (F.card:ℝ) ≤ 2 * Δ * D :=
    CostTrialRates.cut room hδ F.card (by positivity)
  have hΔ : 0 ≤ Δ := by unfold Δ; positivity
  have ht : 0 < h := by
    have hp := paid.tail.a_pos
    have sub : 0 < 0.500001-PeakTail.W δ v.t v.i := sub_pos.mpr paid.tail.W_lt
    exact lt_min (Nat.ceil_pos.mpr (by positivity)) (Nat.ceil_pos.mpr (by positivity))
  have hm : h ≤ m := min_le_left _ _
  have len : h+l=m := Nat.add_sub_of_le hm
  have hw : U / (0.9999 * (β * log n)) ≤ (↑(w+1:ℕ) : ℝ) := by
    rw [← mul_assoc]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ w))
  have narrow : U / (0.9999 * (α * log n)) ≤ (↑(m+1:ℕ) : ℝ) := by
    rw [← mul_assoc]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ m))
  have count {k : ℕ} (x : Fin k → Fin n) : log (peak F W x).card ≤ U := by
    by_cases he : (peak F W x).card = 0
    · rw [he,Nat.cast_zero,log_zero]
      exact hU.le
    exact (log_le_iff_le_exp (by positivity)).mpr (images x)
  obtain ⟨X,fin,ne,P,e,Ball,N,σ,τ,size,stable,ok⟩ :=
    selected_plan (t:=v.t) (m:=m) (h:=h) room best hD hd sym count (mul_pos hβ hl) hs hw
  have counts {k : ℕ} (x : Fin k → Fin n) :
      log (PromoInsert.imagesIn P.e P.B x).card ≤ U := by
    rw [e,Ball]
    exact count x
  have hB : ∀ g ∈ P.B, g.symm ∈ P.B := Ball.symm ▸ closed_image sym
  have neB : P.B.Nonempty := Ball.symm ▸ hW.image Subtype.val
  have dn : F.card ≤ n := by simpa using F.card_le_univ
  have hN : 1 < P.N := N.symm ▸ room.one
  have hc : (F.card:ℝ) ≤ P.N := N.symm ▸ Nat.cast_le.mpr dn
  have div := divs d (best.length.trans dn)
  have scale := CostTrialConcentration.scale room.long hk reclaim hu
  have err : error P.N Δ B ε u.val d l v.i ≤ (10:ℝ)^(-100:ℤ) := by
    rw [N]
    exact error_bound room best paid maxF div hU hu scale (m:=m) rfl (Nat.sub_le _ _)
  let K := allowance U P.N ε m h l
  let G := (draws P).filter ((actual P).Good len v.i F.card B (β*log n) K ε (Equiv.refl _))
  have large : (10:ℝ)^(-100:ℤ) * (draws P).card ≤ (G.card:ℝ) :=
    retention P σ τ best hd cut hΔ stable len ht paid.tail.index hN hc hB hε hU.le counts ok err
  have pos : 0 < (draws P).card := by
    have h₁ := card_pos.mpr neB
    have h₂ := card_pos.mpr best.positive
    rw [draws_card]
    positivity
  have ready : G.Nonempty := by
    apply card_pos.mp
    exact (Nat.cast_pos (α:=ℝ)).mp (lt_of_lt_of_le (by positivity) large)
  have success := PeakFinal.success P room best div maxF paid.tail.count paid.tail.zero (β:=β)
    (fun _ => rfl) σ τ hN (fun x => by rw [e]; rfl) stable hB neB hd cut hc len ht
    paid.tail.index hU.le hε counts (fun _ _ => counts) hα narrow
    (by rw [N]; exact smooth_cost room paid.row.alpha_low) (fun _ => err) ok G rfl ready
  refine ⟨{
    X := X, D := D, s := 2*h+v.t*w, w := w, h := h, l := l, m := m, P := P,
    β := B, δ := β*log n, K := K, J := ε, first := 1/(n:ℝ)^α,
    second := 1/exp (v.t * (β*log n)), G := G,
    shift := rfl, steps := σ, ball := Ball, letters := e, mass := hN, level := rfl,
    initial := rfl, wide := le_rfl, len := len, total := rfl, fee := ?_, overhead := ?_,
    last := le_rfl, size := size, sub := filter_subset _ _, portion := large, ready := ready,
    keep := fun _ y => (mem_filter.mp y).2, success := success }⟩
  · dsimp only [B,PeakTail.W,β,δ]
    exact le_of_eq (by ring)
  · unfold K
    rw [N]

/-- Every applicable entry of the training table admits its actual
finite experiment once n is sufficiently large. -/
theorem eventually_samples : ∀ᶠ n : ℕ in Filter.atTop, Samples n := by
  filter_upwards [eventually_room,CostTrialDivisor.eventually_divisors] with n hn hd
  exact samples hn hd

end Six.Training
#print axioms Six.Training.eventually_samples
end
end
