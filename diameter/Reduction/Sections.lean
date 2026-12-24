import Reduction.Orbits

noncomputable section -- Babai.ShiftPhase
/-! Data for a call of the routing recursion and their conjugates. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

abbrev shifted (B : Finset (A n)) (v : A n) := B.image (back v)

def resample (μ : Law B) (v : A n) : Law (shifted B v) :=
  μ.push (back v) (fun _ h => mem_image_of_mem _ h)

lemma back_val (v g : A n) (x : Fin n) : v.val ((back v g).val x) = g.val (v.val x) :=
  (back_at.mp (rfl : (back v g).val x = (back v g).val x)).symm

lemma Kernel.shift (k : Kernel μ D q) (v : A n) :
    Kernel (resample μ v) (Many.back D v.val) q := by
  refine ⟨by rw [Many.back_card];exact k.large,?_,?_,?_,?_⟩
  · intro w hw x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
    rw [Many.back_mem,back_val]
    exact k.keeps _ hg _ (Many.back_mem.mp hx)
  · intro x hx y hy
    rw [Many.back_card,resample,Law.prob_push]
    simp_rw [back_at]
    exact k.lower _ (Many.back_mem.mp hx) _ (Many.back_mem.mp hy)
  · intro x hx y
    rw [Many.back_card,resample,Law.prob_push]
    simp_rw [back_at]
    exact k.upper _ (Many.back_mem.mp hx) _
  intro x hx y hy ne a b
  rw [Many.back_card,resample,Law.prob_push]
  simp_rw [back_at]
  exact k.pair _ (Many.back_mem.mp hx) _ (Many.back_mem.mp hy) (v.val.injective.ne ne) _ _

def Phase (S : Finset (A n)) (R q : ℝ) (D P : Finset (Fin n)) : Prop :=
  DenseSet D q ∧ ∃ (B : Finset (A n)) (μ : Law B) (g : A n),
    Kernel μ D q ∧ B ⊆ ball S R ∧ fixes B P ∧ g ∈ ball S R ∧ P ⊆ fixed g ∧
    (∀ x ∈ D, g.val x ∈ D) ∧ q^960 ≤ ((D ∩ fixed g).card:ℝ) ∧ ((fixed g).card:ℝ) ≤ q^990

lemma Phase.shift (a : Phase S R q D F) (b : R ≤ r) (p : 0 ≤ R)
    (hv : v ∈ ball S s) (hs : 0 ≤ s) (h : P ⊆ Many.back F v.val) :
    Phase S (r+2*s) q (Many.back D v.val) P := by
  obtain ⟨d,B,μ,g,k,m,f,w,fix,j,l,z⟩ := a
  refine ⟨by unfold DenseSet;rw [Many.back_card];exact d,
    shifted B v,resample μ v,back v g,k.shift _,?_,?_,
    back_length hs (p.trans b) hv (ball_mono b w),?_,?_,?_,by rwa [back_card]⟩
  · intro u hu
    obtain ⟨u,mem,rfl⟩ := mem_image.mp hu
    exact back_length hs (p.trans b) hv (ball_mono b (m mem))
  · intro u hu x hx
    obtain ⟨u,mem,rfl⟩ := mem_image.mp hu
    exact back_at.mpr (f _ mem _ (Many.back_mem.mp (h hx)))
  · exact fun x hx => back_fixed.mpr (fix (Many.back_mem.mp (h hx)))
  · intro x hx
    rw [Many.back_mem,back_val]
    exact j _ (Many.back_mem.mp hx)
  have eq : Many.back D v.val ∩ fixed (back v g) = Many.back (D ∩ fixed g) v.val := by
    ext;simp only [mem_inter,Many.back_mem,back_fixed]
  rwa [eq,Many.back_card]

end Babai.Alt.Blocks
end

noncomputable section -- Babai.Escape
/-! Control the loss of active letters when preparing a new call. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

namespace Kernel
variable (u : Kernel μ D q) (t : Size n q)
include u

lemma inside (hv : v ∈ B) : Many.back D v.val = D := by
  symm
  exact eq_of_subset_of_card_le (fun _ h => Many.back_mem.mpr (u.keeps _ hv _ h))
    Many.back_card.le

lemma kept (hv : v ∈ B) (gD : ∀ x ∈ D, g.val x ∈ D) (hx : x ∈ D) :
    (back v g).val x ∈ D := by
  rw [← u.inside hv,Many.back_mem,back_val]
  exact gD _ (u.keeps _ hv _ hx)

include t

lemma rate : 2/(D.card:ℝ) ≤ 4/(n:ℝ) := by
  have d := u.large
  have p := t.large.pos
  rw [div_le_div_iff₀ (by linarith) p]
  linarith

lemma chance (hx : x ∈ D) (W : Finset (Fin n)) :
    μ.prob (fun v => v.val x ∈ W) ≤ W.card*(4/(n:ℝ)) := by
  exact μ.union_bound W (fun z v => v.val x = z) (fun v _ h => ⟨_,h,rfl⟩)
    (fun z _ => (u.upper _ hx z).trans ((div_le_div_of_nonneg_right
      (by linarith only [t.small 14]) (by positivity)).trans (u.rate t)))

lemma escapes (hw : DenseSet W q) (hx : x ∈ D)
    (gD : ∀ j ∈ D, g.val j ∈ D) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    μ.prob (fun v => (back v g).val x ∉ W) ≤ 8*(q^6)⁻¹ := by
  let E := (D ∩ Wᶜ).erase x
  have a : μ.prob (fun v => (back v g).val x ∈ E) ≤ E.card*(4/(n:ℝ)) := by
    apply μ.union_bound E (fun z v => (back v g).val x = z) (fun v _ e => ⟨_,e,rfl⟩)
    intro z hz
    obtain ⟨ne,m⟩ := mem_erase.mp hz
    exact (u.other t hx (mem_inter.mp m).1 ne.symm g).trans (u.rate t)
  have b : μ.prob (fun v => (back v g).val x ∉ W) ≤
      μ.prob (fun v => v.val x ∈ fixed g) + μ.prob (fun v => (back v g).val x ∈ E) := by
    apply μ.split_le
    intro v hv off
    by_cases e : (back v g).val x = x
    · exact Or.inl (mem_fixed.mpr (back_at.mp e))
    exact Or.inr (mem_erase.mpr ⟨e,mem_inter.mpr ⟨u.kept hv gD hx,mem_compl.mpr off⟩⟩)
  have c : (E.card:ℝ) ≤ (q^6)⁻¹*n :=
    (Nat.cast_le.mpr (card_le_card ((erase_subset _ _).trans inter_subset_right))).trans hw.lost
  have d : ((fixed g).card:ℝ) ≤ (q^6)⁻¹*n := by
    rw [←t.total]
    apply hi.trans
    have := t.pos
    field_simp
    exact one_le_pow₀ t.one
  apply b.trans
  apply le_trans (add_le_add (u.chance t hx _) a)
  have np := t.large.pos
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right d
    (by positivity : 0 ≤ 4/(n:ℝ))) (mul_le_mul_of_nonneg_right c (by positivity)))
  field_simp
  exact le_of_eq (by ring)

end Kernel
end Babai.Alt.Blocks
end

noncomputable section -- Babai.Reserves
/-! Absolute reserve of common fixed labels still in the current orbit. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

def allowance (F : Finset (Fin n)) (q : ℝ) := (F.card:ℝ)*(q^2)⁻¹

def Reserve (q : ℝ) (F D : Finset (Fin n)) (k : ℕ) :=
  (F.card:ℝ)/2 + k*allowance F q ≤ ((F ∩ D).card:ℝ)

lemma reserve_full (t : Size n q) (hk : (k:ℝ) ≤ q) : Reserve q F univ k := by
  unfold Reserve allowance
  rw [inter_univ]
  have h := t.pos
  have z : (k:ℝ)*(q^2)⁻¹ ≤ 1/2 := by
    field_simp
    linarith only [hk,t.step (by decide : 1 < 2),t.big]
  linarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) F.card)]

lemma Reserve.mono (h : Reserve q F D k) (l : m ≤ k) : Reserve q F D m := by
  have a : 0 ≤ allowance F q := by unfold allowance;positivity
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) a)).trans h

lemma Reserve.many (h : Reserve q F D k) (t : Size n q) (f : q^730 ≤ (F.card:ℝ)) :
    q^729 ≤ ((F ∩ D).card:ℝ) := by
  have e := h.mono (Nat.zero_le _)
  unfold Reserve at e
  rw [Nat.cast_zero,zero_mul,add_zero] at e
  linarith only [e,f,t.step (by decide : 729 < 730),pow_pos t.pos 729]

def leftOut (F D W : Finset (Fin n)) (v : A n) :=
  (F ∩ D).filter fun x => v.val x ∉ W

lemma Reserve.next (h : Reserve q F D k) (l : m < k) (small : ((leftOut F D W v).card:ℝ) ≤
    allowance F q) : Reserve q F (Many.back W v.val) m := by
  have e := h.mono (show m+1 ≤ k from l)
  have a : F ∩ D ⊆ (F ∩ Many.back W v.val) ∪ leftOut F D W v := by
    intro x hx
    by_cases c : v.val x ∈ W
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1,Many.back_mem.mpr c⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,c⟩)
  have u : ((F ∩ D).card:ℝ) ≤ (F ∩ Many.back W v.val).card + (leftOut F D W v).card := by
    exact_mod_cast (card_le_card a).trans (card_union_le _ _)
  unfold Reserve at *
  rw [Nat.cast_succ] at e
  linarith only [small,u,e]

lemma few_lost (t : Size n q) (u : Kernel μ D q) (hw : DenseSet W q)
    (gD : ∀ j ∈ D, g.val j ∈ D) (hi : ((fixed g).card:ℝ) ≤ q^990)
    (f : q^730 ≤ (F.card:ℝ)) :
    μ.prob (fun v => ¬((leftOut F D W (back v g)).card:ℝ) ≤ allowance F q) ≤ 1/100 := by
  have m := μ.markov (P:=fun v => ¬((leftOut F D W (back v g)).card:ℝ) ≤ allowance F q)
    (r:=allowance F q) (f:=fun v => ((leftOut F D W (back v g)).card:ℝ))
    (fun _ _ => by positivity) (fun _ _ h => (lt_of_not_ge h).le)
  unfold leftOut at m
  rw [μ.mean_count (F ∩ D) (fun x v => (back v g).val x ∉ W)] at m
  have p := t.pos
  have z := (pow_pos p _).trans_le f
  have a : 0 < allowance F q := by unfold allowance;positivity
  apply le_of_mul_le_mul_left _ a
  apply m.trans
  apply le_trans (sum_le_card_nsmul _ _ _ (fun x hx => u.escapes t hw (mem_inter.mp hx).2 gD hi))
  rw [nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card inter_subset_left)) (by positivity))
  unfold allowance
  field_simp
  linarith only [t.sliver (by decide : 0 < 4)]

end Babai.Alt.Blocks
end

noncomputable section -- Babai.Quadratic
/-! Counting-measure quadratic forms for a general finite action. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X]

def energy (f : X → ℝ) := ∑ x, (f x)^2

def pairing (f h : X → ℝ) := ∑ x, f x * h x

def centered (f : X → ℝ) : Prop := ∑ x, f x = 0

theorem energy_nonneg (f : X → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem coord_sq (f : X → ℝ) (x : X) : f x^2 ≤ energy f :=
  single_le_sum (f:=fun y => (f y)^2) (fun _ _ => sq_nonneg _) (mem_univ x)

lemma energy_zero {f : X → ℝ} (h : energy f = 0) : f = 0 := by
  ext x
  have := coord_sq f x
  simp only [Pi.zero_apply]
  nlinarith

lemma pairing_self (f : X → ℝ) : pairing f f = energy f := by
  simp [pairing,energy,sq]

lemma pairing_sq (f g : X → ℝ) : pairing f g ^ 2 ≤ energy f * energy g :=
  sum_mul_sq_le_sq_mul_sq _ _ _

lemma energy_scale (a : ℝ) (f : X → ℝ) :
    energy (fun x => a*f x) = a^2 * energy f := by
  simp only [energy,mul_pow,mul_sum]

lemma energy_sum (f g : X → ℝ) (t : ℝ) :
    energy (fun x => f x + t*g x) = energy f + 2*t*pairing f g + t^2*energy g := by
  simp only [energy,pairing,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem centered.add_multiple {f g : X → ℝ} (hf : centered f) (hg : centered g) (t : ℝ) :
    centered (fun x => f x + t*g x) := by
  unfold centered at *
  rw [sum_add_distrib,← mul_sum,hf,hg,mul_zero,add_zero]

lemma sum_sq_le (f : X → ℝ) : (∑ x, f x)^2 ≤ (Fintype.card X:ℝ)*energy f := by
  simpa [energy] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f

lemma Law.jensen (μ : Law B) (f : G → ℝ) :
    μ.mean f ^ 2 ≤ μ.mean (fun x => (f x)^2) := by
  have t := μ.lower (fun x => (f x)^2 - (2*μ.mean f)*f x + μ.mean f^2) 0
    (fun x _ => by nlinarith [sq_nonneg (f x - μ.mean f)])
  rw [μ.mean_add (fun x => (f x)^2 - (2*μ.mean f)*f x) (fun _ => μ.mean f^2),
    μ.mean_sub,μ.scale,μ.const] at t
  linarith

namespace Law
variable [Group G] [MulAction G X] (μ : Law B)

omit [Fintype X] in
lemma act_linear (f g : X → ℝ) (a : ℝ) :
    μ.act (fun x => f x + a*g x) = fun x => μ.act f x + a*μ.act g x := by
  ext x
  unfold act
  rw [mean_add,scale]

lemma act_sum (f : X → ℝ) : ∑ x, μ.act f x = ∑ x, f x := by
  unfold act
  rw [← μ.linear_sum univ (fun x g => f (g • x))]
  exact (μ.congr (g:=fun _ => ∑ x, f x)
    (fun g _ => Equiv.sum_comp (MulAction.toPerm g) f)).trans (μ.const _)

lemma act_centered {f : X → ℝ} (h : centered f) : centered (μ.act f) :=
  (μ.act_sum f).trans h

lemma act_energy (f : X → ℝ) : energy (μ.act f) ≤ energy f := by
  exact (sum_le_sum (s:=univ) (fun x _ => μ.jensen (fun g => f (g • x)))).trans_eq
    (μ.act_sum (fun x => f x^2))

/-- A bound on the squared norm on mean-zero functions. -/
def Damps (μ : Law B) (X : Type*) [Fintype X] [MulAction G X] (a : ℝ) : Prop :=
  ∀ f : X → ℝ, centered f → energy (μ.act f) ≤ a * energy f

variable {μ} {ν : Law C}

lemma Damps.mono (h : μ.Damps X a) (ha : a ≤ b) : μ.Damps X b :=
  fun f hf => (h f hf).trans (mul_le_mul_of_nonneg_right ha (energy_nonneg _))

lemma Damps.product {T : Finset G} (h : μ.Damps X a) (h' : ν.Damps X b)
    (pos : 0 ≤ b) (len : ∀ g ∈ B, ∀ k ∈ C, g*k ∈ T) :
    (μ.product ν len).Damps X (b*a) := by
  intro f hf
  rw [product_act,mul_assoc]
  exact (h' _ (μ.act_centered hf)).trans (mul_le_mul_of_nonneg_left (h f hf) pos)

lemma Damps.right {T : Finset G} (h : μ.Damps X a) (ν : Law C)
    (len : ∀ g ∈ B, ∀ k ∈ C, g*k ∈ T) :
    (μ.product ν len).Damps X a := by
  intro f hf
  rw [product_act]
  exact (ν.act_energy _).trans (h f hf)

end Law
end Babai
end

noncomputable section -- Babai.Damping
/-! The two directions between tuple probabilities and squared norm bounds. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
variable [Group G] [Fintype X] [MulAction G X] {μ : Law B} {ν : Law C}

lemma act_matrix [DecidableEq X] (μ : Law B) (f : X → ℝ) (x : X) :
    μ.act f x = ∑ y, μ.mean (fun g => if g • x = y then 1 else 0) * f y := by
  have h : μ.act f x = μ.mean (fun g => ∑ y, f y * (if g • x = y then 1 else 0)) := by
    apply μ.congr
    intro g _
    simp
  rw [h,μ.linear_sum univ (fun y g => f y * (if g • x = y then 1 else 0))]
  exact sum_congr rfl fun y _ =>
    (μ.scale (f y) _).trans (mul_comm _ _)

lemma Mixes.centered_sq (hm : μ.Mixes X ε) (f : X → ℝ) (hf : centered f) (x : X) :
    (μ.act f x)^2 ≤ ε^2 * (Fintype.card X:ℝ)⁻¹ * energy f := by
  classical
  let N := (Fintype.card X:ℝ)
  have : Nonempty X := ⟨x⟩
  have np : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let t := fun y : X => μ.mean (fun g => if g • x = y then 1 else 0) - N⁻¹
  have hl : μ.act f x = pairing t f := by
    unfold centered at hf
    rw [act_matrix,pairing]
    simp only [t,sub_mul,sum_sub_distrib,← mul_sum,hf,mul_zero,sub_zero]
  have hu : energy t ≤ ε^2 * N⁻¹ := by
    have p : ∀ y, (t y)^2 ≤ (ε*N⁻¹)^2 := by
      intro y
      rw [← sq_abs (t y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (mixes_iff.mp hm x y) 2
    have h := sum_le_sum (s:=univ) (fun y _ => p y)
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    exact h.trans_eq (show N * (ε*N⁻¹)^2 = ε^2 * N⁻¹ by field_simp)
  rw [hl]
  exact (pairing_sq t f).trans (mul_le_mul_of_nonneg_right hu (energy_nonneg _))

theorem Mixes.damps (hm : μ.Mixes X ε) : μ.Damps X (ε^2) := by
  intro f hf
  by_cases hn : Nonempty X
  · have p : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    have e := sum_le_sum (s:=univ) (fun x _ => hm.centered_sq f hf x)
    rw [sum_const,card_univ,nsmul_eq_mul] at e
    apply e.trans_eq
    field_simp
  have em := not_nonempty_iff.mp hn
  simp [energy]

lemma Damps.mixes [Nonempty X] (h : μ.Damps X a) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (le : a ≤ (ε * (Fintype.card X:ℝ)⁻¹)^2) : μ.Mixes X ε := by
  classical
  have hp : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply mixes_iff.mpr
  intro x y
  let t := (Fintype.card X:ℝ)⁻¹
  let f := fun z : X => (if z = y then (1:ℝ) else 0) - t
  have c : centered f := by
    simp [f,centered,t,hp.ne']
  have one : energy f ≤ 1 := by
    have b := energy_sum (fun z : X => if z = y then 1 else 0)
      (fun _ => 1) (-t)
    have e : energy (fun z : X => if z = y then 1 else 0) = 1 := by
      simp [energy,ite_pow]
    have eq : energy f = 1 + 2*(-t)*1 + (-t)^2*(Fintype.card X:ℝ) := by
      simpa [f,sub_eq_add_neg,e,pairing,show energy (fun _ : X => 1) =
        (Fintype.card X:ℝ) by simp [energy]] using b
    have hn : t * (Fintype.card X:ℝ) = 1 := inv_mul_cancel₀ hp.ne'
    have tp : 0 ≤ t := inv_nonneg.mpr hp.le
    nlinarith [congrArg (t * ·) hn]
  have q := (coord_sq (μ.act f) x).trans ((h f c).trans
    ((mul_le_of_le_one_right ha one).trans le))
  have e : μ.act f x = μ.mean (fun g => if g • x = y then 1 else 0) - t := by
    unfold act f
    rw [mean_sub,μ.const]
  rw [e] at q
  exact abs_le_of_sq_le_sq q (by positivity)

end Law
end Babai
end

noncomputable section -- Babai.Rayleigh
/-! A largest singular vector on mean-zero functions, via a finite
quadratic variational argument. No reversibility assumption occurs. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X]

lemma energy_continuous : Continuous (energy (X:=X)) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)

lemma compact_centered :
    IsCompact {f : X → ℝ | centered f ∧ energy f = 1} := by
  have cube : IsCompact {f : X → ℝ | ∀ i, f i ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  refine cube.of_isClosed_subset ?_ ?_
  · have h : Continuous (fun f : X → ℝ => ∑ i, f i) :=
      continuous_finsetSum _ (fun i _ => continuous_apply i)
    exact (isClosed_eq h continuous_const).inter (isClosed_eq energy_continuous continuous_const)
  intro f hf i
  have h := coord_sq f i
  rw [hf.2] at h
  exact abs_le.mp (abs_le_of_sq_le_sq (by rw [one_pow];exact h) zero_le_one)

lemma linear_term (hb : 0 ≤ b) (h : ∀ t : ℝ, 2*t*a ≤ t^2*b) : a = 0 := by
  by_contra ne
  have p := sq_pos_of_ne_zero ne
  have d := h (a/(b+1))
  field_simp at d
  nlinarith only [p,d,mul_nonneg p.le hb]

namespace Law
variable [Group G] [MulAction G X] {μ : Law B}

omit [Fintype X] in
lemma act_continuous (μ : Law B) : Continuous (μ.act (X:=X)) := by
  apply continuous_pi
  intro x
  simp only [act,μ.weighted]
  exact continuous_finsetSum _ (fun g _ => continuous_const.mul (continuous_apply _))

lemma normalize (f : X → ℝ) (hf : centered f) (hp : 0 < energy f) :
    centered (fun x => (√(energy f))⁻¹*f x) ∧
    energy (fun x => (√(energy f))⁻¹*f x) = 1 := by
  constructor
  · unfold centered at *
    rw [← mul_sum,hf,mul_zero]
  rw [energy_scale,inv_pow,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

lemma max_damps {f : X → ℝ}
    (hm : ∀ h : X → ℝ, centered h → energy h = 1 → energy (μ.act h) ≤ energy (μ.act f)) :
    μ.Damps X (energy (μ.act f)) := by
  intro h hh
  rcases (energy_nonneg h).eq_or_lt with e|e
  · apply (μ.act_energy h).trans
    rw [← e,mul_zero]
  obtain ⟨ha,hb⟩ := normalize h hh e
  have le := hm _ ha hb
  have eq : μ.act (fun x => (√(energy h))⁻¹ * h x) =
      fun x => (√(energy h))⁻¹ * μ.act h x :=
    funext fun x => μ.scale _ (fun g => h (g • x))
  rw [eq,energy_scale,inv_pow,sq_sqrt e.le,inv_mul_le_iff₀ e,mul_comm] at le
  exact le

lemma extremal (bad : ¬ μ.Damps X a) :
    ∃ f : X → ℝ, centered f ∧ energy f = 1 ∧ a < energy (μ.act f) ∧
      μ.Damps X (energy (μ.act f)) := by
  have ne : {f : X → ℝ | centered f ∧ energy f = 1}.Nonempty := by
    unfold Damps at bad
    push Not at bad
    obtain ⟨f,hf,he⟩ := bad
    have hp : 0 < energy f := by
      rcases (energy_nonneg f).eq_or_lt with e|e
      · have y := μ.act_energy f
        rw [←e] at y he
        linarith
      exact e
    exact ⟨_,normalize f hf hp⟩
  obtain ⟨f,hf,hmax⟩ := compact_centered.exists_isMaxOn ne
    (energy_continuous.comp μ.act_continuous).continuousOn
  have d : μ.Damps X (energy (μ.act f)) :=
    max_damps (fun g hg hge => hmax (show g ∈ {x : X → ℝ | centered x ∧ energy x = 1}
      from ⟨hg,hge⟩))
  exact ⟨f,hf.1,hf.2,lt_of_not_ge (fun le => bad (d.mono le)),d⟩

theorem Damps.polar {f g : X → ℝ} (h : μ.Damps X a)
    (hf : centered f) (hg : centered g) (eq : energy (μ.act f) = a*energy f) :
    pairing (μ.act f) (μ.act g) = a * pairing f g := by
  apply sub_eq_zero.mp
  apply linear_term (sub_nonneg.mpr (h _ hg))
  intro t
  have d := h _ (hf.add_multiple hg t)
  rw [μ.act_linear,energy_sum,energy_sum,eq] at d
  linarith only [d]

end Law
end Babai
end

noncomputable section -- Babai.Marginal
/-! Sum over one-coordinate fibres. The calculation is valid for every
equivariant map, without any symmetry condition on the law. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X] [Fintype Y]

def marginal (p : X → Y) (f : X → ℝ) (y : Y) : ℝ :=
  ∑ x, bit (p x = y) * f x

lemma marginal_test (p : X → Y) (f : X → ℝ) (b : Y → ℝ) :
    pairing (marginal p f) b = pairing f (fun x => b (p x)) := by
  classical
  unfold marginal pairing
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [bit,ite_mul]

lemma centered.marginal {f : X → ℝ} (h : centered f) (p : X → Y) :
    centered (Babai.marginal p f) := by
  simpa [centered,pairing,show ∑ x, f x = 0 from h] using
    marginal_test p f (fun _ => 1)

namespace Law
variable [Group G] [MulAction G X] [MulAction G Y] (μ : Law B) {p : X → Y}

omit [Fintype X] [Fintype Y] in
lemma act_pull (hp : ∀ (g : G) x, p (g • x) = g • p x) (f : Y → ℝ) :
    μ.act (fun x => f (p x)) = fun x => μ.act f (p x) := by
  ext x
  exact μ.congr (fun g _ => congrArg f (hp g x))

omit [Fintype Y] in
lemma act_marginal (hp : ∀ (g : G) x, p (g • x) = g • p x) (f : X → ℝ) :
    μ.act (marginal p f) = marginal p (μ.act f) := by
  ext y
  have e (g : G) : marginal p f (g • y) =
      ∑ x, bit (p x = y) * f (g • x) := by
    unfold marginal
    rw [← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm X)
      (fun x => bit (p x = g • y)*f x)]
    exact sum_congr rfl fun x _ => by
      change bit (p (g • x) = g • y)*_ = _
      rw [hp,show (g • p x = g • y) = (p x = y) from
        propext (MulAction.toPerm g : Equiv.Perm Y).injective.eq_iff]
      rfl
  unfold act
  rw [μ.congr (fun g _ => e g),μ.linear_sum univ (fun x g => bit (p x=y) * f (g • x))]
  exact sum_congr rfl (fun x _ => μ.scale _ _)

lemma centered_pull [Fintype G] [MulAction.IsPretransitive G Y] {b : Y → ℝ}
    (hp : ∀ (g : G) x, p (g • x) = g • p x) (hb : centered b) :
    centered (fun x => b (p x)) := by
  cases isEmpty_or_nonempty X with
  | inl h => simp [centered]
  | inr h =>
    have hz := unif_quotient p hp b
    have e : ∑ y, b y = 0 := hb
    rw [unif,unif,e,mul_zero] at hz
    have hn : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hn.ne')

variable {μ}

/-- Every extremizer beyond the previous norm bound has zero fibre sums. -/
lemma Damps.vanish [Fintype G] [MulAction.IsPretransitive G Y]
    (d : μ.Damps X b) (prev : μ.Damps Y a) (lt : a < b)
    {f : X → ℝ} (hf : centered f) (eq : energy (μ.act f) = b * energy f)
    (hp : ∀ (g : G) x, p (g • x) = g • p x) : marginal p f = 0 := by
  have hm := hf.marginal p
  have h := d.polar hf (centered_pull hp hm) eq
  rw [μ.act_pull hp,← marginal_test p (μ.act f),← marginal_test p f,← μ.act_marginal hp,
    pairing_self,pairing_self] at h
  apply energy_zero
  by_contra hn
  exact (mul_lt_mul_of_pos_right lt ((energy_nonneg _).lt_of_ne (Ne.symm hn))).not_ge
    (h.ge.trans (prev _ hm))

end Law
end Babai
end

noncomputable section -- Babai.Harmonic
/-! Pullback by any deletion is equivariant. An extremizer above the
previous squared norm must therefore be harmonic in every coordinate. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n i j k t q m : ℕ} {S B C : Finset (A n)} {r s a b ε : ℝ}
  {μ : Law B} {ν : Law C}

def face (e : Fin i ↪ Fin j) (x : Tuples n j) : Tuples n i := e.trans x

lemma face_action (e : Fin i ↪ Fin j) (g : A n) (x : Tuples n j) :
    face e (g • x) = g • face e x := rfl

/-- Sums over all possible values at each individual place are zero. -/
def Harmonic (f : Tuples n j → ℝ) : Prop :=
  ∀ i, i+1 = j → ∀ e : Fin i ↪ Fin j, Babai.marginal (face e) f = 0

/-- A harmonic estimate at j only. No hypothesis on lower lengths. -/
def OnLayer (μ : Law B) (j : ℕ) (a : ℝ) : Prop :=
  ∀ f : Tuples n j → ℝ, Harmonic f → energy (μ.act f) ≤ a * energy f

theorem layer_step (hn : i+2 ≤ n) (h : μ.Damps (Tuples n i) a)
    (h' : OnLayer μ (i+1) a) : μ.Damps (Tuples n (i+1)) a := by
  by_contra bad
  obtain ⟨f,hf,one,big,d⟩ := Law.extremal bad
  have h0 : energy (μ.act f) = energy (μ.act f)*energy f := by rw [one,mul_one]
  have small : Harmonic f := by
    intro l hl
    have : l = i := Nat.succ.inj hl
    subst l
    intro e
    exact @Law.Damps.vanish (A n) (Tuples n (i+1)) (Tuples n i) B a _ _ _ _ _ _
      μ (face e) _ (transitive hn) d h big f hf h0 (face_action e)
  have b := h' f small
  rw [one,mul_one] at b
  exact big.not_ge b

theorem all_layers (hk : k ≤ t) (ht : t+2 ≤ n)
    (init : μ.Damps (Tuples n k) a) (new : ∀ j, k < j → j ≤ t → OnLayer μ j a) :
    μ.Damps (Tuples n t) a := by
  induction t with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact init
  | succ t ih =>
    rcases hk.eq_or_lt with eq|lt
    · subst k
      exact init
    exact layer_step (by omega) (ih (by omega) (by omega)
      (fun j hj hj' => new _ hj (by omega))) (new _ lt le_rfl)

lemma iterate_damping (μ : Law (ball S r)) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (d : μ.Damps (Tuples n t) a) (m : ℕ) :
    ∃ ν : Law (ball S ((m:ℝ)*r)), ν.Damps (Tuples n t) (a^m) := by
  induction m with
  | zero =>
    refine ⟨Law.point (one_ball _ _),fun f _ => ?_⟩
    have h : (Law.point (one_ball S (↑(0:ℕ)*r))).act f = f :=
      funext fun x => congrArg f (one_smul _ x)
    rw [h,pow_zero,one_mul]
  | succ m ih =>
    obtain ⟨ν,hν⟩ := ih
    rw [pow_succ']
    have len : ∀ x ∈ ball S ((m:ℝ)*r), ∀ y ∈ ball S r, x*y ∈ ball S (((m+1:ℕ):ℝ)*r) := by
      intro x hx y hy
      rw [Nat.cast_succ,add_mul,one_mul]
      exact mem_ball_mul (by positivity) hr hx hy
    exact ⟨_,hν.product d ha len⟩

end Babai.Alt
end
