import Reduction.Balls
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

noncomputable section -- Babai.Law
/-!
# Finite probability laws and uniform relative error

Use a positive linear functional supported on a finite set, allowing repeated
convolutions without choices of normal forms. The weight representation below
identifies this with the usual probability mass function. No group operation is
needed until convolution and the action on a test space.
-/

open Real Vtlean.NonVN
namespace Babai

variable {G X Y : Type*}
variable {B C : Finset G} {r s : ℝ}

/-- The upper bound for all tests includes positivity, unit mass and support. -/
structure Law (B : Finset G) where
  mean : (G → ℝ) →ₗ[ℝ] ℝ
  cap : ∀ f : G → ℝ, ∀ c : ℝ, (∀ g ∈ B, f g ≤ c) → mean f ≤ c

namespace Law
variable (μ : Law B)

lemma lower (f : G → ℝ) (c : ℝ) (h : ∀ g ∈ B, c ≤ f g) : c ≤ μ.mean f := by
  have ht := μ.cap (-f) (-c) (fun g hg => neg_le_neg (h g hg))
  rwa [map_neg, neg_le_neg_iff] at ht

lemma const (c : ℝ) : μ.mean (fun _ => c) = c :=
  le_antisymm (μ.cap _ c (fun _ _ => le_rfl)) (μ.lower _ c (fun _ _ => le_rfl))

lemma mono {f g : G → ℝ} (h : ∀ x ∈ B, f x ≤ g x) : μ.mean f ≤ μ.mean g := by
  have ht := μ.cap (f-g) 0 (fun x hx => sub_nonpos.mpr (h x hx))
  rwa [map_sub,sub_nonpos] at ht

lemma congr {f g : G → ℝ} (h : ∀ x ∈ B, f x = g x) : μ.mean f = μ.mean g :=
  le_antisymm (μ.mono fun x hx => (h x hx).le) (μ.mono fun x hx => (h x hx).ge)

def enlarge (h : B ⊆ C) : Law C :=
  ⟨μ.mean,fun f c hc => μ.cap f c (fun g hg => hc g (h hg))⟩

def point {g : G} (hg : g ∈ B) : Law B :=
  ⟨LinearMap.proj g, fun _ _ h => h g hg⟩

def uniform (h : B.Nonempty) : Law B where
  mean :=
    { toFun := fun f => (B.card:ℝ)⁻¹ * ∑ g ∈ B, f g
      map_add' := by intros; simp [Finset.sum_add_distrib,mul_add]
      map_smul' := by
        intro c f
        simp [← Finset.mul_sum,mul_left_comm] }
  cap := by
    intro f c hfc
    have hp : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h)
    change (B.card:ℝ)⁻¹ * ∑ g ∈ B, f g ≤ c
    rw [inv_mul_le_iff₀ hp]
    simpa using Finset.sum_le_sum hfc

open Classical in
def weight (g : G) : ℝ := μ.mean (fun x => if x = g then 1 else 0)

lemma weight_nonneg (g : G) : 0 ≤ μ.weight g := by
  apply μ.lower
  intro x _
  split <;> norm_num

lemma weight_off {g : G} (hg : g ∉ B) : μ.weight g = 0 := by
  refine le_antisymm (μ.cap _ _ ?_) (μ.weight_nonneg g)
  intro x hx
  split_ifs with h
  · exact (hg (h ▸ hx)).elim
  · exact le_rfl

/-- The law is an ordinary probability mass function, including for infinite G. -/
lemma weighted (f : G → ℝ) : μ.mean f = ∑ g ∈ B, μ.weight g * f g := by
  classical
  let p (g x : G) : ℝ := if x = g then 1 else 0
  have e : ∀ x ∈ B, f x = (∑ g ∈ B, f g • p g) x := by
    intro x hx
    simp [Finset.sum_apply,p,hx]
  rw [μ.congr e,map_sum]
  exact Finset.sum_congr rfl (fun g _ => by
    rw [map_smul,smul_eq_mul,mul_comm]; rfl)

lemma sum_weight : ∑ g ∈ B, μ.weight g = 1 := by
  simpa using (μ.weighted (fun _ => 1)).symm.trans (μ.const 1)

variable [Group G]

/-- Composition of independent words, with an explicit bound on their products. -/
def product {D : Finset G} (ν : Law C) (h : ∀ x ∈ B, ∀ y ∈ C, x*y ∈ D) : Law D where
  mean :=
    { toFun := fun f => μ.mean (fun x => ν.mean (fun y => f (x*y)))
      map_add' := by
        intro f g
        have h1 (x : G) : (fun y => (f+g) (x*y)) =
            (fun y => f (x*y))+(fun y => g (x*y)) := rfl
        simp only [h1,map_add]
        exact map_add μ.mean (fun x => ν.mean (fun y => f (x*y)))
          (fun x => ν.mean (fun y => g (x*y)))
      map_smul' := by
        intro c f
        have h1 (x : G) : (fun y => (c • f) (x*y)) = c • (fun y => f (x*y)) := rfl
        simp only [h1,map_smul]
        exact map_smul μ.mean c (fun x => ν.mean (fun y => f (x*y))) }
  cap f c hc := μ.cap _ _ (fun x hx => ν.cap _ _ (fun y hy => hc _ (h x hx y hy)))

end Law

end Babai
end

noncomputable section -- Babai.Uniform
/-! Uniform averages and descent of a common law to an equivariant quotient. -/

open Real
namespace Babai
variable {G X Y : Type*} [Group G] [Fintype X] [Fintype Y]
  {B C : Finset G} {ε δ : ℝ}

def unif (f : X → ℝ) := (Fintype.card X:ℝ)⁻¹ * ∑ x, f x

lemma unif_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ unif f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun x _ => h x))

lemma unif_const [Nonempty X] (c : ℝ) : unif (fun _ : X => c) = c := by
  have h : (Fintype.card X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [unif,h]

lemma unif_comm (f : X → Y → ℝ) :
    unif (fun x => unif (f x)) = unif (fun y => unif (fun x => f x y)) := by
  simp only [unif,← Finset.mul_sum]
  rw [Finset.sum_comm, mul_left_comm]

variable [MulAction G X]

lemma unif_smul (f : X → ℝ) (g : G) : unif (fun x => f (g • x)) = unif f := by
  exact congrArg (fun t => (Fintype.card X:ℝ)⁻¹ * t) (Equiv.sum_comp (MulAction.toPerm g) f)

lemma unif_orbit [Fintype G] [MulAction.IsPretransitive G X] (f : X → ℝ) (x : X) :
    unif (fun g : G => f (g • x)) = unif f := by
  have : Nonempty X := ⟨x⟩
  have h (y : X) : unif (fun g : G => f (g • y)) = unif (fun g : G => f (g • x)) := by
    obtain ⟨a,rfl⟩ := MulAction.exists_smul_eq G x y
    unfold unif
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight a) _ _ (fun g => by simp [mul_smul])
  calc
    _ = unif (fun y : X => unif (fun g : G => f (g • y))) := by
      simp_rw [h]; rw [unif_const]
    _ = unif (fun g : G => unif (fun y : X => f (g • y))) := unif_comm _
    _ = _ := by simp_rw [unif_smul,unif_const]

lemma unif_quotient [Fintype G] [Nonempty Y] [MulAction G Y]
    [MulAction.IsPretransitive G X] (p : Y → X)
    (hp : ∀ (g : G) y, p (g • y) = g • p y) (f : X → ℝ) :
    unif (fun y => f (p y)) = unif f := by
  calc
    _ = unif (fun g : G => unif (fun y => f (p (g • y)))) := by
      simp_rw [unif_smul (fun y => f (p y)),unif_const]
    _ = unif (fun y => unif (fun g : G => f (p (g • y)))) := unif_comm _
    _ = _ := by simp_rw [hp,unif_orbit,unif_const]

namespace Law
variable {μ : Law B}

/-- Relative error on all point masses, equivalently on all nonnegative tests. -/
def Mixes (μ : Law B) (X : Type*) [Fintype X] [MulAction G X] (ε : ℝ) : Prop :=
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → ∀ x : X,
    |μ.mean (fun g => f (g • x)) - unif f| ≤ ε * unif f

lemma Mixes.weaken (h : μ.Mixes X ε) (hle : ε ≤ δ) : μ.Mixes X δ :=
  fun f hf x => (h f hf x).trans (mul_le_mul_of_nonneg_right hle (unif_nonneg hf))

lemma Mixes.enlarge (h : μ.Mixes X ε) (hle : B ⊆ C) : (μ.enlarge hle).Mixes X ε := h

lemma Mixes.quotient [Fintype G] [Nonempty Y] [MulAction G Y]
    [MulAction.IsPretransitive G X] (h : μ.Mixes Y ε) (p : Y → X)
    (hp : ∀ (g : G) y, p (g • y) = g • p y) : μ.Mixes X ε := by
  intro f hf x
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G (p y) x
  specialize h (fun y => f (p y)) (fun z => hf (p z)) (g • y)
  rw [unif_quotient p hp] at h
  simp_rw [hp] at h
  exact h

lemma Mixes.transport (h : μ.Mixes X ε) (he : ε < 1) (x y : X) :
    ∃ g ∈ B, g • x = y := by
  classical
  have : Nonempty X := ⟨x⟩
  by_contra! hn
  let f : X → ℝ := fun t => if t = y then 1 else 0
  have hz : μ.mean (fun g => f (g • x)) ≤ 0 :=
    μ.cap _ _ (fun g hg => by simp [f,hn g hg])
  have hp : 0 < unif f := by
    have : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp [unif,f,this]
  have hb := (abs_le.mp (h f (fun z => by unfold f; split <;> norm_num) x)).1
  linarith only [hz,hb,mul_lt_mul_of_pos_right he hp]

lemma Mixes.card (h : μ.Mixes X ε) (he : ε < 1) (x : X) :
    Fintype.card X ≤ B.card :=
  Finset.card_le_card_of_surjOn (s:=B) (t:=Finset.univ) (fun g => g • x)
    (fun y _ => h.transport he x y)

/-- Coordinate form of the definition. -/
theorem mixes_iff [DecidableEq X] : μ.Mixes X ε ↔
    ∀ x y : X, |μ.mean (fun g => if g • x = y then 1 else 0) -
        (Fintype.card X:ℝ)⁻¹| ≤ ε * (Fintype.card X:ℝ)⁻¹ := by
  constructor
  · intro h x y
    simpa [unif] using h (fun t => if t = y then 1 else 0)
      (fun t => by split <;> norm_num) x
  intro h f hf x
  let p (y : X) (g : G) : ℝ := if g • x = y then 1 else 0
  let a := (Fintype.card X:ℝ)⁻¹
  have e : (fun g : G => f (g • x)) = ∑ y, f y • p y := by
    ext g
    simp [Finset.sum_apply,p]
  have he : μ.mean (fun g => f (g • x)) - unif f =
      ∑ y, f y * (μ.mean (p y)-a) := by
    rw [e,map_sum]
    simp only [mul_sub,Finset.sum_sub_distrib,map_smul,smul_eq_mul,
      unif,Finset.mul_sum,a,mul_comm _ ((Fintype.card X:ℝ)⁻¹)]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y, f y * (ε*a) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul,abs_of_nonneg (hf y)]
      exact mul_le_mul_of_nonneg_left (h x y) (hf y)
    _ = ε * unif f := by rw [←Finset.sum_mul,unif]; unfold a; ring

end Law
end Babai
end

noncomputable section -- Babai.Shift
/-!
# A law contracting oscillations on all reached orbits

At a doubling scale the outer ball contains both the inner ball and every one of
its allowed translates. Pair these terms and bound the unmatched remainder.
This gives factor 1/2 without an estimate on the size of the generating set.
-/

open Real Vtlean.NonVN
namespace Babai
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {S B C : Finset G} {d r s D : ℝ}

/-- Transport on every orbit from its starting point, without requiring transitivity. -/
def Reaches (B : Finset G) (X : Type v) [MulAction G X] : Prop :=
  ∀ (x : X) (g : G), ∃ h ∈ B, h • x = g • x

/-- A separate oscillation bound within each orbit. -/
def Osc (G : Type u) [Group G] [MulAction G X] (f : X → ℝ) (D : ℝ) : Prop :=
  ∀ (x : X) (g : G), f (g • x) - f x ≤ D

lemma Osc.diff {f : X → ℝ} (h : Osc G f D) (x : X) (a b : G) :
    f (a • x) - f (b • x) ≤ D := by
  simpa [mul_smul] using h (b • x) (a*b⁻¹)

lemma Law.shift (hB : B.Nonempty) (hC : C ⊆ B)
    (hsize : (B.card:ℝ) ≤ 2*C.card) {g : G} (hg : ∀ c ∈ C, c*g ∈ B)
    (f : G → ℝ) {a : ℝ} (hl : ∀ x, a ≤ f x) (hu : ∀ x, f x ≤ a+D) :
    (Law.uniform hB).mean (fun x => f (x*g)) - (Law.uniform hB).mean f ≤ D/2 := by
  classical
  have hp : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hd : 0 ≤ D := by linarith only [hl 1,hu 1]
  have hb : C.image (fun c => c*g) ⊆ B := Finset.image_subset_iff.mpr hg
  have h1 : ∑ c ∈ C, (a+D - f (c*g)) ≤ ∑ b ∈ B, (a+D - f (b*g)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hC (fun b _ _ => sub_nonneg.mpr (hu _))
  have h2 : ∑ c ∈ C, (f (c*g)-a) ≤ ∑ b ∈ B, (f b-a) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hb
      (fun b _ _ => sub_nonneg.mpr (hl b)))
    rw [Finset.sum_image (by intro x _ y _ h; exact mul_right_cancel h)]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1 h2
  change (B.card:ℝ)⁻¹ * (∑ b ∈ B, f (b*g)) - (B.card:ℝ)⁻¹ * (∑ b ∈ B, f b) ≤ D/2
  rw [←mul_sub,inv_mul_le_iff₀ hp]
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hsize hd]

lemma Law.contract [Fintype G] (hB : B.Nonempty) (hC : C ⊆ B)
    (hsize : (B.card:ℝ) ≤ 2*C.card) (hprod : ∀ c ∈ C, ∀ g ∈ S, c*g ∈ B)
    (hreach : Reaches S X) (f : X → ℝ) (h : Osc G f D) :
    Osc G (fun x => (Law.uniform hB).mean (fun g => f (g • x))) (D/2) := by
  intro x g
  obtain ⟨a,ha,he⟩ := hreach x g
  obtain ⟨b,_,hb⟩ := Finset.exists_min_image Finset.univ
    (fun u : G => f (u • x)) Finset.univ_nonempty
  have hs := Law.shift hB hC hsize (g:=a) (fun c hc => hprod c hc a ha)
    (fun u => f (u • x)) (a:=f (b • x)) (D:=D)
    (fun u => hb u (Finset.mem_univ _)) (fun u => by linarith only [h.diff x u b])
  simp only [mul_smul,he] at hs
  exact hs

lemma volume_order [Fintype G] (S : Finset G) (r : ℝ) :
    volume S r ≤ log (Fintype.card G:ℝ) :=
  Real.log_le_log (card_pos _ _) (Nat.cast_le.mpr (Finset.card_le_univ _))

/-- The radius and law depend only on the group, marking and transport cost. -/
theorem contracting [Fintype G] (S : Finset G) (hd : 0 < d) :
    ∃ r, 0 ≤ r ∧ r ≤ (2*log (Fintype.card G:ℝ)+2)*d ∧ ∃ μ : Law (ball S r),
      ∀ {X : Type v} [MulAction G X], Reaches (ball S d) X →
       ∀ (f : X → ℝ) {D : ℝ}, Osc G f D →
       Osc G (fun x => μ.mean (fun g => f (g • x))) (D/2) := by
  let H := log (Fintype.card G:ℝ)
  have hH : 0 ≤ H := log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  let t := log ((2*H+2)*d)
  have ht : exp t = (2*H+2)*d := Real.exp_log (by positivity)
  have hcount : countStep H*(2*(d/2)) ≤ exp t := by
    rw [ht,show 2*(d/2)=d by ring]
    exact mul_le_mul_of_nonneg_right (countStep_le hH) hd.le
  obtain ⟨u,hu,hr,hsize⟩ := small_doubling (volume_order S (exp t)) (by linarith : 0 < d/2)
    hcount
  rw [show 2*(d/2)=d by ring] at hsize hr hcount
  have hB : (ball S (u+d)).Nonempty := ⟨1,one_ball _ _⟩
  refine ⟨u+d,add_nonneg hu hd.le,(hr.trans hcount).trans_eq ht,Law.uniform hB,?_⟩
  intro X _ hreach f D h
  exact Law.contract hB (ball_mono (le_add_of_nonneg_right hd.le)) hsize
    (fun _ hc _ hg => mem_ball_mul hu hd.le hc hg) hreach f h

end Babai
end

noncomputable section -- Babai.Mixing
/-! Ball mixing for a single law, simultaneously on any family of orbits. -/

open Real Vtlean.NonVN
namespace Babai
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {S B C : Finset G} {d r s D : ℝ}

namespace Law
variable (μ : Law B)

def act (f : X → ℝ) (x : X) := μ.mean (fun g => f (g • x))

lemma product_act {T : Finset G} (ν : Law C)
    (h : ∀ a ∈ B, ∀ b ∈ C, a*b ∈ T) (f : X → ℝ) :
    (μ.product ν h).act f = ν.act (fun x => μ.act f x) := by
  funext x
  change μ.mean (fun a => ν.mean (fun b => f ((a*b) • x))) =
    ν.mean (fun b => μ.mean (fun a => f (a • b • x)))
  simp_rw [mul_smul]
  rw [μ.weighted,ν.weighted]
  simp_rw [ν.weighted,μ.weighted,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma orbit_stationary [Fintype G] (f : X → ℝ) (x : X) :
    unif (fun g : G => μ.act f (g • x)) = unif (fun g : G => f (g • x)) := by
  have he : (∑ g : G, (fun a : G => f (a • g • x))) =
      (fun _ : G => ∑ g : G, f (g • x)) := by
    funext a
    rw [Finset.sum_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun g => by simp [mul_smul])
  unfold unif act
  congr 1
  rw [← μ.const (∑ g : G, f (g • x)),←he,map_sum]

lemma close_orbit [Fintype G] {f : X → ℝ} (h : Osc G (μ.act f) D) (x : X) :
    |μ.act f x - unif (fun g : G => f (g • x))| ≤ D := by
  have ht : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
  let ν := Law.uniform ht
  rw [← μ.orbit_stationary]
  have h₁ := ν.lower (fun g : G => μ.act f (g • x)) (μ.act f x - D)
    (fun g _ => by
      have h' := h.diff x 1 g
      rw [one_smul] at h'
      linarith)
  have h₂ := ν.cap (fun g : G => μ.act f (g • x)) (μ.act f x + D)
    (fun g _ => by linarith only [h x g])
  have he : unif (fun g : G => μ.act f (g • x)) =
      ν.mean (fun g => μ.act f (g • x)) := by
    change _ = ((Finset.univ : Finset G).card:ℝ)⁻¹ * _
    rw [Finset.card_univ]; rfl
  rw [he,abs_le]
  constructor <;> linarith

end Law

def mixRadius (G : Type u) [Fintype G] (d : ℝ) (m : ℕ) :=
  m * ((2*log (Fintype.card G:ℝ)+2)*d)

variable [Fintype G]

/-- The very same law works for all action spaces in one universe. -/
theorem oscillation (S : Finset G) (hd : 0 < d) (m : ℕ) :
    ∃ μ : Law (ball S (mixRadius G d m)), ∀ {X : Type v} [MulAction G X],
     Reaches (ball S d) X → ∀ (f : X → ℝ) {D : ℝ}, Osc G f D →
      Osc G (μ.act f) ((2:ℝ)⁻¹^m * D) := by
  have hlog : 0 ≤ log (Fintype.card G:ℝ) :=
    log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  induction m with
  | zero =>
    refine ⟨Law.point (one_ball _ _),?_⟩
    intro X _ _ f D h
    have he : (Law.point (one_ball S (mixRadius G d 0))).act f = f := by
      funext x; exact congrArg f (one_smul G x)
    rw [he,pow_zero,one_mul]
    exact h
  | succ m ih =>
    obtain ⟨r,hr,hr',ν,hν⟩ := contracting.{u,v} S hd
    obtain ⟨μ,hμ⟩ := ih
    have hprod : ∀ a ∈ ball S (mixRadius G d m), ∀ b ∈ ball S r,
        a*b ∈ ball S (mixRadius G d (m+1)) := by
      intro a ha b hb
      refine ball_mono ?_ (mem_ball_mul (by unfold mixRadius; positivity) hr ha hb)
      unfold mixRadius
      rw [Nat.cast_succ,add_mul (m:ℝ) 1,one_mul]
      exact add_le_add le_rfl hr'
    refine ⟨μ.product ν hprod,?_⟩
    intro X _ hreach f D h
    rw [Law.product_act]
    rw [show (2:ℝ)⁻¹^(m+1)*D = ((2:ℝ)⁻¹^m*D)/2 by ring]
    exact hν hreach (μ.act f) (hμ hreach f h)

theorem ballmix (S : Finset G) (hd : 0 < d) (m : ℕ) :
    ∃ μ : Law (ball S (mixRadius G d m)), ∀ {X : Type v} [MulAction G X],
     Reaches (ball S d) X → ∀ (f : X → ℝ) {D : ℝ}, Osc G f D →
      ∀ x : X, |μ.act f x - unif (fun g : G => f (g • x))| ≤ (2:ℝ)⁻¹^m * D := by
  obtain ⟨μ,hμ⟩ := oscillation.{u,v} S hd m
  refine ⟨μ,?_⟩
  intro X _ hr f D h
  exact μ.close_orbit (hμ hr f h)

theorem transport_law [Fintype X] [MulAction.IsPretransitive G X] (hd : 0 < d)
    (h : Reaches (ball S d) X) (m : ℕ) :
    ∃ μ : Law (ball S (mixRadius G d m)), μ.Mixes X ((2:ℝ)⁻¹^m * Fintype.card X) := by
  obtain ⟨μ,hμ⟩ := ballmix.{u,v} S hd m
  refine ⟨μ,?_⟩
  intro f hf x
  have := (⟨x⟩ : Nonempty X)
  have hc : (Fintype.card X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ho : Osc G f (Fintype.card X * unif f) := by
    intro y g
    rw [unif,←mul_assoc,mul_inv_cancel₀ hc,one_mul]
    exact (sub_le_self _ (hf _)).trans (Finset.single_le_sum
      (fun z _ => hf z) (Finset.mem_univ (g • y)))
  have ht := hμ h f ho x
  rw [unif_orbit,←mul_assoc] at ht
  exact ht

end Babai
end

noncomputable section -- Babai.Reach
/-! Reaching an orbit by short words, uniformly in the number of generators. -/

open Real Vtlean.NonVN
namespace Babai
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {S B C : Finset G} {d r s D : ℝ}

open Classical in
def reachable (S : Finset G) (x : X) (r : ℝ) : Finset X :=
  (ball S r).image (fun g => g • x)

lemma mem_reachable {x y : X} : y ∈ reachable S x r ↔ ∃ g ∈ ball S r, g • x = y := by
  classical
  exact Finset.mem_image

lemma reachable_mono (S : Finset G) (x : X) (h : r ≤ s) :
    reachable S x r ⊆ reachable S x s := by
  classical
  exact Finset.image_subset_image (ball_mono h)

lemma reachable_self (S : Finset G) (x : X) (r : ℝ) : x ∈ reachable S x r :=
  mem_reachable.mpr ⟨1,one_ball _ _,one_smul G x⟩

lemma reaches_stable (hS : Subgroup.closure (S : Set G) = ⊤) (x : X)
    (hr : 0 ≤ r) (h : reachable S x (r+1) ⊆ reachable S x r) (g : G) :
    g • x ∈ reachable S x r := by
  have step {a b : G} (ha : a ∈ ball S 1) (hb : b • x ∈ reachable S x r) :
      (a*b) • x ∈ reachable S x r := by
    obtain ⟨c,hc,he⟩ := mem_reachable.mp hb
    apply h
    rw [add_comm]
    exact mem_reachable.mpr ⟨a*c,mem_ball_mul zero_le_one hr ha hc,by rw [mul_smul,he,mul_smul]⟩
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  exact Subgroup.closure_induction_left (p:=fun a _ => a • x ∈ reachable S x r)
    (by rw [one_smul]; exact reachable_self _ _ _)
    (fun a ha _ _ hb => step (subset_ball le_rfl ha) hb)
    (fun a ha _ _ hb => step (mem_ball_inv (subset_ball le_rfl ha)) hb) hg

lemma missing_grows (hS : Subgroup.closure (S : Set G) = ⊤) {x : X} {g : G}
    (h : g • x ∉ reachable S x r) (m : ℕ) (hm : (m:ℝ) ≤ r) :
    m < (reachable S x m).card := by
  induction m with
  | zero => exact Finset.card_pos.mpr ⟨x,reachable_self _ _ _⟩
  | succ m ih =>
    rw [Nat.cast_succ] at hm ⊢
    have hs : reachable S x m ⊂ reachable S x ((m:ℝ)+1) := by
      refine ⟨reachable_mono _ _ (by linarith),?_⟩
      intro he
      exact h (reachable_mono _ _ (by linarith) (reaches_stable hS x (Nat.cast_nonneg _) he g))
    exact lt_of_le_of_lt (ih (by linarith)) (Finset.card_lt_card hs)

theorem reaches [Fintype X] (hS : Subgroup.closure (S : Set G) = ⊤)
    (h : (Fintype.card X:ℝ) ≤ d) : Reaches (ball S d) X := by
  intro x g
  apply mem_reachable.mp
  by_contra hn
  exact (missing_grows hS hn _ h).not_ge (Finset.card_le_univ _)

lemma Reaches.mono (h : Reaches B X) (hc : B ⊆ C) : Reaches C X := by
  intro x g
  obtain ⟨a,ha,e⟩ := h x g
  exact ⟨a,hc ha,e⟩

/-- A small moving set can replace the ambient space in the counting argument. -/
theorem reaches_bound (hS : Subgroup.closure (S : Set G) = ⊤) (m : ℕ)
    (h : ∀ x : X, (reachable S x m).card ≤ m) : Reaches (ball S m) X := by
  intro x g
  apply mem_reachable.mp
  by_contra hn
  exact (missing_grows hS hn m le_rfl).not_ge (h x)

end Babai
end

noncomputable section -- Babai.Centralizer
/-! Counting fixed images of an orbit by encoding the word and the chosen image together.
This argument works for any group action, with no assumption on the stabiliser. -/

open Real Vtlean.NonVN
namespace Babai
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {S B C : Finset G} {d r s D : ℝ}

open Classical in
def commuters (S : Finset G) (r : ℝ) (c : G) :=
  (ball S r).filter fun w => w*c = c*w

lemma mem_commuters {c w : G} : w ∈ commuters S r c ↔ w ∈ ball S r ∧ w*c = c*w := by
  classical
  exact Finset.mem_filter

lemma representatives (S : Finset G) (r : ℝ) (x : X) :
    ∃ σ : X → G, (∀ y, σ y ∈ ball S r) ∧ ∀ y ∈ reachable S x r, (σ y) • x = y := by
  classical
  have h : ∀ y, ∃ g ∈ ball S r, y ∈ reachable S x r → g • x = y := by
    intro y
    by_cases hy : y ∈ reachable S x r
    · obtain ⟨g,hg,e⟩ := mem_reachable.mp hy
      exact ⟨g,hg,fun _ => e⟩
    exact ⟨1,one_ball _ _,fun h' => (hy h').elim⟩
  choose σ hσ es using h
  exact ⟨σ,hσ,es⟩

lemma commute_of_same_conjugate {c w v : G} (h : w⁻¹ * c * w = v⁻¹ * c * v) :
    w * v⁻¹ * c = c * (w * v⁻¹) := by
  have e := congrArg (fun a : G => w * a * v⁻¹) h
  simp only [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel, one_mul] at e
  rw [← mul_assoc]
  exact e.symm

/-- A fixed image and a word can be encoded in an 8r-word and a short centraliser element. -/
theorem fixed_images_mul (x : X) {c : G} {D : Finset X}
    (hr : 0 ≤ r) (hc : c ∈ ball S r)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, c • y = y) :
    (ball S r).card * D.card ≤ (commuters S (6*r) c).card * (ball S (8*r)).card := by
  classical
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  let P := (ball S r) ×ˢ D
  let t (p : G × X) := σ (p.1 • x)
  let W (p : G × X) := σ p.2 * ((t p)⁻¹ * p.1)
  let H (p : G × X) := (W p)⁻¹ * c * W p
  let F (p : G × X) := t p * H p
  have len (p) (hp : p ∈ P) : W p ∈ ball S (3*r) := by
    rw [show 3*r = r+(r+r) by ring]
    exact mem_ball_mul hr (by positivity) (hσ _) <|
      mem_ball_mul hr hr (mem_ball_inv (hσ _)) (Finset.mem_product.mp hp).1
  have et (p) (hp : p ∈ P) : t p • x = p.1 • x :=
    es _ (mem_reachable.mpr ⟨_,(Finset.mem_product.mp hp).1,rfl⟩)
  have ew (p) (hp : p ∈ P) : W p • x = p.2 := by
    simp only [W,mul_smul,← et p hp,inv_smul_smul]
    exact es _ (hD (Finset.mem_product.mp hp).2)
  have ef (p) (hp : p ∈ P) : F p • x = p.1 • x := by
    simp only [F,H,mul_smul,ew p hp,hfix _ (Finset.mem_product.mp hp).2]
    rw [← ew p hp,inv_smul_smul,et _ hp]
  have same {p q : G × X} (hp : p ∈ P) (hq : q ∈ P) (e : F p = F q) : t p = t q :=
    congrArg σ <| (ef p hp).symm.trans <| (congrArg (fun a : G => a • x) e).trans (ef q hq)
  have hf (p) (hp : p ∈ P) : F p ∈ ball S (8*r) := by
    rw [show 8*r = r + (3*r + r + 3*r) by ring]
    exact mem_ball_mul hr (by positivity) (hσ _) <| mem_ball_mul (by positivity)
      (by positivity) (mem_ball_mul (by positivity) hr (mem_ball_inv (len p hp)) hc) (len p hp)
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (s:=P) (f:=F) hf _ ?_
  intro z _
  let U := P.filter fun p => F p = z
  change U.card ≤ _
  rcases U.eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hp
  refine Finset.card_le_card_of_injOn (fun q => W q * (W p)⁻¹) ?_ ?_
  · intro q hq
    obtain ⟨hq,eq⟩ := Finset.mem_filter.mp hq
    rw [Finset.mem_coe,mem_commuters,show 6*r = 3*r+3*r by ring]
    refine ⟨mem_ball_mul (by positivity) (by positivity) (len q hq) (mem_ball_inv (len p hp)),
      commute_of_same_conjugate ?_⟩
    have e := eq.trans hz.symm
    unfold F at e
    rw [same hq hp (eq.trans hz.symm)] at e
    exact mul_left_cancel e
  · intro a ha b hb e
    obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,eb⟩ := Finset.mem_filter.mp hb
    have he : W a = W b := mul_right_cancel e
    have he' : a.2 = b.2 := by rw [← ew _ ha,← ew _ hb,he]
    refine Prod.ext ?_ he'
    unfold W at he
    rw [he',same ha hb (ea.trans eb.symm)] at he
    exact mul_left_cancel (mul_left_cancel he)

def ThinCentralizer (S : Finset G) (c : G) (r : ℝ) : Prop :=
  (commuters S (6*r) c).card * (ball S r).card ≤ 2 * (ball S (18*r)).card

theorem ThinCentralizer.fixed_images (x : X) {c : G} {D : Finset X}
    (h : ThinCentralizer S c r)
    (hr : 0 ≤ r) (hc : c ∈ ball S r)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, c • y = y) :
    (D.card:ℝ) ≤ 2 * exp (2*(volume S (18*r) - volume S r)) := by
  have h8 : (ball S (8*r)).card ≤ (ball S (18*r)).card :=
    Finset.card_le_card (ball_mono <| by linarith)
  have hb := (fixed_images_mul x hr hc hD hfix).trans (Nat.mul_le_mul_left _ h8)
  have hs : D.card * (ball S r).card^2 ≤ 2 * (ball S (18*r)).card^2 := by
    calc
      _ = (ball S r).card * D.card * (ball S r).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
      _ = (commuters S (6*r) c).card * (ball S r).card * (ball S (18*r)).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  unfold volume
  rw [mul_sub,Real.exp_sub,two_mul (log _),two_mul (log _),Real.exp_add,Real.exp_add,
    ← sq,← sq,Real.exp_log (card_pos _ _),
    Real.exp_log (card_pos _ _),← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (card_pos _ _))]
  exact_mod_cast hs

end Babai
end

noncomputable section -- Babai.Alternating
open Real Vtlean.NonVN Vtlean.FiniteSimple
open scoped Pointwise
namespace Babai.Alt
abbrev A (n : ℕ) := ↥(alternatingGroup (Fin n))
variable {n : ℕ} {S : Finset (A n)} {R : ℝ}

def diam (S : Finset (A n)) : ℝ := (SimpleGraph.mulCayley (S : Set (A n))).diam

lemma diam_nonneg (S : Finset (A n)) : 0 ≤ diam S := Nat.cast_nonneg _

theorem crude (hS : Subgroup.closure (S : Set (A n)) = ⊤) :
    diam S ≤ (n:ℝ)^n := by
  rcases subsingleton_or_nontrivial (A n) with hs | ht
  · rw [diam,SimpleGraph.diam_eq_zero.mpr (.inr hs),Nat.cast_zero]
    positivity
  have h := Nat.card_le_card_of_injective _ (alternatingGroup (Fin n)).subtype_injective
  rw [Nat.card_perm,Nat.card_fin] at h
  exact (Nat.cast_le.mpr ((diam_lt_order hS).le.trans (h.trans (Nat.factorial_le_pow n)))).trans
    (by rw [Nat.cast_pow])

lemma simple (hn : 5 ≤ n) : IsSimpleGroup (A n) :=
  alternatingGroup.isSimpleGroup (by rwa [Nat.card_fin])

end Babai.Alt
end

noncomputable section -- Babai.TupleLaw
/-! Ordered tuples, the exact level law, and unconditional size and restriction lemmas. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}

abbrev Tuples (n k : ℕ) := Fin k ↪ Fin n

lemma tuple_card (n k : ℕ) : Fintype.card (Tuples n k) = n.descFactorial k := by
  simp [Tuples]

lemma transitive (hk : k+2 ≤ n) : MulAction.IsPretransitive (A n) (Tuples n k) := by
  have h := alternatingGroup.isMultiplyPretransitive (Fin n)
  rw [Nat.card_fin] at h
  exact MulAction.isMultiplyPretransitive_of_le (n:=n-2) (by omega)
    (by rw [Nat.card_fin]; omega)

def precision (n k : ℕ) : ℝ := ((n:ℝ)^(10*k))⁻¹

lemma precision_le (hn : 1 ≤ n) (hj : j ≤ k) : precision n k ≤ precision n j := by
  have h : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ h (Nat.mul_le_mul_left _ hj))

lemma precision_lt (hk : 1 ≤ k) (hn : 2 ≤ n) : precision n k < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Nat.one_lt_cast.mpr hn) (by omega))

/-- We use only levels at which there are two spare labels. -/
def Level (S : Finset (A n)) (r : ℝ) (k : ℕ) : Prop :=
  k+2 ≤ n ∧ ∃ μ : Law (ball S r), μ.Mixes (Tuples n k) (precision n k)

lemma Level.radius (h : Level S r k) (hrs : r ≤ s) : Level S s k := by
  obtain ⟨hk,μ,hμ⟩ := h
  exact ⟨hk,_,hμ.enlarge (ball_mono hrs)⟩

lemma Level.restrict (h : Level S r k) (hj : j ≤ k) : Level S r j := by
  obtain ⟨hk,μ,hμ⟩ := h
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb (by omega)⟩
  have htr : MulAction.IsPretransitive (A n) (Fin j ↪ Fin n) :=
    transitive (n:=n) (k:=j) (by omega)
  let p := MulActionHom.embMap (A n) (Fin n) (Fin.castLEEmb hj)
  have hsmall := @Law.Mixes.quotient (A n) (Tuples n j) (Tuples n k)
    _ _ _ _ _ _ _ _ _ _ htr hμ p p.map_smul
  exact ⟨by omega,μ,hsmall.weaken (precision_le (by omega) hj)⟩

lemma Level.transport (h : Level S r k) (hk : 1 ≤ k) (x y : Tuples n k) :
    ∃ g ∈ ball S r, g • x = y := by
  obtain ⟨hn,μ,hμ⟩ := h
  exact hμ.transport (precision_lt hk (by omega)) x y

lemma Level.card (h : Level S r k) : n.descFactorial k ≤ (ball S r).card := by
  by_cases hk : 1 ≤ k
  · obtain ⟨hn,μ,hμ⟩ := h
    rw [←tuple_card]
    exact hμ.card (precision_lt hk (by omega)) (Fin.castLEEmb (by omega))
  rw [show k = 0 by omega, Nat.descFactorial_zero]
  exact Finset.card_pos.mpr ⟨1,one_ball _ _⟩

lemma log_three : 1 ≤ log 3 := by
  have h := Real.log_le_log (by positivity) (show (6/5:ℝ)^6 ≤ 3 by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 6/5)
  norm_num at ht
  linarith

lemma Level.size (h : Level S r k) : (k:ℝ) ≤ volume S r := by
  have hk := h.1
  have hcard : (3:ℝ)^k ≤ (ball S r).card := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 3 ≤ n+1-k) k).trans
      ((Nat.pow_sub_le_descFactorial n k).trans h.card)
  have ht := Real.log_le_log (by positivity) hcard
  rw [Real.log_pow] at ht
  exact (le_mul_of_one_le_right (Nat.cast_nonneg k) log_three).trans ht

end Babai.Alt
end

noncomputable section -- Babai.Switch
/-! A commutator moving at most three times the support intersection. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

abbrev moved (w : A n) := w.val.support

lemma nontrivial_support (hw : w ≠ 1) : 3 ≤ (moved w).card := by
  have h := two_le_card_support_of_ne_one (f:=w.val) (fun h => hw (Subtype.ext h))
  have hn : (moved w).card ≠ 2 := by
    intro e
    have hneg := (card_support_eq_two.mp e).sign_eq
    have he := mem_alternatingGroup.mp w.property
    exact (by decide : (-1 : ℤˣ) ≠ 1) (hneg.symm.trans he)
  unfold moved at *
  omega

lemma support_bound (w : A n) : (moved w).card ≤ n := by
  simpa using (moved w).card_le_univ

lemma exists_moved (hw : w ≠ 1) : ∃ x, x ∈ moved w :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (nontrivial_support hw))

lemma moved_conj (w u : A n) :
    moved (u*w*u⁻¹) = (moved w).map u.val.toEmbedding := support_conj

def switch (w v : A n) : A n := (v*w)⁻¹ * (w*v)

lemma switch_nontrivial (h : w*v ≠ v*w) : switch w v ≠ 1 :=
  fun he => h (inv_mul_eq_one.mp he).symm

lemma switch_length (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : w ∈ ball S r) (hv : v ∈ ball S s) : switch w v ∈ ball S (2*r+2*s) := by
  rw [show 2*r+2*s=s+r+(r+s) by ring]
  exact mem_ball_mul (add_nonneg hs hr) (add_nonneg hr hs)
    (mem_ball_inv (mem_ball_mul hs hr hv hw)) (mem_ball_mul hr hs hw hv)

lemma conjugate_length (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : w ∈ ball S r) (hu : u ∈ ball S s) : u*w*u⁻¹ ∈ ball S (r+2*s) := by
  rw [show r+2*s=s+r+s by ring]
  exact mem_ball_mul (add_nonneg hs hr) hs (mem_ball_mul hs hr hu hw) (mem_ball_inv hu)

lemma switch_mem_iff :
    x ∈ moved (switch w v) ↔ w.val (v.val x) ≠ v.val (w.val x) := by
  rw [moved,mem_support]
  change (v.val*w.val).symm (w.val (v.val x)) ≠ x ↔ _
  exact not_congr (Equiv.symm_apply_eq (v.val*w.val))

lemma switch_support (w v : A n) :
    (moved (switch w v)).card ≤ 3*(moved w ∩ moved v).card := by
  let I := moved w ∩ moved v
  have h : moved (switch w v) ⊆
      I ∪ I.map w.val.symm.toEmbedding ∪ I.map v.val.symm.toEmbedding := by
    intro a ha
    have he := switch_mem_iff.mp ha
    simp only [Finset.mem_union,Finset.mem_map_equiv,Equiv.symm_symm]
    by_cases hw : a ∈ moved w
    · by_cases hv : a ∈ moved v
      · exact .inl (.inl (Finset.mem_inter.mpr ⟨hw,hv⟩))
      rw [notMem_support.mp hv] at he
      exact .inl (.inr (Finset.mem_inter.mpr
        ⟨apply_mem_support.mpr hw,mem_support.mpr (Ne.symm he)⟩))
    · rw [notMem_support.mp hw] at he
      have hv : a ∈ moved v := by
        by_contra hv
        rw [notMem_support.mp hv] at he
        exact he (notMem_support.mp hw)
      exact .inr (Finset.mem_inter.mpr ⟨mem_support.mpr he,apply_mem_support.mpr hv⟩)
  apply (Finset.card_le_card h).trans
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans
  rw [Finset.card_map,Finset.card_map]
  change I.card+I.card+I.card ≤ 3*I.card
  omega

lemma noncommuting_conjugate (hx : x ∈ moved w) (hz : z ∉ moved w)
    (h1 : u.val x = x) (h2 : u.val (w.val x) = z) : w*(u*w*u⁻¹) ≠ u*w*u⁻¹*w := by
  let v := u*w*u⁻¹
  have hv : v.val x = z := by
    change u.val (w.val (u.val.symm x)) = z
    rw [show u.val.symm x = x from (u.val.symm_apply_eq).mpr h1.symm,h2]
  intro he
  have hm : w.val (v.val x) = v.val (w.val x) := congrArg (fun a : A n => a.val x) he
  rw [hv,notMem_support.mp hz] at hm
  exact mem_support.mp hx (v.val.injective (hm.symm.trans hv.symm))

end Babai.Alt
end

noncomputable section -- Babai.FixedImages
/-! From short centralisers to the volume increment and list counts. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

def fixed (w : A n) := (moved w)ᶜ

@[simp] lemma mem_fixed : x ∈ fixed w ↔ w.val x = x := by
  simp [fixed,moved]

lemma fixed_count (w : A n) : (fixed w).card + (moved w).card = n := by
  rw [fixed,Finset.card_compl,Fintype.card_fin,Nat.sub_add_cancel (support_bound _)]

def inLabels (k : ℕ) (L : Finset (Fin n)) : (Fin k ↪ ↥L) ↪ Tuples n k :=
  ⟨fun y => y.trans (Function.Embedding.subtype _),by
    intro y z e
    exact Function.Embedding.ext fun i => Subtype.ext (congrArg (fun q : Tuples n k => q i) e)⟩

theorem fixed_tuples (h : ThinCentralizer S w r) (hr : 0 ≤ r) (hw : w ∈ ball S r)
    (hk : 1 ≤ k) (hlev : Level S r k) :
    ((fixed w).card.descFactorial k:ℝ) ≤ 2 * exp (2*(volume S (18*r) - volume S r)) := by
  let D := Finset.univ.map (inLabels k (fixed w))
  have hc : D.card = (fixed w).card.descFactorial k := by
    simp only [D,Finset.card_map,Finset.card_univ,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_coe]
  rw [← hc]
  have hl := hlev.1
  let x : Tuples n k := Fin.castLEEmb (by omega)
  refine h.fixed_images x hr hw (fun y _ => mem_reachable.mpr (hlev.transport hk x y)) ?_
  intro y hy
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
  exact Function.Embedding.ext fun i => mem_fixed.mp (z i).property

def listImages {t : ℕ} (S : Finset (A n)) (r : ℝ) (T : Fin t → Fin n)
    (L : Finset (Fin n)) :=
  (reachable S T r).filter fun y => ∀ i, y i ∈ L

theorem fixed_lists {t : ℕ} (T : Fin t → Fin n) {L : Finset (Fin n)}
    (h : ThinCentralizer S w (2*r)) (hr : 0 ≤ r) (hw : w ∈ ball S (2*r))
    (hL : L ⊆ fixed w) :
    ((listImages S (2*r) T L).card:ℝ) ≤ 2 * exp (2*(volume S (36*r) - volume S r)) := by
  apply (h.fixed_images T (by positivity) hw (D:=listImages S (2*r) T L)
    (Finset.filter_subset _ _) (fun y hy => ?_)).trans
  · rw [show 18*(2*r) = 36*r by ring]
    gcongr
    exact volume_le (ball_mono <| by linarith)
  exact funext fun i => mem_fixed.mp (hL ((Finset.mem_filter.mp hy).2 i))

lemma log_two_le : log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith

lemma desc_size {m : ℕ} {a : ℝ} (hn : 20 ≤ log (n:ℝ)) (hn' : 1 ≤ n)
    (hk : 1 ≤ k) (hkn : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ))
    (hm : √(n:ℝ) ≤ (m:ℝ)) (h : (m.descFactorial k:ℝ) ≤ 2 * exp (2*a)) :
    k * log (n:ℝ) / 5 ≤ a := by
  have hn0 : 0 < (n:ℝ) := by positivity
  have h2 : 2 ≤ (n:ℝ)^(1/4:ℝ) := by
    rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hn0]
    linarith [log_two_le]
  have hm' : 2 * k ≤ √(n:ℝ) := by
    rw [Real.sqrt_eq_rpow,show (1/2:ℝ) = 1/4 + 1/4 by norm_num,Real.rpow_add hn0]
    exact mul_le_mul h2 hkn (by positivity) (by positivity)
  have he : (m:ℝ) ≤ ((m+1-k:ℕ):ℝ) + k := by exact_mod_cast (by omega : m ≤ m+1-k+k)
  have hm0 : √(n:ℝ)/2 ≤ ((m+1-k:ℕ):ℝ) := by linarith
  have hd : (√(n:ℝ)/2)^k ≤ (m.descFactorial k:ℝ) :=
    (pow_le_pow_left₀ (by positivity) hm0 _).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial m k)
  have hb := Real.log_le_log (by positivity) (hd.trans h)
  rw [Real.log_pow,Real.log_div (by positivity) (by norm_num),Real.log_sqrt (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_exp] at hb
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  nlinarith [log_two_le,mul_nonneg (sub_nonneg.mpr hn) (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) k)]

theorem increment_of_centralizer (hn : 20 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (h : ThinCentralizer S w r) (hw : w ∈ ball S r)
    (hm : √(n:ℝ) ≤ ((fixed w).card:ℝ)) (hk : 1 ≤ k) (hkn : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ))
    (hlev : Level S r k) :
    volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r) := by
  have := hlev.1
  have ha := desc_size hn (by omega) hk hkn hm (fixed_tuples h hr hw hk hlev)
  linarith

end Babai.Alt
end

noncomputable section -- Babai.Periods
/-! Exact periods, colour classes and sliding windows on cycles. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {a b d p t : ℕ}

def period (w : A n) (x : Fin n) : ℕ := Function.minimalPeriod w.val x

lemma periodic (w : A n) (x : Fin n) : x ∈ Function.periodicPts w.val := by
  rw [Function.injective_iff_periodicPts_eq_univ.mp w.val.injective]
  trivial

lemma period_pos (w : A n) (x : Fin n) : 0 < period w x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (periodic w x)

lemma period_le (w : A n) (x : Fin n) : period w x ≤ n := by
  simpa only [period,Fintype.card_fin] using
    (Function.minimalPeriod_le_card (f:=w.val) (x:=x))

lemma period_dvd : (w^a).val x = x ↔ period w x ∣ a :=
  @MulAction.pow_smul_eq_iff_minimalPeriod_dvd (Fin n) (A n) _ _ _ _ _

lemma period_pow (w : A n) (x : Fin n) (ha : 0 < a) :
    period (w^a) x = period w x / (period w x).gcd a := by
  simp only [period,Subgroup.coe_pow,Perm.coe_pow,
    Function.minimalPeriod_iterate_eq_div_gcd ha.ne']

lemma period_pow_dvd (w : A n) (x : Fin n) (ha : 0 < a) :
    period (w^a) x ∣ period w x := by
  rw [period_pow _ _ ha]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

lemma period_shift (w : A n) (x : Fin n) (a : ℕ) :
    period w ((w^a).val x) = period w x := by
  simp only [period,Subgroup.coe_pow,Perm.coe_pow,
    Function.minimalPeriod_apply_iterate (periodic w x)]

lemma period_congr (h : a ≡ b [MOD period w x]) : (w^a).val x = (w^b).val x := by
  change w^a • x = w^b • x
  have he (i : ℕ) : w^(i % period w x) • x = w^i • x :=
    MulAction.pow_smul_mod_minimalPeriod w x i
  rw [← he a,← he b,show a % period w x = b % period w x from h]

lemma period_inj (ha : a < period w x) (hb : b < period w x) :
    (w^a).val x = (w^b).val x ↔ a = b := by
  simp only [Subgroup.coe_pow,Perm.coe_pow]
  exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb

lemma commutes_apply (h : v*w = w*v) (a : ℕ) (x : Fin n) :
    v.val ((w^a).val x) = (w^a).val (v.val x) :=
  congrArg (fun g : A n => g.val x) ((Commute.pow_right h a).eq)

lemma period_commutes (h : v*w = w*v) (x : Fin n) : period w (v.val x) = period w x := by
  apply Nat.dvd_antisymm
  · rw [← period_dvd,← commutes_apply h,period_dvd.mpr (dvd_refl (period w x))]
  rw [← period_dvd]
  apply v.val.injective
  rw [commutes_apply h,period_dvd.mpr (dvd_refl (period w (v.val x)))]

def colour (w : A n) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => period w x = d

@[simp] lemma mem_colour : x ∈ colour w d ↔ period w x = d := by simp [colour]

lemma colour_fixed (h : d ∣ a) : colour w d ⊆ fixed (w^a) := by
  intro x hx
  rwa [mem_fixed,period_dvd,mem_colour.mp hx]

def segment (w : A n) (x : Fin n) (t : ℕ) :=
  (Finset.range t).image fun a => (w^a).val x

lemma mem_segment : y ∈ segment w x t ↔ ∃ a < t, (w^a).val x = y := by
  simp [segment]

lemma segment_card (h : t ≤ period w x) : (segment w x t).card = t := by
  rw [segment,Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj
  exact (period_inj ((Finset.mem_range.mp hi).trans_le h)
    ((Finset.mem_range.mp hj).trans_le h)).mp

lemma segment_colour (w : A n) (x : Fin n) (t : ℕ) :
    segment w x t ⊆ colour w (period w x) := by
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_segment.mp hy
  exact mem_colour.mpr (period_shift w x a)

lemma period_le_colour (w : A n) (x : Fin n) :
    period w x ≤ (colour w (period w x)).card := by
  exact (segment_card (le_refl (period w x))).symm.le.trans
    (Finset.card_le_card (segment_colour _ _ _))

lemma segment_agree (hu : u*w = w*u) (hv : v*w = w*v) (hy : y ∈ segment w x t) :
    u.val y = v.val y ↔ u.val x = v.val x := by
  obtain ⟨a,_,rfl⟩ := mem_segment.mp hy
  rw [commutes_apply hu,commutes_apply hv,(w^a).val.injective.eq_iff]

end Babai.Alt
end

noncomputable section -- Babai.TupleTransport
/-! The low-level initialisation and the cost of passing from transport to laws. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}

def repetitions (n k : ℕ) : ℕ := ⌈22*(k:ℝ)*log (n:ℝ)⌉₊

lemma order_log (n : ℕ) : log (Fintype.card (A n):ℝ) ≤ n*log (n:ℝ) := by
  have hc : Fintype.card (A n) ≤ n^n := by
    have h := Fintype.card_le_of_injective _ (alternatingGroup (Fin n)).subtype_injective
    rw [Fintype.card_perm,Fintype.card_fin] at h
    exact h.trans (Nat.factorial_le_pow _)
  have hp : (0:ℝ) < Fintype.card (A n) := Nat.cast_pos.mpr Fintype.card_pos
  have ht := log_le_log hp (Nat.cast_le.mpr hc)
  rwa [Nat.cast_pow,log_pow] at ht

lemma enough_steps (hn : 1 ≤ n) :
    (2:ℝ)⁻¹^repetitions n k * Fintype.card (Tuples n k) ≤ precision n k := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hsize : (Fintype.card (Tuples n k):ℝ) ≤ (n:ℝ)^k := by
    rw [tuple_card,←Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.descFactorial_le_pow n k)
  apply le_trans (mul_le_mul_of_nonneg_left hsize (by positivity))
  unfold precision
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by positivity),log_pow,log_inv,log_pow,log_inv,log_pow]
  push_cast
  have ht : 22*(k:ℝ)*log (n:ℝ) ≤ repetitions n k := Nat.le_ceil _
  linarith only [ht,mul_le_mul_of_nonneg_left half_le_log_two
    (Nat.cast_nonneg (repetitions n k))]

lemma mixing_cost (hn : 2 ≤ n) (hk : k ≤ n) (hr : 0 ≤ r) :
    mixRadius (A n) r (repetitions n k) ≤ (n:ℝ)^11 * r := by
  have h2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hL : 0 ≤ log (n:ℝ) := log_nonneg (by linarith)
  have hLn : log (n:ℝ) ≤ n := (log_le_sub_one_of_pos hp).trans (by linarith)
  have hs : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by linarith)
  have hrep : (repetitions n k:ℝ) ≤ 23*(n:ℝ)^2 := by
    have ht : (repetitions n k:ℝ) < 22*(k:ℝ)*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [ht,hs,mul_le_mul (Nat.cast_le.mpr hk) hLn hL hp.le]
  have hv : 2*log (Fintype.card (A n):ℝ)+2 ≤ 4*(n:ℝ)^2 := by
    linarith only [order_log n,hs,mul_le_mul_of_nonneg_left hLn hp.le]
  unfold mixRadius
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  apply le_trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right hrep (by positivity))
  have hw : 92 ≤ (n:ℝ)^7 :=
    (by norm_num : (92:ℝ) ≤ 2^7).trans (pow_le_pow_left₀ (by norm_num) h2 _)
  linarith only [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (n:ℝ)^4)]

lemma law_of_transport (hk : k+2 ≤ n) (hr : 0 < r)
    (h : Reaches (ball S r) (Tuples n k)) :
    Level S (mixRadius (A n) r (repetitions n k)) k := by
  have htr := transitive hk
  obtain ⟨μ,hμ⟩ := @transport_law (A n) _ (Tuples n k) _ S r _ _ htr hr h (repetitions n k)
  exact ⟨hk,μ,hμ.weaken (enough_steps (by omega))⟩

theorem transport_to_level (hk : k+2 ≤ n) (hr : 0 < r)
    (h : Reaches (ball S r) (Tuples n k)) : Level S ((n:ℝ)^11*r) k :=
  (law_of_transport hk hr h).radius (mixing_cost (by omega) (by omega) hr.le)

theorem fixed_transport (hS : Subgroup.closure (S : Set (A n)) = ⊤) (k : ℕ) :
    Reaches (ball S ((n:ℝ)^k)) (Tuples n k) := by
  apply reaches hS
  rw [tuple_card,← Nat.cast_pow]
  exact Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _)

/-- Each fixed tuple level is available at explicit polynomial cost. -/
theorem fixed_level (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : k+2 ≤ n) : Level S ((n:ℝ)^(11+k)) k := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [pow_add]
  exact transport_to_level hk (by positivity) (fixed_transport hS _)

end Babai.Alt
end
