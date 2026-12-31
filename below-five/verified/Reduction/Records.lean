import Reduction.Harmonic

noncomputable section -- Babai.Dual
/-! Use 2⟨Z,a⟩ − ‖a‖² in place of disintegrating a law.
It is affine in Z. Tests a may be chosen separately on refinements. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype Y]

def gain (f a : Y → ℝ) := 2 * pairing f a - energy a

lemma gain_zero (f : Y → ℝ) : gain f 0 = 0 := by simp [gain,pairing,energy]

lemma gain_self (f : Y → ℝ) : gain f f = energy f := by
  rw [gain,pairing_self]
  ring

lemma gain_le (f a : Y → ℝ) : gain f a ≤ energy f := by
  have p := energy_nonneg (fun x => f x + (-1:ℝ)*a x)
  rw [energy_sum] at p
  unfold gain
  linarith

lemma gain_mean (μ : Law B) (z : G → Y → ℝ) (a : Y → ℝ) :
    μ.mean (fun g => gain (z g) a) = gain (fun y => μ.mean (fun g => z g y)) a := by
  unfold gain pairing
  rw [μ.mean_sub,μ.const,μ.scale,μ.linear_sum univ (fun y g => z g y * a y)]
  congr 2
  exact sum_congr rfl (fun y _ => by
    rw [show (fun g => z g y * a y) = fun g => a y * z g y from
      funext (fun _ => mul_comm _ _),μ.scale,mul_comm])

variable [Group G] [MulAction G Y]

lemma energy_action (f : Y → ℝ) (g : G) : energy (fun y => f (g • y)) = energy f :=
  Equiv.sum_comp (MulAction.toPerm g) (fun y => f y ^ 2)

lemma gain_action (μ : Law B) (f : Y → ℝ) (a : Y → ℝ) :
    μ.mean (fun g => gain (fun y => f (g • y)) a) = gain (μ.act f) a :=
  gain_mean μ (fun g y => f (g • y)) a

variable [Fintype X] [MulAction G X]

lemma action_rows (f a : X × Y → ℝ) (g : G) :
    gain (fun z => f (g • z)) a =
      ∑ P, gain (fun y => f (P,g • y)) (fun y => a (g⁻¹ • P,y)) := by
  rw [← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm X)
    (fun P => gain (fun y => f (P,g • y)) (fun y => a (g⁻¹ • P,y)))]
  simp only [MulAction.toPerm_apply,inv_smul_smul]
  unfold gain pairing
  rw [energy_rows,Fintype.sum_prod_type,mul_sum,← sum_sub_distrib]
  rfl

/-- One law, tested on separate rows. The nonnegativity condition costs
nothing, since a test with negative contribution may be replaced by zero. -/
theorem product_rows {D : Finset G} (μ : Law B) (ν : Law C)
    (len : ∀ v ∈ B, ∀ x ∈ C, v*x ∈ D) (f : X × Y → ℝ)
    (h : ∀ (P : X) (a : G → X → Y → ℝ),
      let u := fun v => ν.mean fun x =>
        gain (fun y => f (P,(v*x) • y)) (a v ((v*x)⁻¹ • P))
      (∀ v ∈ B, 0 ≤ u v) → μ.mean u ≤ b * energy (fun y => f (P,y))) :
    energy ((μ.product ν len).act f) ≤ b * energy f := by
  classical
  let t := (μ.product ν len).act f
  rw [← gain_self,← gain_action]
  change μ.mean (fun v => ν.mean fun x => gain (fun z => f ((v*x) • z)) t) ≤ _
  let z (P : X) (v x : G) := gain (fun y => f (P,(v*x) • y))
    (fun y => t ((v*x)⁻¹ • P,y))
  have e (v : G) : ν.mean (fun x => gain (fun z => f ((v*x) • z)) t) =
      ∑ P, ν.mean (z P v) :=
    (ν.congr (fun x _ => action_rows f t (v*x))).trans (ν.linear_sum univ (fun P => z P v))
  rw [μ.congr (fun v _ => e v),μ.linear_sum univ (fun P v => ν.mean (z P v)),energy_rows,
    mul_sum]
  refine sum_le_sum fun P _ => ?_
  let a (v : G) (R : X) : Y → ℝ :=
    if 0 ≤ ν.mean (z P v) then fun y => t (R,y) else 0
  let u (v : G) := ν.mean fun x =>
    gain (fun y => f (P,(v*x) • y)) (a v ((v*x)⁻¹ • P))
  have pos (v : G) : max (ν.mean (z P v)) 0 ≤ u v := by
    by_cases d : 0 ≤ ν.mean (z P v)
    · rw [max_eq_left d]
      simp only [u,a,ite_true,d]
      exact le_rfl
    · rw [max_eq_right (le_of_not_ge d)]
      simp only [u,a,d,ite_false,gain_zero,ν.const,le_rfl]
  exact (μ.mono (fun v _ => (le_max_left _ _).trans (pos v))).trans
    (h P a (fun v _ => (le_max_right _ _).trans (pos v)))

end Babai
end

noncomputable section -- Babai.Cells
/-! Refining by an observation with a short prediction list.
Only successful outcomes are split. The second moment is on the entire fibre. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype Y] {H J : Finset G} {Z : G → Y → ℝ}

/-- Uncentred second moment, in a direction chosen after the observation. -/
def Second (H : Finset G) (Z : G → Y → ℝ) (b : ℝ) : Prop :=
  ∀ t, ∑ x ∈ H, pairing (Z x) t ^ 2 ≤ H.card * b * energy t

theorem Second.cell (h : Second H Z b) (hb : 0 ≤ b) (sub : J ⊆ H) (t : Y → ℝ) :
    ∑ x ∈ J, gain (Z x) t ≤ H.card * b := by
  rcases (energy_nonneg t).eq_or_lt with z|pos
  · have tv := energy_zero z.symm
    rw [tv]
    simp only [gain_zero,sum_const_zero]
    positivity
  apply le_of_mul_le_mul_right _ pos
  rw [sum_mul]
  refine le_trans ?_ (h t)
  have s := sum_le_sum_of_subset_of_nonneg (f:=fun x => pairing (Z x) t ^ 2) sub
    (fun _ _ _ => sq_nonneg _)
  refine le_trans (sum_le_sum fun x _ => ?_) s
  unfold gain
  nlinarith only [sq_nonneg (pairing (Z x) t - energy t)]

theorem Second.lists [DecidableEq X]
    (h : Second H Z b) (hb : 0 ≤ b) (sub : J ⊆ H)
    (obs : G → X) (cost : ((J.image obs).card:ℝ) ≤ a) (t : X → Y → ℝ) :
    ∑ x ∈ J, gain (Z x) (t (obs x)) ≤ a * (H.card * b) := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem obs hx)
    (fun x => gain (Z x) (t (obs x)))]
  have endpt := mul_le_mul_of_nonneg_right cost (show 0 ≤ (H.card:ℝ)*b by positivity)
  rw [← nsmul_eq_mul,← sum_const] at endpt
  refine (sum_le_sum fun u _ => ?_).trans endpt
  refine le_trans ?_ (h.cell hb ((filter_subset (fun x => obs x=u) J).trans sub) (t u))
  exact le_of_eq (sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]))

lemma gain_mass {u : Y → ℝ} (sub : J ⊆ H) (e : ∀ x ∈ H, energy (Z x) = energy u)
    (t : G → Y → ℝ) : ∑ x ∈ J, gain (Z x) (t x) ≤ H.card * energy u := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum fun x hx => (gain_le _ _).trans_eq (e _ (sub hx))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => energy_nonneg _)

end Babai
end

noncomputable section -- Babai.Performance
/-! Averaging over v after refining by the auxiliary record. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable {T R : Type*} {D : Finset T} {s l h : ℝ} [Fintype Y]

/-- A conditional bound in unnormalised form, uniform in choices of the
test vector made after v is known. The event A is retained. -/
def Cost (μ : Law B) (A : G → Prop) (H : Finset G) (Z : G → G → Y → ℝ) (b : ℝ) : Prop :=
  ∃ d : G → ℝ, (∀ v ∈ B, A v → 0 ≤ d v ∧ Second H (Z v) (d v)) ∧
    μ.mean (fun v => bit (A v) * d v) ≤ b

variable {H : Finset G} {Z : G → G → Y → ℝ} {μ : Law B} {A : G → Prop}

theorem Cost.list [DecidableEq X] (cov : Cost μ A H Z b) (hl : 0 ≤ l)
    (J : G → Finset G) (sub : ∀ v, J v ⊆ H)
    (valid : ∀ v ∈ B, ¬A v → J v = ∅)
    (obs : G → G → X) (pred : ∀ v ∈ B, A v → (((J v).image (obs v)).card:ℝ) ≤ l)
    (t : G → X → Y → ℝ) :
    μ.mean (fun v => ∑ x ∈ J v, gain (Z v x) (t v (obs v x))) ≤ H.card * (l*b) := by
  obtain ⟨d,up,avg⟩ := cov
  rw [mul_left_comm,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left avg (by positivity))
  rw [← μ.scale]
  apply μ.mono
  intro v hv
  by_cases act : A v
  · rw [bit_yes act,one_mul,mul_assoc]
    have q := up v hv act
    exact q.2.lists q.1 (sub _) _ (pred v hv act) _
  rw [bit_no act,zero_mul,mul_zero,valid _ hv act,sum_empty]

theorem list_mass {u : Y → ℝ} (ha : μ.prob A ≤ a)
    (e : ∀ v x, energy (Z v x) = energy u)
    (J : G → Finset G) (sub : ∀ v, J v ⊆ H)
    (valid : ∀ v ∈ B, ¬A v → J v = ∅)
    (t : G → G → Y → ℝ) :
    μ.mean (fun v => ∑ x ∈ J v, gain (Z v x) (t v x)) ≤ H.card * (a*energy u) := by
  have he := energy_nonneg u
  rw [mul_comm a,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [Law.prob,← μ.scale]
  apply μ.mono
  intro v hv
  by_cases act : A v
  · rw [bit_yes act,mul_one]
    exact gain_mass (sub _) (fun x _ => e v x) _
  rw [bit_no act,mul_zero,valid _ hv act,sum_empty]

/-- One record. A small fibre is paid for with its size threshold. -/
theorem per_record [DecidableEq X] {u : Y → ℝ}
    (ha : μ.prob A ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (e : ∀ v x, energy (Z v x) = energy u)
    (cov : h ≤ H.card → Cost μ A H Z (b*energy u))
    (J : G → Finset G) (sub : ∀ v, J v ⊆ H)
    (valid : ∀ v ∈ B, ¬A v → J v = ∅)
    (obs : G → G → X) (pred : ∀ v ∈ B, A v → (((J v).image (obs v)).card:ℝ) ≤ l)
    (t : G → X → Y → ℝ) :
    μ.mean (fun v => ∑ x ∈ J v, gain (Z v x) (t v (obs v x))) ≤
      h*(a*energy u) + H.card * (l*(b*energy u)) := by
  have he := energy_nonneg u
  have ha' := (μ.prob_nonneg A).trans ha
  rcases le_total h (H.card:ℝ) with big|small
  · exact ((cov big).list hl J sub valid obs pred t).trans (le_add_of_nonneg_left (by positivity))
  refine (list_mass ha e J sub valid (fun v x => t v (obs v x))).trans ?_
  exact (mul_le_mul_of_nonneg_right small (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))

end Babai
end

noncomputable section -- Babai.Report
/-! Record fibres. All auxiliary data are sampled uniformly as one array.
The first projection is injective on each full fibre. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable {T R : Type*} {D : Finset T} {s l h : ℝ} [Fintype Y]

namespace Report
open Classical
variable {W : Finset (G × T)} {ρ : G × T → R} {i : R}

def cell (W : Finset (G × T)) (ρ : G × T → R) (i : R) :=
  W.filter (fun z => ρ z = i)

def words (W : Finset (G × T)) (ρ : G × T → R) (i : R) :=
  (cell W ρ i).image Prod.fst

def keep (W : Finset (G × T)) (ρ : G × T → R) (i : R) (ok : T → Prop) :=
  ((cell W ρ i).filter (fun z => ok z.2)).image Prod.fst

def Recovers (W : Finset (G × T)) (ρ : G × T → R) :=
  ∀ z ∈ W, ∀ z' ∈ W, ρ z = ρ z' → z.1 = z'.1 → z = z'

lemma Recovers.unique (r : Recovers W ρ) (i : R) :
    Set.InjOn Prod.fst (cell W ρ i : Set (G × T)) := by
  intro z hz z' hz' e
  obtain ⟨hw,hi⟩ := mem_filter.mp hz
  obtain ⟨hw',hi'⟩ := mem_filter.mp hz'
  exact r _ hw _ hw' (hi.trans hi'.symm) e

lemma Recovers.size (r : Recovers W ρ) (i : R) :
    (words W ρ i).card = (cell W ρ i).card :=
  card_image_of_injOn (r.unique _)

lemma keep_sub (ok : T → Prop) : keep W ρ i ok ⊆ words W ρ i :=
  image_subset_image (filter_subset _ _)

lemma keep_none {ok : T → Prop} (h : ∀ z ∈ W, ¬ok z.2) :
    keep W ρ i ok = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨z,hz,_⟩ := mem_image.mp hx
  obtain ⟨hc,hok⟩ := mem_filter.mp hz
  exact h _ (mem_filter.mp hc).1 hok

lemma words_subset {D : Finset T} : words (C ×ˢ D) ρ i ⊆ C := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact (mem_product.mp (mem_filter.mp hz).1).1

lemma Recovers.sum_keep (r : Recovers W ρ) (ok : T → Prop) (f : G → ℝ) :
    ∑ x ∈ keep W ρ i ok, f x =
      ∑ z ∈ cell W ρ i, bit (ok z.2) * f z.1 := by
  rw [keep,sum_image ((r.unique i).mono (filter_subset _ _)),sum_filter]
  exact sum_congr rfl fun z _ => by simp [bit,ite_mul]

lemma fold (f : G × T → ℝ) :
    ∑ i ∈ W.image ρ, ∑ z ∈ cell W ρ i, f z = ∑ z ∈ W, f z :=
  sum_fiberwise_of_maps_to (fun _ hz => mem_image_of_mem ρ hz) f

lemma Recovers.total (r : Recovers W ρ) :
    ∑ i ∈ W.image ρ, ((words W ρ i).card:ℝ) = W.card := by
  simpa only [r.size,sum_const,nsmul_eq_mul,mul_one] using
    (fold (W:=W) (ρ:=ρ) (fun _ => 1))

lemma Recovers.identity (r : Recovers W ρ) (μ : Law B) (ok : G → T → Prop)
    (f : G → G → ℝ) :
    ∑ i ∈ W.image ρ, μ.mean (fun v => ∑ x ∈ keep W ρ i (ok v), f v x) =
      μ.mean (fun v => ∑ z ∈ W, bit (ok v z.2) * f v z.1) := by
  rw [← μ.linear_sum (W.image ρ) (fun i v => ∑ x ∈ keep W ρ i (ok v), f v x)]
  apply μ.congr
  intro v _
  simp_rw [r.sum_keep]
  exact fold _

end Report
end Babai
end

noncomputable section -- Babai.Refine
/-! Refine, sum over all records, and cancel the auxiliary randomness. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable {T R : Type*} {D : Finset T} {s l h : ℝ} [Fintype Y]

namespace Report
open Classical

variable {ρ : G × T → R} {Z : G → G → Y → ℝ} {μ : Law B} {A : G → Prop}
  {ok : G → T → Prop} {obs : G → G → X} {u : Y → ℝ}

/-- The observer may depend on v. The encoding does not. -/
structure Lists (W : Finset (G × T)) (ρ : G × T → R) (s h : ℝ)
    (ok : G → T → Prop) (obs : G → G → X) (l : ℝ) : Prop where
  reverse : Recovers W ρ
  count : (W.image ρ).card * h ≤ W.card * s
  predict : ∀ i ∈ W.image ρ, ∀ v, (((keep W ρ i (ok v)).image (obs v)).card:ℝ) ≤ l

theorem Lists.sum_bound (r : Lists (C ×ˢ D) ρ s h ok obs l)
    (ha : μ.prob A ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (e : ∀ v x, energy (Z v x) = energy u)
    (such : ∀ v ∈ B, ∀ d ∈ D, ok v d → A v)
    (cov : ∀ H ⊆ C, h ≤ (H.card:ℝ) → Cost μ A H Z (b*energy u))
    (t : G → X → Y → ℝ) :
    μ.mean (fun v => ∑ z ∈ C ×ˢ D, bit (ok v z.2) * gain (Z v z.1) (t v (obs v z.1))) ≤
      (C ×ˢ D).card * ((s*a + l*b)*energy u) := by
  let W := C ×ˢ D
  let j (i : R) (v : G) := keep W ρ i (ok v)
  let f (v x : G) := gain (Z v x) (t v (obs v x))
  have step (i : R) (hi : i ∈ W.image ρ) :
      μ.mean (fun v => ∑ x ∈ j i v, f v x) ≤
        h*(a*energy u) + (words W ρ i).card * (l*(b*energy u)) := by
    refine per_record ha hb hl hh e (cov _ words_subset)
      (j i) (fun _ => keep_sub _) ?_ obs (fun v _ _ => r.predict i hi v) t
    intro v hv ne
    exact keep_none (fun _ hz good => ne (such v hv _ (mem_product.mp hz).2 good))
  rw [← r.reverse.identity μ ok f]
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,r.reverse.total,← mul_assoc]
  have hn := mul_nonneg ((μ.prob_nonneg A).trans ha) (energy_nonneg u)
  exact (add_le_add_left (mul_le_mul_of_nonneg_right r.count hn) _).trans_eq (by ring)

lemma uniform_cost (hc : C.Nonempty) (hd : D.Nonempty)
    (μ : Law B) (ok : G → T → Prop) (f : G → G → ℝ) :
    μ.mean (fun v => ∑ z ∈ C ×ˢ D, bit (ok v z.2) * f v z.1) =
      (C ×ˢ D).card * μ.mean (fun v =>
        (Law.uniform hd).prob (ok v) * (Law.uniform hc).mean (f v)) := by
  rw [← μ.scale]
  apply μ.congr
  intro v _
  have cp : (C.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hc).ne'
  have dp : (D.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hd).ne'
  rw [sum_product,card_product,Nat.cast_mul]
  change ∑ x ∈ C, ∑ d ∈ D, bit (ok v d) * f v x =
    _ * (((D.card:ℝ)⁻¹ * ∑ d ∈ D, bit (ok v d)) * ((C.card:ℝ)⁻¹ * ∑ x ∈ C, f v x))
  simp_rw [← sum_mul,← mul_sum]
  field_simp

theorem Lists.estimate (hc : C.Nonempty) (hd : D.Nonempty)
    (r : Lists (C ×ˢ D) ρ s h ok obs l)
    (ha : μ.prob A ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (e : ∀ v x, energy (Z v x) = energy u)
    (such : ∀ v ∈ B, ∀ d ∈ D, ok v d → A v)
    (cov : ∀ H ⊆ C, h ≤ (H.card:ℝ) → Cost μ A H Z (b*energy u))
    (t : G → X → Y → ℝ) :
    μ.mean (fun v => (Law.uniform hd).prob (ok v) *
      (Law.uniform hc).mean (fun x => gain (Z v x) (t v (obs v x)))) ≤
      (s*a + l*b)*energy u := by
  have H := r.sum_bound ha hb hl hh e such cov t
  rw [uniform_cost hc hd μ ok (fun v x => gain (Z v x) (t v (obs v x)))] at H
  exact le_of_mul_le_mul_left H
    (Nat.cast_pos.mpr (card_pos.mpr (hc.product hd)))

end Report
end Babai
end

noncomputable section -- Babai.Predict
/-! A single record-based comparison. The lower bound for prediction is
uniform in v. The upper bound for membership and the covariance estimate
are averaged over v for each independent V. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Group G] [MulAction G X]
  {p s l h : ℝ} {μ : Law B} {A : G → G → Prop} {P : X}

def observing (P : X) (v x : G) := (v*x)⁻¹ • P

/-- p bounds the success probability below, a bounds membership above,
s is the loss from small fibres below size h, l the list-size bound. -/
def Predicts (μ : Law B) (P : X) (A : G → G → Prop) (p a s l h : ℝ) : Prop :=
  ∃ (T R : Type) (D : Finset T) (hd : D.Nonempty)
    (ok : G → G → T → Prop) (ρ : G → G × T → R),
    (∀ v ∈ B, p ≤ μ.mean fun V => (Law.uniform hd).prob (ok V v)) ∧
    (∀ V ∈ B, μ.prob (A V) ≤ a) ∧
    (∀ V ∈ B, ∀ v ∈ B, ∀ d ∈ D, ok V v d → A V v) ∧
    (∀ V ∈ B, Report.Lists (B ×ˢ D) (ρ V) s h (ok V) (observing P) l)

variable [Fintype Y] [MulAction G Y]

def shifted (u : Y → ℝ) (v x : G) : Y → ℝ := fun y => u ((v*x) • y)

theorem Predicts.gain_bound (r : Predicts μ P A p a s l h)
    (hB : B.Nonempty) (hp : 0 < p) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (price : s*a + l*b ≤ p*c)
    (u : Y → ℝ)
    (cov : ∀ V ∈ B, ∀ H ⊆ B, h ≤ (H.card:ℝ) →
      Cost μ (A V) H (shifted u) (b*energy u))
    (t : G → X → Y → ℝ) :
    let f := fun v => (Law.uniform hB).mean fun x =>
      gain (shifted u v x) (t v (observing P v x))
    (∀ v ∈ B, 0 ≤ f v) → μ.mean f ≤ c * energy u := by
  intro f pos
  obtain ⟨T,R,D,hd,ok,ρ,lower,upper,valid,lists⟩ := r
  have e (v x : G) : energy (shifted u v x) = energy u := energy_action _ _
  let w (V v : G) := (Law.uniform hd).prob (ok V v)
  have q : μ.mean (fun V => μ.mean (fun v => w V v * f v)) ≤
      (s*a + l*b)*energy u :=
    μ.cap _ _ (fun V hV => (lists V hV).estimate hB hd
      (upper V hV) hb hl hh e (valid V hV) (cov V hV) t)
  rw [μ.swap μ (fun V v => w V v * f v)] at q
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  refine le_trans ?_ (q.trans (mul_le_mul_of_nonneg_right price (energy_nonneg _)))
  rw [← μ.scale]
  apply μ.mono
  intro v hv
  refine (mul_le_mul_of_nonneg_right (lower v hv) (pos v hv)).trans_eq ?_
  rw [mul_comm,← μ.scale]
  exact μ.congr fun _ _ => mul_comm _ _

end Babai
end

noncomputable section -- Babai.Amplify
/-! A single law hitting the harmonic layers reaches the next level
at constant radius cost. All rates are independent of n and k. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n i j k t q m : ℕ} {S B C : Finset (A n)} {r s a b ε : ℝ}
  {μ : Law B} {ν : Law C}

def rate (n k : ℕ) (a : ℝ) := ((n:ℝ)^(a*k))⁻¹

lemma precision_rate (hn : 1 ≤ n) (ha : a ≤ 20) :
    (precision n k)^2 ≤ rate n k a := by
  have h : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have p := zero_lt_one.trans_le h
  rw [precision,rate,inv_pow,← pow_mul,← Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  apply rpow_le_rpow_of_exponent_le h
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) k)]

lemma rate_power (hn : 1 ≤ n) (ht : t ≤ n) (hs : t ≤ 2*k) (h : 44 ≤ a*m) :
    rate n k a ^ m ≤ (precision n t * (Fintype.card (Tuples n t):ℝ)⁻¹)^2 := by
  have p : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le p
  have f : (Fintype.card (Tuples n t):ℝ) ≤ (n:ℝ)^t := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n t
  rw [rate,precision,inv_pow,← mul_inv,inv_pow]
  · have hp : (0:ℝ) < Fintype.card (Tuples n t) := by
      have : Nonempty (Tuples n t) := ⟨Fin.castLEEmb ht⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    apply inv_anti₀ (by positivity)
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left f (pow_nonneg np.le (10*t))) 2).trans
    rw [← pow_add,← pow_mul,← Real.rpow_natCast,← Real.rpow_mul_natCast np.le]
    apply rpow_le_rpow_of_exponent_le p
    have hs' : (t:ℝ) ≤ 2*k := by exact_mod_cast hs
    push_cast
    linarith only [hs',mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]

theorem level_of_layers (hr : 0 ≤ r)
    (hk : k ≤ t) (ht : t+2 ≤ n) (hs : t ≤ 2*k)
    (ha : 0 < a) (ha' : a ≤ 20)
    (μ ν : Law (ball S r)) (hm : μ.Mixes (Tuples n k) (precision n k))
    (next : ∀ j, k < j → j ≤ t →
      OnLayer (μ.product ν (D:=ball S (2*r)) (fun _ hx _ hy =>
        ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hx hy))) j (rate n k a)) :
    Level S (2*(⌈44/a⌉₊:ℝ)*r) t := by
  have hn : 1 ≤ n := by omega
  have len : ∀ x ∈ ball S r, ∀ y ∈ ball S r, x*y ∈ ball S (2*r) :=
    fun _ hx _ hy => ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hx hy)
  have base := (hm.damps.mono (precision_rate hn ha')).right ν len
  have dp := all_layers hk ht base next
  have nn : 0 ≤ rate n k a := by unfold rate; positivity
  let m := ⌈44/a⌉₊
  obtain ⟨η,hη⟩ := iterate_damping _ (by positivity) nn dp m
  have en : 44 ≤ a*m := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have ne : Nonempty (Tuples n t) := ⟨Fin.castLEEmb (by omega)⟩
  have close := hη.mixes (pow_nonneg nn _) (by unfold precision; positivity)
    (rate_power hn (by omega) hs en)
  exact ⟨ht,_,close.enlarge (ball_mono (by unfold m;exact le_of_eq (by ring)))⟩

end Babai.Alt
end

noncomputable section -- Babai.ApplyLists
/-! The estimate on new harmonic layers from prediction lists and an
average covariance bound, for one common law at all lengths. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n i j k t q m : ℕ} {S B C : Finset (A n)} {r s a b ε : ℝ}
  {μ : Law B} {ν : Law C}

variable {p : ℕ}

def Avoids (P : Tuples n p) (u : Tuples n q → ℝ) : Prop :=
  ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j

lemma disjoint_cut (f : Tuples n (p+q) → ℝ) (P : Tuples n p) :
    Avoids P (fun y => Babai.marginal (cut p q) f (P,y)) := by
  intro y hy i j eq
  apply hy
  apply Finset.sum_eq_zero
  intro z _
  have ne : cut p q z ≠ (P,y) := by
    intro h
    have u : z (Fin.castAdd q i) = P i := DFunLike.congr_fun (congrArg Prod.fst h) i
    have v : z (Fin.natAdd p j) = y j := DFunLike.congr_fun (congrArg Prod.snd h) j
    have e := congrArg Fin.val (z.injective (u.trans (eq.trans v.symm)))
    rw [Fin.val_castAdd,Fin.val_natAdd] at e
    omega
  rw [bit_no ne,zero_mul]

/-- All local bounds can depend on the prefix, except the overall rate. -/
def LayerData (μ : Law B) (p q : ℕ) (c : ℝ) : Prop :=
  ∀ P : Tuples n p, ∃ (event : A n → A n → Prop) (prob a s l h b : ℝ),
    0 < prob ∧ 0 ≤ b ∧ 0 ≤ l ∧ 0 ≤ h ∧ s*a + l*b ≤ prob*c ∧
    Predicts μ P event prob a s l h ∧
    ∀ u : Tuples n q → ℝ, Harmonic u → Avoids P u →
      ∀ V ∈ B, ∀ H ⊆ B, h ≤ (H.card:ℝ) → Cost μ (event V) H (shifted u) (b*energy u)

theorem LayerData.damp (data : LayerData μ p q a) (hB : B.Nonempty)
    (len : ∀ v ∈ B, ∀ x ∈ B, v*x ∈ C) :
    OnLayer (μ.product (Law.uniform hB) len) (p+q) a := by
  intro f hf
  let η := μ.product (Law.uniform hB) len
  rw [← energy_marginal (cut_inj p q) (η.act f),← η.act_marginal (cut_action p q),
    ← energy_marginal (cut_inj p q) f]
  apply product_rows
  intro P t
  obtain ⟨event,prob,c,s,l,h,b,hprob,hb,hl,hh,price,pred,cov⟩ := data P
  exact pred.gain_bound hB hprob hb hl hh price _ (cov _ (hf.rows P) (disjoint_cut f P)) t

/-- Data for every needed split give a single law at the top length t.
All powers and radii are explicit. -/
theorem promotion (hr : 0 ≤ r) (hk : k ≤ t) (ht : t+2 ≤ n) (hs : t ≤ 2*k)
    (ha : 0 < a) (ha' : a ≤ 20)
    (μ : Law (ball S r)) (hm : μ.Mixes (Tuples n k) (precision n k))
    (data : ∀ j, k < j → j ≤ t → ∃ p q, j = p+q ∧ LayerData μ p q (rate n k a)) :
    Level S (2*(⌈44/a⌉₊:ℝ)*r) t := by
  apply level_of_layers hr hk ht hs ha ha' μ (Law.uniform ⟨1,one_ball _ _⟩) hm
  intro j lo hi
  obtain ⟨p,q,rfl,d⟩ := data j lo hi
  apply d.damp

end Babai.Alt
end

noncomputable section -- Babai.Pin
/-! Simultaneous forward and inverse prescriptions. The law is arbitrary
apart from the stated tuple mixing estimate. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

def inside (P : Tuples n p) (F : Finset (Fin n)) : Prop := ∀ i, P i ∈ F

def pin (P : Tuples n p) (F : Finset (Fin n)) (v : A n) := inside (v⁻¹ • P) F

def trays (p : ℕ) (F : Finset (Fin n)) := univ.map (inLabels p F)

lemma trays_card (p : ℕ) (F : Finset (Fin n)) : ((trays p F).card:ℝ) = slots F.card p := by
  simp only [trays,card_map,card_univ,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_coe,slots]

lemma mem_trays (P : Tuples n p) : P ∈ trays p F ↔ inside P F := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    exact fun i => (x i).2
  intro h
  let x : Fin p ↪ F :=
    ⟨fun i => ⟨P i,h i⟩,fun _ _ e => P.injective (congrArg Subtype.val e)⟩
  exact mem_map.mpr ⟨x,mem_univ _,rfl⟩

lemma bit_pin (P : Tuples n p) (F : Finset (Fin n)) (v : A n) :
    bit (pin P F v) = ∑ T ∈ trays p F, bit (v • T = P) := by
  have e (T : Tuples n p) : (v • T = P) = (T = v⁻¹ • P) :=
    propext (eq_inv_smul_iff.symm)
  simp_rw [e]
  by_cases h : pin P F v
  · have g := (mem_trays _).mpr h
    rw [bit_yes h,sum_eq_single_of_mem _ g (fun _ _ he => bit_no he),bit_yes rfl]
  have g : (v⁻¹ • P) ∉ trays p F := mt (mem_trays _).mp h
  rw [bit_no h]
  symm
  apply sum_eq_zero
  intro T hT
  exact bit_no (fun he => g (he ▸ hT))

lemma mix_point {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    {D : Finset G} {η : Law D} (m : η.Mixes X ε) (x y : X) :
    |η.prob (fun g => g • x = y) - (Fintype.card X:ℝ)⁻¹| ≤
      ε * (Fintype.card X:ℝ)⁻¹ :=
  (@Law.mixes_iff G X _ _ D ε _ η (fun _ _ => Classical.propDecidable _)).mp m x y

lemma pin_cost (P : Tuples n p) (F : Finset (Fin n))
    (hm : μ.Mixes (Tuples n p) ε) :
    slots F.card p * ((1-ε)*(slots n p)⁻¹) ≤ μ.prob (pin P F) ∧
      μ.prob (pin P F) ≤ slots F.card p * ((1+ε)*(slots n p)⁻¹) := by
  rw [Law.prob,μ.congr (fun v _ => bit_pin P F v),
    μ.linear_sum _ (fun T v => bit (v • T = P)),← trays_card p F,← slots_card]
  have e (T : Tuples n p) :
      (1-ε)*(Fintype.card (Tuples n p):ℝ)⁻¹ ≤ μ.mean (fun v => bit (v • T = P)) ∧
      μ.mean (fun v => bit (v • T = P)) ≤ (1+ε)*(Fintype.card (Tuples n p):ℝ)⁻¹ := by
    have h : |μ.mean (fun v => bit (v • T = P)) - (Fintype.card (Tuples n p):ℝ)⁻¹| ≤
        ε * (Fintype.card (Tuples n p):ℝ)⁻¹ := mix_point hm T P
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  rw [← nsmul_eq_mul,← sum_const,← nsmul_eq_mul,← sum_const]
  exact ⟨sum_le_sum fun T _ => (e T).1,sum_le_sum fun T _ => (e T).2⟩

def Apart (P : Tuples n p) (z : Tuples n b) : Prop := ∀ i j, P i ≠ z j

lemma Apart.smul {P : Tuples n p} {z : Tuples n b} (e : Apart P z) (v : A n) :
    Apart (v • P) (v • z) :=
  fun i j => v.val.injective.ne (e i j)

lemma Apart.of_smul {P : Tuples n p} {z : Tuples n b} (v : A n)
    (e : Apart (v • P) (v • z)) : Apart P z := by
  exact fun i j eq => e i j (congrArg v.val eq)

lemma Apart.join {P : Tuples n p} {z : Tuples n b} (e : Apart P z) :
    ∃ w : Tuples n (p+b), cut p b w = (P,z) := by
  have inj : Function.Injective (Fin.append P z) := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact fun a => congrArg (Fin.castAdd b) (P.injective a)
    · exact fun a => (e _ _ a).elim
    · exact fun a => (e _ _ a.symm).elim
    exact fun a => congrArg (Fin.natAdd p) (z.injective a)
  exact ⟨⟨_,inj⟩,Prod.ext (Function.Embedding.ext (Fin.append_left P z))
    (Function.Embedding.ext (Fin.append_right P z))⟩

lemma prescriptions (P T : Tuples n p) (y z : Tuples n b)
    (hm : μ.Mixes (Tuples n (p+b)) ε) (h₁ : Apart P y) (h₂ : Apart T z) :
    |μ.prob (fun v => v • T = P ∧ v • z = y) - (slots n (p+b))⁻¹| ≤
      ε * (slots n (p+b))⁻¹ := by
  obtain ⟨w,hw⟩ := h₂.join
  obtain ⟨u,hu⟩ := h₁.join
  have e : μ.prob (fun v => v • T = P ∧ v • z = y) = μ.prob (fun v => v • w = u) := by
    apply μ.prob_congr
    intro v _
    rw [← (cut_inj p b).eq_iff (a:=v • w),cut_action,hw,hu,Prod.smul_mk,Prod.mk.injEq]
  rw [e,← slots_card]
  exact mix_point hm w u

end Babai.Alt
end
