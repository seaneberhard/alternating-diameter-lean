import Formation.Step16
import Reduction.Lists

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Improved/OrbitKernel.lean -/
/-!
# Symmetry of the rows of harmonic projection

A row corresponding to x is invariant under every relabelling fixing
the prefix and x. In particular, at the other positions the entries of
a one-coordinate fibre are either zero or all equal.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Equiv

def point (x : Tuples n q) : Tuples n q → ℝ := fun y => if y=x then 1 else 0

lemma pairing_symm {X : Type} [Fintype X] (u v : X → ℝ) : pairing v u = pairing u v :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma Projects.pair (a : Projects P u w) (b : Valid P v) : pairing w v = pairing u v := by
  have z := a.rule _ b
  simp only [pairing,Pi.sub_apply,sub_mul,sum_sub_distrib] at z
  exact (sub_eq_zero.mp z).symm

lemma Projects.entry {x : Tuples n q} (a : Projects P (point x) w) (b : Valid P u) :
    pairing u w = u x := by
  rw [pairing_symm,a.pair b]
  simp [point,pairing]

lemma Projects.reproduce {x : Tuples n q} (a : Projects P (point x) v)
    (b : Projects P u w) : w x = pairing u v :=
  (a.entry b.sub).symm.trans (b.pair a.sub)

lemma Projects.unique (a : Projects P u v) (b : Projects P u w) : v = w := by
  funext x
  obtain ⟨_,h⟩ := projects P (point x)
  exact (h.reproduce a).trans (h.reproduce b).symm

def move (σ : Perm (Fin n)) (q : ℕ) : Equiv.Perm (Tuples n q) where
  toFun x := x.trans σ.toEmbedding
  invFun x := x.trans σ.symm.toEmbedding
  left_inv x := by apply Function.Embedding.ext;intro i;exact σ.symm_apply_apply _
  right_inv x := by apply Function.Embedding.ext;intro i;exact σ.apply_symm_apply _

@[simp] theorem move_apply (σ : Perm (Fin n)) (x : Tuples n q) (i : Fin q) :
    move σ q x i = σ (x i) := rfl

lemma Valid.move_back (a : Valid P w) {σ : Perm (Fin n)} (h : ∀ i, σ (P i)=P i) :
    Valid P (w ∘ move σ q) := by
  constructor
  · intro i hi e
    funext y
    have k := congrFun (a.1 i hi e) (move σ i y)
    rw [Babai.marginal,← Equiv.sum_comp (move σ q)] at k
    have eq (x : Tuples n q) : face e (move σ q x) = move σ i (face e x) := rfl
    simp only [Babai.marginal,Function.comp_apply,eq,Equiv.apply_eq_iff_eq] at k ⊢
    exact k
  intro x hx i j e
  apply a.2 _ hx i j
  rw [move_apply,←e,h]

lemma Projects.constant {x : Tuples n q} (a : Projects P (point x) w)
    {σ : Perm (Fin n)} (hp : ∀ i, σ (P i) = P i) (hx : ∀ i, σ (x i) = x i)
    (y : Tuples n q) : w (move σ q y) = w y := by
  suffices Projects P (point x) (w ∘ move σ q) from congrFun (this.unique a) y
  refine ⟨a.sub.move_back hp,?_⟩
  intro z hz
  have b := a.rule (z ∘ move σ.symm q)
    (hz.move_back fun i => σ.symm_apply_eq.mpr (hp i).symm)
  rw [pairing,← Equiv.sum_comp (move σ q)] at b
  refine Eq.trans (sum_congr rfl (fun u _ => ?_)) b
  have h : move σ q x = x := by apply Function.Embedding.ext;intro i;exact hx i
  have eh : move σ q u = x ↔ u = x := by
    exact (iff_of_eq (congrArg (fun v => move σ q u = v) h.symm)).trans
      (move σ q).injective.eq_iff
  have l : move σ.symm q (move σ q u) = u := (move σ q).symm_apply_apply _
  simp only [point,Pi.sub_apply,Function.comp_apply,l,eh]

end Diameter250.Split
end
end

section
/- Improved/RowBound.lean -/
/-!
# Absolute row sums

On a coordinate fibre, terms outside the letters of x have a common
weak sign. Harmonicity lets us charge their sum to the other entries.
Do this one coordinate at a time. On the remaining box there are at
most q^q entries, and each entry of an orthogonal projection is at
most one in absolute value.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Function
variable {x : Tuples n q}

lemma fibre_constant (a : Projects P (point x) w) (i : Fin q) (z : Fin q → Fin n)
    {b c : Fin n} (hb : b ∉ univ.image x) (hc : c ∉ univ.image x)
    (ub : padded w (update z i b) ≠ 0) (uc : padded w (update z i c) ≠ 0) :
    padded w (update z i b) = padded w (update z i c) := by
  have xb : Function.Injective (update z i b) := by
    by_contra h
    exact ub (padded_bad _ _ h)
  have xc : Function.Injective (update z i c) := by
    by_contra h
    exact uc (padded_bad _ _ h)
  let y : Tuples n q := ⟨_,xb⟩
  let y' : Tuples n q := ⟨_,xc⟩
  change padded w y ≠ 0 at ub
  change padded w y' ≠ 0 at uc
  rw [padded_at] at ub uc
  change padded w y = padded w y'
  rw [padded_at,padded_at]
  have yb : y i = b := update_self _ _ _
  have yc : y' i = c := update_self _ _ _
  have hp (l) : Equiv.swap b c (P l) = P l := by
    apply Equiv.swap_apply_of_ne_of_ne
    · rw [←yb]; exact a.sub.2 _ ub _ _
    rw [←yc]; exact a.sub.2 _ uc _ _
  have hx (l) : Equiv.swap b c (x l) = x l :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hb (mem_image.mpr ⟨_,mem_univ _,h⟩))
      (fun h => hc (mem_image.mpr ⟨_,mem_univ _,h⟩))
  have e : move (Equiv.swap b c) q y = y' := by
    apply Function.Embedding.ext
    intro j
    rw [move_apply]
    by_cases h : j=i
    · rw [h,yb,yc,Equiv.swap_apply_left]
    have same : y j = y' j := by
      change update z i b j = update z i c j
      rw [update_of_ne h,update_of_ne h]
    rw [Equiv.swap_apply_of_ne_of_ne _ _]
    · exact same
    · rw [←yb];exact y.injective.ne h
    rw [same,←yc];exact y'.injective.ne h
  exact (e ▸ a.constant hp hx y : w y' = w y).symm

lemma fibre_abs {X : Type} [Fintype X] (s : Finset X) (f : X → ℝ)
    (zero : ∑ z, f z = 0) (same : ∀ b c, b ∉ s → c ∉ s →
      f b ≠ 0 → f c ≠ 0 → f b = f c) :
    ∑ z, |f z| ≤ 2 * ∑ z ∈ s, |f z| := by
  rw [←sum_add_sum_compl s] at zero ⊢
  have e : ∑ z ∈ sᶜ, |f z| = |∑ z ∈ sᶜ, f z| := by
    by_cases a : ∀ z ∈ sᶜ, 0 ≤ f z
    · exact (sum_congr rfl (fun z hz => abs_of_nonneg (a z hz))).trans
        (abs_of_nonneg (sum_nonneg a)).symm
    push Not at a
    obtain ⟨b,hb,h⟩ := a
    have a' : ∀ z ∈ sᶜ, f z ≤ 0 := by
      intro z hz
      by_cases u : f z = 0
      · exact u.le
      rw [same _ _ (mem_compl.mp hz) (mem_compl.mp hb) u h.ne];exact h.le
    rw [abs_of_nonpos (sum_nonpos a'),←sum_neg_distrib]
    exact sum_congr rfl (fun z hz => abs_of_nonpos (a' z hz))
  rw [e,show ∑ z ∈ sᶜ, f z = -(∑ z ∈ s,f z) by linarith,abs_neg,two_mul]
  exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)

def restrictTo (F : Finset (Fin n)) (D : Finset (Fin q)) (w : Tuples n q → ℝ)
    (z : Fin q → Fin n) := if ∀ i ∈ D, z i ∈ F then |padded w z| else 0

lemma sum_updates (i : Fin q) (f : (Fin q → Fin n) → ℝ) :
    ∑ z, ∑ b : Fin n, f (update z i b) = n * ∑ z, f z := by
  let sw : (Fin q → Fin n) × Fin n → (Fin q → Fin n) × Fin n :=
    fun t => (update t.1 i t.2,t.1 i)
  have inv : Involutive sw := by
    rintro ⟨z,b⟩
    simp [sw]
  have e := Equiv.sum_comp inv.toPerm (fun t => f t.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at e
  exact e

lemma restrict_one (a : Projects P (point x) w) {D : Finset (Fin q)}
    {i} (hi : i ∉ D) (z : Fin q → Fin n) :
    ∑ b : Fin n, restrictTo (univ.image x) D w (update z i b) ≤
    2 * ∑ b : Fin n, restrictTo (univ.image x) (insert i D) w (update z i b) := by
  have kept (b : Fin n) : (∀ j ∈ D, update z i b j ∈ univ.image x) ↔
      ∀ j ∈ D, z j ∈ univ.image x := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
  simp only [restrictTo,forall_mem_insert,update_self,kept]
  by_cases ok : ∀ j ∈ D, z j ∈ univ.image x
  · simp only [iff_true_intro ok,ite_true,and_true,←sum_filter,filter_mem_eq_inter,univ_inter]
    apply fibre_abs
    · exact a.sub.1.vary i (update z i) (fun _ => update_self _ _ _)
        (fun b c j h => by rw [update_of_ne h,update_of_ne h])
    exact fun _ _ => fibre_constant a i z
  simp only [iff_false_intro ok,and_false,ite_false,sum_const_zero,mul_zero,le_refl]

end Diameter250.Split
end
end

section
/- Improved/RowNorm.lean -/
/-!
# Projection estimates
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Function
variable {x : Tuples n q}

lemma restricted (a : Projects P (point x) w) (D : Finset (Fin q)) :
    ∑ z, |padded w z| ≤
      2 ^ D.card * ∑ z, restrictTo (univ.image x) D w z := by
  induction D using Finset.induction_on with
  | empty => simp [restrictTo]
  | @insert i D hi ih =>
    have h := sum_le_sum (s:=univ) (fun z _ => restrict_one a hi z)
    rw [←mul_sum,sum_updates,sum_updates,mul_left_comm] at h
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) (x i).isLt
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h hn) (by positivity))

lemma Projects.at_most_one (a : Projects P (point x) w) (y : Tuples n q) :
    |w y| ≤ 1 := by
  have h := (coord_sq w y).trans a.energy_le
  simp [energy,point] at h
  exact h

def rowCost (q : ℕ) : ℝ := 2^q * (q:ℝ)^q

lemma Projects.row_bound (a : Projects P (point x) w) :
    ∑ y, |w y| ≤ rowCost q := by
  let r := fun z => restrictTo (univ.image x) univ w z
  have htotal : ∑ y, |w y| ≤ ∑ z, |padded w z| := by
    have h := sum_le_sum_of_subset_of_nonneg
      (s:=univ.image (showTuple (n:=n) (q:=q))) (t:=univ)
      (f:=fun z => |padded w z|) (subset_univ _) (fun _ _ _ => abs_nonneg _)
    rw [sum_image showTuple_inj.injOn] at h
    simpa only [showTuple,padded_at] using h
  have hbox : ∑ z, r z ≤ (q:ℝ)^q := by
    let onBox : (Fin q → Fin q) → Fin q → Fin n := fun g i => x (g i)
    have surj (z : Fin q → Fin n) (ok : ∀ i ∈ univ, z i ∈ univ.image x) :
        z ∈ univ.image onBox := by
      have hs (i) : ∃ b, x b = z i := (mem_image.mp (ok i (mem_univ _))).imp
        fun _ a => a.2
      choose g hg using hs
      exact mem_image.mpr ⟨g,mem_univ _,funext hg⟩
    calc
      _ = ∑ z ∈ univ.image onBox, r z := by
        symm
        apply sum_subset (subset_univ _)
        intro z _ h
        exact ite_eq_right (fun ok => h (surj z ok))
      _ ≤ ∑ _z ∈ univ.image onBox, (1:ℝ) := by
        apply sum_le_sum
        intro z _
        unfold r restrictTo
        split
        · by_cases h : Injective z
          · change |padded w (⟨z,h⟩ : Tuples n q)| ≤ 1
            rw [padded_at];exact a.at_most_one _
          rw [padded_bad _ _ h,abs_zero];norm_num
        exact zero_le_one
      _ ≤ (q:ℝ)^q := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (card_image_le.trans_eq (by simp :
          (univ : Finset (Fin q → Fin q)).card = q^q))
  have z := restricted a univ
  rw [card_univ,Fintype.card_fin] at z
  exact htotal.trans (z.trans (mul_le_mul_of_nonneg_left hbox (by positivity)))

lemma Projects.sup_bound (a : Projects P u w) {M : ℝ} (h : ∀ y, |u y| ≤ M)
    (hM : 0 ≤ M) (x : Tuples n q) : |w x| ≤ rowCost q * M := by
  obtain ⟨v,b⟩ := projects P (point x)
  rw [b.reproduce a]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:= (∑ y, |v y|) * M) ?_ (mul_le_mul_of_nonneg_right b.row_bound hM)
  rw [sum_mul]
  exact sum_le_sum (fun y _ => by
    rw [abs_mul,mul_comm];exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))

lemma Projects.sum_bound (a : Projects P u w) : ∑ y, |w y| ≤ rowCost q * ∑ y, |u y| := by
  choose r h using (fun x : Tuples n q => projects P (point x))
  have sym (x y) : r x y = r y x := by
    rw [←(h y).entry (h x).sub,pairing_symm,(h x).entry (h y).sub]
  calc
    _ ≤ ∑ x, ∑ y, |r y x| * |u y| := by
      apply sum_le_sum
      intro x _
      rw [(h x).reproduce a]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum (fun y _ => by rw [abs_mul,sym y x,mul_comm])
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun y _ => by
        rw [←sum_mul];exact mul_le_mul_of_nonneg_right (h y).row_bound (abs_nonneg _)

end Diameter250.Split
end
end

section
/- Improved/Truncate.lean -/
/-!
# Split before choosing the record

Keep the large entries, then project back into the allowed space.
Take the complement inside the same space. This lets the sparse and
bounded parts use unrelated prediction schemes.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}


def part (M : ℝ) (u : Tuples n q → ℝ) : Tuples n q → ℝ :=
  fun y => if M⁻¹ < |u y| then u y else 0

lemma abs_part (M : ℝ) (u : Tuples n q → ℝ) (y) : |part M u y| = spikes M u y := by
  unfold part spikes
  split <;> simp

lemma abs_rest (M : ℝ) (u : Tuples n q → ℝ) (y) : |(u - part M u) y| = low M u y := by
  rw [Pi.sub_apply]
  unfold part low
  split <;> simp

lemma norm_both (M : ℝ) (u : Tuples n q → ℝ) :
    energy (part M u) + energy (u - part M u) = energy u := by
  rw [energy,energy,energy,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [Pi.sub_apply]
  unfold part
  split <;> simp

theorem decompose (a : Valid P u) {M : ℝ} (hM : 0 < M) (hu : energy u ≤ 1) :
    ∃ v w, u = v + w ∧ Valid P v ∧ Valid P w ∧ energy v ≤ 1 ∧ energy w ≤ 1 ∧
      (∑ y, |v y|) ≤ rowCost q * M ∧ ∀ y, |w y| ≤ rowCost q * M⁻¹ := by
  obtain ⟨v,b⟩ := projects P (part M u)
  have c := b.complement a
  have mass := norm_both M u
  have norm : energy v + energy (u - v) ≤ 1 :=
    (add_le_add b.energy_le c.energy_le).trans (mass.le.trans hu)
  refine ⟨v,u-v,(by abel),b.sub,c.sub,
    (le_add_of_nonneg_right (energy_nonneg _)).trans norm,
    (le_add_of_nonneg_left (energy_nonneg _)).trans norm,
    b.sum_bound.trans ?_, c.sup_bound ?_ (by positivity)⟩
  · simp only [abs_part]
    exact mul_le_mul_of_nonneg_left (spikes_sum hM hu) (by unfold rowCost;positivity)
  intro y
  rw [abs_rest]
  exact low_le hM _ _

end Diameter250.Split
end
end

section
/- Improved/Saving.lean -/
/-!
# A unit bound for the gain

Success may vary with the group element. We are free to discard
negative gains before applying a lower bound on success. The covariance
budget here is absolute on the unit ball.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

variable {B C : Finset (A n)} {μ : Babai.Law B} {hB : B.Nonempty}
  {a b c H l s prob : ℝ} {event : A n → A n → Prop}


def Saving (μ : Babai.Law B) (hB : B.Nonempty) (P : Tuples n p) (u : Tuples n q → ℝ)
    (c : ℝ) := ∀ t : A n → Tuples n p → Tuples n q → ℝ, (μ.mean fun v =>
  (Babai.Law.uniform hB).mean fun x => gain (shifted u v x) (t v (observing P v x))) ≤ c

lemma from_record (r : Predicts μ P event prob a s l H)
    (hp : 0 < prob) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ H)
    (price : s*a + l*b ≤ prob*c) (sa : 0 ≤ s*a) (hc : 0 ≤ c)
    (hu : energy u ≤ 1)
    (cov : ∀ V ∈ B, ∀ T ⊆ B, H ≤ (T.card:ℝ) → Cost μ (event V) T (shifted u) b) :
    Saving μ hB P u c := by
  intro t
  let ν := Babai.Law.uniform hB
  let g (v x : A n) := gain (shifted u v x) (t v (observing P v x))
  rcases (energy_nonneg u).eq_or_lt with z|pos
  · refine μ.cap _ _ fun v _ => ν.cap _ _ fun x _ => (gain_le _ _).trans ?_
    exact (energy_action u (v*x)).le.trans (z.ge.trans hc)
  let t' (v : A n) (R : Tuples n p) : Tuples n q → ℝ :=
    if 0 ≤ ν.mean (g v) then t v R else 0
  let f (v : A n) := ν.mean fun x => gain (shifted u v x) (t' v (observing P v x))
  have high (v) : max (ν.mean (g v)) 0 ≤ f v := by
    by_cases d : 0 ≤ ν.mean (g v)
    · rw [max_eq_left d]
      simp only [f,t',d,ite_true];exact le_rfl
    · rw [max_eq_right (le_of_not_ge d)]
      simp only [f,t',d,ite_false,gain_zero,ν.const,le_refl]
  have newprice : s*a + l*(b/energy u) ≤ prob*(c/energy u) := by
    rw [←mul_div_assoc,←mul_div_assoc,le_div_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
    exact (add_le_add (mul_le_of_le_one_right sa hu) le_rfl).trans price
  have bound := r.gain_bound hB hp (div_nonneg hb pos.le) hl hh newprice u
    (fun V hv T ht big => by rw [div_mul_cancel₀ _ pos.ne'];exact cov _ hv _ ht big)
    t' (fun v _ => (le_max_right _ _).trans (high v))
  rw [div_mul_cancel₀ _ pos.ne'] at bound
  exact (μ.mono (fun v _ => (le_max_left _ _).trans (high v))).trans bound

lemma Saving.add (d : Saving μ hB P u a) (e : Saving μ hB P w b) :
    Saving μ hB P (u+w) (2*(a+b)) := by
  intro t
  let t' (v : A n) (R : Tuples n p) (y : Tuples n q) := t v R y / 2
  let f (z : Tuples n q → ℝ) (v x : A n) :=
    gain (shifted z v x) (t' v (observing P v x))
  have eq (v x) : gain (shifted (u+w) v x) (t v (observing P v x)) =
      2 * (f u v x + f w v x) := by
    simp only [f,t',gain,energy,pairing,shifted,Pi.add_apply,mul_sum,←sum_add_distrib,
      ←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [eq,Babai.Law.scale,Babai.Law.mean_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (d t') (e t')) (by norm_num)

lemma Saving.scale (d : Saving μ hB P u a) (c : ℝ) :
    Saving μ hB P (fun y => c*u y) (c^2*a) := by
  intro t
  by_cases h : c = 0
  · refine μ.cap _ _ fun v _ => (Babai.Law.uniform hB).cap _ _ fun x _ => (gain_le _ _).trans ?_
    simp [h,shifted,energy]
  let t' (v : A n) (R : Tuples n p) (y : Tuples n q) := t v R y / c
  have eq (v x : A n) : gain (shifted (fun y => c*u y) v x) (t v (observing P v x)) =
      c^2 * gain (shifted u v x) (t' v (observing P v x)) := by
    simp only [t',gain,energy,pairing,shifted,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    field_simp
  simp_rw [eq,Babai.Law.scale]
  exact mul_le_mul_of_nonneg_left (d t') (sq_nonneg _)

end Diameter250.Split
end
end

section
/- Improved/Sparse.lean -/
/-!
# The sparse test

The controlling quantity is the sum norm. The auxiliary experiment can
therefore expose the prefix exactly. It pays for at most n^p reports.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

variable {B C : Finset (A n)} {μ : Babai.Law B} {hB : B.Nonempty}
  {a b c H l s prob : ℝ} {event : A n → A n → Prop}

variable {M τ β ε : ℝ} {d : ℕ} {ν : Babai.Law C}

lemma abs_quadratic {v : A n}
    (a : QuadraticBound ν (shifted (fun y => |u y|) v) b) :
    QuadraticBound ν (shifted u v) b := by
  intro t
  have h := a (fun y => |t y|)
  have e : energy (fun y => |t y|) = energy t := by simp [energy]
  rw [e] at h
  refine le_trans ?_ h
  apply ν.mono
  intro x _
  rw [←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [pairing,shifted,abs_mul] using
    (abs_sum_le_sum_abs (fun y => shifted u v x y * t y) univ)

theorem sparse_bound (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p)
    (cap : d+q ≤ k) (pk : p ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) (off : Avoids P u) (norm : energy u ≤ 1)
    (mass : ∑ y, |u y| ≤ M) (tail : ν.Tail (Tuples n q) τ β) (hb : 0 ≤ β) (ht : 0 ≤ τ) (hM : 0 < M) :
    ∃ r : A n → ℝ, (∀ v, 0 ≤ r v ∧ QuadraticBound ν (shifted u v) (r v)) ∧
      μ.mean (fun v => bit (pin P F v) * r v) ≤ spikeLoss n F.card p d M τ β := by
  let w := fun y => |u y|
  let e (v : A n) := ∑ z, ν.heavyRow τ (v⁻¹ • z)*w z^2
  refine ⟨fun v => 2*(M*(τ*M) + e v),fun v => ⟨?_,abs_quadratic (ν.retain_bound w ht hM.le
    (fun _ => abs_nonneg _) mass v)⟩,?_⟩
  · have r : 0 ≤ e v := sum_nonneg fun _ _ => mul_nonneg
      (sum_nonneg fun _ _ => ν.heavy_nn _ _ _) (sq_nonneg _)
    positivity
  have dis : Avoids P w := fun y hy => off y (fun h => hy (by simp [w,h]))
  have nw : energy w ≤ 1 := by simpa only [w,energy,sq_abs] using norm
  have cost := lost_average hk large le cap hm he he' F dis nw tail hb
  have prob := pin_upper (by omega) (by omega) P F (marginal hm hk pk) he'
  have alg (v : A n) :
      bit (pin P F v) * (2*(M*(τ*M)+e v)) =
        2*(bit (pin P F v)*(M*(τ*M)) + bit (pin P F v)*e v) := by ring
  rw [μ.congr (fun v _ => alg v),μ.scale,μ.mean_add,μ.times]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right prob (by positivity)) cost) (by norm_num)

def ticket (P : Tuples n p) (V : A n) : Finset (Fin n) := univ.image (V • P)

lemma ticket_size (P : Tuples n p) (V : A n) : (ticket P V).card = p := by
  rw [ticket,card_image_of_injective _ (V • P).injective,card_univ,Fintype.card_fin]

def singleProb (n p : ℕ) := (1/2:ℝ) * ((n:ℝ)^p)⁻¹

lemma exact_record (P : Tuples n p) (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2)
    (large : 2*p ≤ n) (hn : 1 ≤ n) (hh : 0 ≤ H)
    (bill : (n:ℝ)^p * H ≤ B.card * s) :
    Predicts μ P (fun V => pin P (ticket P V)) (singleProb n p) (2*chargePins n p p) s 1 H := by
  let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  let D : Finset Unit := {()}
  let ok (V v : A n) (_ : Unit) := V • P = v⁻¹ • P
  let rep (V : A n) (t : A n × Unit) := t.1⁻¹ • (V • P)
  refine ⟨Unit,Tuples n p,D,singleton_nonempty _,ok,rep,?_,?_,?_,?_⟩
  · intro v _
    have low := (abs_le.mp (mix_point hm P (v⁻¹ • P))).1
    rw [slots_card] at low
    have pos := slots_pos (show p ≤ n by omega)
    have m := inv_anti₀ pos (slots_le n p)
    have g : singleProb n p ≤ μ.prob (fun V => V • P = v⁻¹ • P) := by
      unfold singleProb
      linarith! only [low,m,mul_le_mul_of_nonneg_right he (inv_nonneg.mpr pos.le)]
    refine g.trans_eq (μ.congr ?_)
    intro V _
    symm
    exact (Babai.Law.uniform (singleton_nonempty ())).const _
  · intro V _
    have z := pin_upper hn large P (ticket P V) hm (by linarith)
    rw [ticket_size] at z;exact z
  · intro V _ v _ t _ ht
    unfold pin inside
    rw [←show V • P = v⁻¹ • P from ht]
    exact fun i => mem_image_of_mem _ (mem_univ _)
  intro V _
  refine ⟨fun z _ z' _ _ h => Prod.ext h (Subsingleton.elim _ _),?_,?_⟩
  · have sz : (((B ×ˢ D).image (rep V)).card:ℝ) ≤ (n:ℝ)^p := by
      have g := card_le_univ ((B ×ˢ D).image (rep V))
      exact ((Nat.cast_le.mpr g).trans_eq (slots_card _ _)).trans (slots_le _ _)
    rw [card_product,show D.card = 1 from card_singleton _,mul_one]
    exact (mul_le_mul_of_nonneg_right sz hh).trans bill
  intro y _ v
  have sub : (Report.keep (B ×ˢ D) (rep V) y (ok V v)).image (observing P v) ⊆ {y} := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x,t⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨d,e⟩ := mem_filter.mp h
    have z := (mem_filter.mp d).2
    rw [mem_singleton,Babai.observing,mul_inv_rev,mul_smul]
    exact (congrArg (fun u : Tuples n p => x⁻¹ • u) (show V • P = v⁻¹ • P from e).symm).trans z
  exact_mod_cast (card_le_card sub).trans_eq (card_singleton _)

end Diameter250.Split
end
end

section
/- Improved/OneFace.lean -/
/-!
# Average one of the two faces on the exceptional transitions

Even after charging for the prefix there are enough queries to evaluate
the square of u on the first face of a shape. The pointwise bound on u
is required only for the other face.
-/
noncomputable section
open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d f : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L τ M : ℝ} {P : Tuples n p} {s : Shape q h}

theorem face_mean (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+q ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) (off : Avoids P u) (norm : energy u ≤ 1)
    (y : Tuples n q) :
    μ.mean (fun v => bit (pin P F v) * u (v • y)^2) ≤
      chargePins n F.card d * 2 * (slots n q)⁻¹ := by
  let a := chargePins n F.card d * 2 * (slots n q)⁻¹
  have ha : 0 ≤ a := by
    have := chargePins_nn n F.card d
    have := slots_pos (show q ≤ n by omega)
    unfold a
    positivity
  let i := Fin.castLEEmb le
  have e (v : A n) : bit (pin P F v) * u (v • y)^2 =
      ∑ z, u z^2 * bit (pin P F v ∧ v⁻¹ • z = y) := by
    rw [sum_eq_single_of_mem (v • y) (mem_univ _) (fun z _ ne => by
      rw [bit_no (fun h => ne (inv_smul_eq_iff.mp h.2)),mul_zero]),
      bit_and,bit_yes (show v⁻¹ • v • y = y from inv_smul_smul v y),mul_one,mul_comm]
  have each (z : Tuples n q) : u z^2 * μ.prob (fun v => pin P F v ∧ v⁻¹ • z = y) ≤ u z^2*a := by
    by_cases hz : u z = 0
    · simp [hz]
    have dis : Apart (face i P) z := fun j z' => off z hz (i j) z'
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_trans (μ.prob_mono (fun _ _ h => ⟨pin_fewer i h.1,h.2⟩))
      (inverse_pinned hk large cap hm he he' F dis y)
  rw [μ.congr (fun v _ => e v),μ.linear_sum univ
    (fun z v => u z^2 * bit (pin P F v ∧ v⁻¹ • z = y))]
  simp_rw [μ.scale]
  refine (sum_le_sum (s:=univ) (fun z _ => each z)).trans ?_
  rw [←sum_mul]
  exact mul_le_of_le_one_left ha norm

def truncated (ν : Law C) (τ : ℝ) (s : Shape q h) (u : Tuples n q → ℝ)
    (v : A n) (y : Tuples n h) :=
  pairing (fun z => ν.heavy τ z y) (fun z => tensor s u (v • z))

lemma stop_squared (ν : Law C) (τ : ℝ) (s : Shape q h)
    (bound : ∀ z, |u z| ≤ M⁻¹) (v : A n) (y : Tuples n h) :
    truncated ν τ s u v y ^ 2 ≤
      (∑ z, ν.heavy τ z y * u (v • face s.1 z)^2) * (M⁻¹)^2 := by
  apply (schur_point (fun z => ν.heavy_nn τ z y) (fun z => tensor s u (v • z))).trans
  apply le_trans (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    mul_nonneg (ν.heavy_nn _ _ _) (sq_nonneg _)) (ν.heavy_sum τ y))
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  rw [mul_assoc,tensor,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (ν.heavy_nn _ _ _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (bound _) _)


def heavyFee (n f d q h : ℕ) (β M : ℝ) :=
  chargePins n f d * 2 * (slots n q)⁻¹ * (slots n h * β) * (M⁻¹)^2

theorem stop_mean (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+q ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) (off : Avoids P u) (norm : energy u ≤ 1)
    (bound : ∀ z, |u z| ≤ M⁻¹) (s : Shape q h) (tail : ν.Tail (Tuples n h) τ β) :
    μ.mean (fun v => bit (pin P F v) * energy (truncated ν τ s u v)) ≤
      heavyFee n F.card d q h β M := by
  let a := chargePins n F.card d * 2 * (slots n q)⁻¹
  have ha : 0 ≤ a := by
    have h0 := chargePins_nn n F.card d
    have h1 := slots_pos (show q ≤ n by omega)
    unfold a
    positivity
  have row (y : Tuples n h) :
      μ.mean (fun v => bit (pin P F v) * truncated ν τ s u v y ^ 2) ≤
        a * (∑ z, ν.heavy τ z y) * (M⁻¹)^2 := by
    refine (μ.mono fun v _ => mul_le_mul_of_nonneg_left
      (stop_squared ν τ s bound v y) (bit_pos (pin P F v))).trans ?_
    simp_rw [←mul_assoc, mul_sum]
    rw [μ.times]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [μ.linear_sum univ (fun z v =>
      bit (pin P F v)*(ν.heavy τ z y * u (v • face s.1 z)^2))]
    apply sum_le_sum
    intro z _
    simp_rw [mul_left_comm (bit _) (ν.heavy _ _ _)]
    rw [μ.scale,mul_comm a]
    exact mul_le_mul_of_nonneg_left (face_mean hk large le cap hm he he' F off norm _)
      (ν.heavy_nn _ _ _)
  simp_rw [energy,mul_sum]
  rw [μ.linear_sum univ (fun y v => bit (pin P F v)*truncated ν τ s u v y ^ 2)]
  apply (sum_le_sum (fun y _ => row y)).trans
  rw [←sum_mul,←mul_sum]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ ha
  rwa [←slots_card]

end Babai.Alt
end
end

section
/- Improved/Bounded.lean -/
/-!
# Average the two parts of a bounded harmonic slice

The only fourth moment used here is the one for the signed light
entries. On the other entries a second moment on one face suffices.
-/
noncomputable section
open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d f : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L τ M : ℝ} {P : Tuples n p} {s : Shape q h}

lemma two_blocks (ν : Law C) (τ : ℝ) (s : Shape q h)
    (u : Tuples n q → ℝ) (v : A n) (y : Tuples n h) :
    gram ν (shifted u v) (pairAt s y) = signedTerm ν τ s u v y + truncated ν τ s u v y := by
  change ν.mean (fun x => tensor s u (v • x • y)) = _
  refine Eq.trans (ν.kernel_apply (fun z => tensor s u (v • z)) y).symm ?_
  rw [signedTerm,truncated,pairing,pairing,←sum_add_distrib]
  exact sum_congr rfl fun z _ => by rw [←ν.split_kernel τ z y];ring

def bothFee (n f d e q h : ℕ) (τ β M : ℝ) :=
  2 * (patternLoss h * chargePins n f d * τ + heavyFee n f e q h β M)

lemma bounded_average {e : ℕ} (hk : k+2 ≤ n) (large : 2*k ≤ n)
    (le : d ≤ p) (cap : d+2*h ≤ k) (le' : e ≤ p) (cap' : e+q ≤ k)
    (pos : 1 ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (bound : ∀ z, |u z| ≤ M⁻¹) (ht : 0 ≤ τ)
    (tail : ν.Tail (Tuples n h) τ β) :
    μ.mean (fun v => bit (pin P F v) *
      energy (fun y => gram ν (shifted u v) (pairAt s y))) ≤
        bothFee n F.card d e q h τ β M := by
  have light := signed_energy hk large le cap hm hu norm off F hs ν ht
  have heavy := stop_mean hk large le' cap' hm (by unfold precision;positivity)
    (precision_lt pos (by omega)).le F off norm bound s tail
  have est (v : A n) :
      energy (fun y => gram ν (shifted u v) (pairAt s y)) ≤
        2 * (energy (signedTerm ν τ s u v) + energy (truncated ν τ s u v)) := by
    rw [energy,energy,energy,←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro y _
    rw [two_blocks ν τ]
    linarith only [sq_nonneg (signedTerm ν τ s u v y - truncated ν τ s u v y)]
  have step (v : A n) : bit (pin P F v)*energy (fun y => gram ν (shifted u v) (pairAt s y)) ≤
      2 * (bit (pin P F v)*energy (signedTerm ν τ s u v) +
          bit (pin P F v)*energy (truncated ν τ s u v)) :=
    (mul_le_mul_of_nonneg_left (est v) (bit_pos _)).trans_eq (by ring)
  apply (μ.mono (fun v _ => step v)).trans
  rw [μ.scale,μ.mean_add]
  exact mul_le_mul_of_nonneg_left (add_le_add light heavy) (by norm_num)

def LightTests (ν : Law C) (k p q f : ℕ) (M c : ℝ) : Prop :=
  ∀ h, q ≤ h → h ≤ 2*q → ∃ (d e : ℕ) (τ β : ℝ), d ≤ p ∧ d+2*h ≤ k ∧
    e ≤ p ∧ e+q ≤ k ∧ 0 ≤ τ ∧ ν.Tail (Tuples n h) τ β ∧
      bothFee n f d e q h τ β M ≤ c

theorem light_average (hk : k+2 ≤ n) (large : 2*k ≤ n)
    (pos : 1 ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (bound : ∀ z, |u z| ≤ M⁻¹) (hc : 0 ≤ c)
    (tests : LightTests ν k p q F.card M c) :
    μ.mean (fun v => bit (pin P F v)*energy (gram ν (shifted u v))) ≤ countShapes q * c := by
  let g (z : Tuples n q × Tuples n q) (v : A n) :=
    bit (pin P F v)*gram ν (shifted u v) z ^ 2
  simp_rw [energy,mul_sum]
  rw [μ.linear_sum univ g]
  refine shape_sum _ (fun z => μ.lower _ _
    (fun _ _ => mul_nonneg (bit_pos _) (sq_nonneg _))) hc ?_
  intro h lo hi s hs
  obtain ⟨d,e,τ,β,le,cap,le',cap',ht,tail,cost⟩ := tests h lo hi
  have w := (bounded_average hk large le cap le' cap' pos hm hu norm off F hs bound ht tail).trans cost
  simp_rw [energy,mul_sum] at w
  rw [← μ.linear_sum univ (fun z => g (pairAt s z))]
  exact w

end Babai.Alt
end
end

section
/- Quantitative/Wide.lean -/
/-!
# Parameters for the prefix lists

The gain needed from the suffix and the width of the prefix list
are accounted for separately.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Rates
variable {f : ℕ} {x y z w τ γ η σ δ : ℝ}

lemma sharp_ratio (hn : 1 ≤ n) (hd : d ≤ p) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f) :
    chargePins n f d ≤ cost n (chargePins n f p) ((501/1000:ℝ)*((p:ℝ)-d)) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have base : 1 ≤ (2*(f:ℝ)/n) * (n:ℝ)^(501/1000:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    calc
      (n:ℝ) = (n:ℝ)^(499/1000:ℝ)*(n:ℝ)^(501/1000:ℝ) := by
        rw [← rpow_add hp];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) f]) (by positivity)
  have e := one_le_pow₀ (n:=p-d) base
  rw [mul_pow,← rpow_mul_natCast hp.le,Nat.cast_sub hd] at e
  have b := le_mul_of_one_le_right (chargePins_nn n f d) e
  unfold cost chargePins at *
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le hd] at b

lemma sharp_drop (hn : 1 ≤ n) (hd : d ≤ p) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (h : (501/1000:ℝ)*((p:ℝ)-d) + z ≤ x) :
    chargePins n f d * (n:ℝ)^z ≤ cost n (chargePins n f p) x := by
  rw [mul_comm]
  exact pay hn (chargePins_nn _ _ _) (le_refl _) (by linarith only [h])
    (by positivity) (sharp_ratio hn hd hf)


/-- With a wide level range the pattern count and the prediction list
must be charged separately. Each still fits within the covariance saving. -/
def widthRate (η : ℝ) := 29*η

def listRate (η : ℝ) := 59*η

structure WideSetup (n k q : ℕ) (η : ℝ) : Prop where
  hk : k+2 ≤ n
  large : 2*k ≤ n
  pos : 1 ≤ k
  bottom : 32768 ≤ k
  lo : 4*q ≤ k
  hi : k ≤ 4*q+3
  ep : 0 < η
  room : 8*(k:ℝ) ≤ (n:ℝ)^(180*η)
  high : (1024:ℝ)^6 ≤ (n:ℝ)^η
  enough : 300 + log (n:ℝ) ≤ (n:ℝ)^(η/10)
  divisors : ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ η/10*(j:ℝ)
  base : 100*η ≤ 1/10

variable (cfg : WideSetup n k q η) {P : Tuples n p}

include cfg

lemma WideSetup.one : 1 ≤ n := by linarith [cfg.hk]

lemma WideSetup.base_size : 8 ≤ 8*(k:ℝ) := by
  linarith only [show (1:ℝ) ≤ k from Nat.one_le_cast.mpr cfg.pos]

lemma WideSetup.excess (pk : p ≤ k) : 512*1024^p ≤ (n:ℝ)^(η*q) := by
  have b := cfg.high
  have pq : p+1 ≤ 6*q := by have := cfg.hi; have := cfg.bottom; omega
  have y : ((n:ℝ)^η)^q ≤ (n:ℝ)^(η*q) := (rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm.le
  apply le_trans _ ((pow_le_pow_left₀ (by norm_num) b _).trans y)
  rw [← pow_mul]
  exact le_trans (by rw [pow_succ']; gcongr; norm_num : 512*(1024:ℝ)^p ≤ 1024^(p+1))
    (pow_le_pow_right₀ (by norm_num) pq)

lemma wide_layer_price (pk : p ≤ k) (f : ℕ) {s l : ℝ}
    (hs : s ≤ (n:ℝ)^(-40*(η*q))) (hl : l ≤ (n:ℝ)^(178*(η*q))) :
    s * (2*chargePins n f p) + l*cost n (chargePins n f p) (-186*(η*q)) ≤
      cost n (chargePins n f p) (-(η*q)) * rate n k η := by
  have hn : 1 ≤ n := cfg.one
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have high : 2 ≤ (n:ℝ)^(η*q) := by
    have b := cfg.excess pk
    linarith only [b,one_le_pow₀ (show (1:ℝ) ≤ 1024 by norm_num) (n:=p)]
  have w := chargePins_nn n f p
  have e := shift hn w high (show η*q+-40*(η*q) ≤ -8*(η*q) by linarith only [mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have y := shift hn w hl (show 178*(η*q)+-186*(η*q) ≤ -8*(η*q) by linarith only [mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have z := shift hn w high (show η*q+-8*(η*q) ≤ -(η*q) + -(η*k) by
    have t : (k:ℝ) ≤ 5*q := by exact_mod_cast (show k ≤ 5*q by have := cfg.hi; have := cfg.bottom; omega)
    linarith only [mul_le_mul_of_nonneg_left t cfg.ep.le,
      mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have first : s * (2*chargePins n f p) ≤ cost n (chargePins n f p) (-8*(η*q)) := by
    refine le_trans ?_ e
    rw [mul_comm s,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs w) (by norm_num)
  have b := (add_le_add first y).trans (show _ ≤ cost n _ _ by
    rw [← two_mul];exact z)
  refine b.trans_eq ?_
  rw [cost,cost,rate,Real.rpow_add hp,← mul_assoc,Real.rpow_neg hp.le (η*k)]

end Rates

end Babai.Alt
end
end

section
/- Improved/Partial.lean -/
/-!
# A prediction certificate with constant success probability

Only a constant fraction of correct labels is needed. The loss for
sampling them is exponential in the prefix length with a fixed base,
so it costs arbitrarily little in powers of n.
-/
noncomputable section
open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {s w H : ℝ} {T R : Type} {D : Finset T} {P : Tuples n p}

/-- The auxiliary array and output symbols may depend on B and F. -/
structure PartialForecast (B : Finset (A n)) (F : Finset (Fin n)) (s H w : ℝ) where
  Aux : Type
  Symbol : Type
  pool : Finset Aux
  ready : pool.Nonempty
  good : Aux → Finset (Fin n)
  code : A n → A n × Aux → Symbol
  choices : A n → Symbol → Fin n → Finset (Fin n)
  sub : ∀ d ∈ pool, good d ⊆ F
  often : 1/256 ≤ (Law.uniform ready).prob (fun d => F.card ≤ 256*(good d).card)
  recover : ∀ V ∈ B, Report.Recovers (B ×ˢ pool) (code V)
  price : ∀ V ∈ B, ((B ×ˢ pool).image (code V)).card * H ≤ (B ×ˢ pool).card * s
  width : ∀ V ∈ B, ∀ r ∈ (B ×ˢ pool).image (code V), ∀ i, ((choices V r i).card:ℝ) ≤ w
  correct : ∀ V ∈ B, ∀ x ∈ B, ∀ d ∈ pool, ∀ i ∈ good d,
    (x⁻¹).val (V.val i) ∈ choices V (code V (x,d)) i


namespace PartialForecast
variable (r : PartialForecast B F s H w)

def ok (V : A n) (P : Tuples n p) (v : A n) (d : r.Aux) := pin (v⁻¹ • P) (r.good d) V

lemma reports (P : Tuples n p) {V : A n} (hv : V ∈ B) :
    Report.Lists (B ×ˢ r.pool) (r.code V) s H (r.ok V P) (observing P) (w^p) := by
  refine ⟨r.recover _ hv,r.price _ hv,?_⟩
  intro a ha v
  let z := V⁻¹ • (v⁻¹ • P)
  refine tuple_choices _ (fun j => r.choices V a (z j)) ?_ (fun _ => r.width V hv a ha _)
  intro y hy j
  let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨hc,hg⟩ := mem_filter.mp h
  obtain ⟨mem,e⟩ := mem_filter.mp hc
  obtain ⟨hw,hd⟩ := mem_product.mp mem
  rw [observed P V,← e]
  exact r.correct V hv x hw d hd (z j) (hg j)

end PartialForecast
end Babai.Alt
end

noncomputable section -- Babai.PrefixPrice
/-! Lower success and upper membership estimates for a whole tuple.
The two estimates use the same power of the density of F. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {s w H : ℝ} {T R : Type} {D : Finset T} {P : Tuples n p}

namespace PartialForecast
open Rates
variable {x : ℝ} (r : PartialForecast B F s H w)

private lemma compare_price (hn : 1 ≤ n) (hp : 512*1024^p ≤ (n:ℝ)^x) :
    cost n (chargePins n F.card p) (-x) ≤
      (1/2:ℝ)*((F.card:ℝ)/(512*n))^p * (1/256) := by
  have gt : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [cost,rpow_neg gt.le]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hp)
    (chargePins_nn _ _ _)).trans_eq ?_
  have e : (2*(F.card:ℝ)/n) = (F.card/(512*(n:ℝ))) * 1024 := by ring
  rw [chargePins,e,mul_pow]
  field_simp
  ring

lemma lower (P : Tuples n p) (hn : 1 ≤ n) (hp : 512*1024^p ≤ (n:ℝ)^x) (lf : 512*p ≤ F.card)
    (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2) (v : A n) :
    cost n (chargePins n F.card p) (-x) ≤
      μ.mean (fun V => (Law.uniform r.ready).prob (r.ok V P v)) := by
  let law := Law.uniform r.ready
  let t (d : r.Aux) := μ.prob (pin (v⁻¹ • P) (r.good d))
  let a := (1/2:ℝ)*((F.card:ℝ)/(512*n))^p
  have lower (d : r.Aux) (_ : d ∈ r.pool) (hd : F.card ≤ 256*(r.good d).card) : a ≤ t d := by
    have g := pin_lower hn (v⁻¹ • P) (r.good d) (by omega) hm he
    refine le_trans ?_ g
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    have eq : (F.card:ℝ) ≤ 256*(r.good d).card := by exact_mod_cast hd
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right eq (Nat.cast_nonneg (α:=ℝ) n)])
  have avg := law.markov (f:=t) (fun _ _ => μ.prob_nonneg _) lower
  refine (compare_price hn hp).trans
    ((mul_le_mul_of_nonneg_left r.often (by positivity)).trans (avg.trans_eq ?_))
  exact law.swap μ (fun d V => bit (pin (v⁻¹ • P) (r.good d) V))

include r in
theorem predicts (P : Tuples n p) (hn : 1 ≤ n) (hp : 512*1024^p ≤ (n:ℝ)^x)
    (lf : 512*p ≤ F.card) (lp : 2*p ≤ n)
    (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2) :
    Predicts μ P (fun V => pin P (movedSet V F))
      (cost n (chargePins n F.card p) (-x)) (2*chargePins n F.card p) s (w^p) H := by
  refine ⟨r.Aux,r.Symbol,r.pool,r.ready,(fun V => r.ok V P),r.code,
    fun v _ => r.lower P hn hp lf hm he v,?_,?_,fun _ hv => r.reports P hv⟩
  · intro V _
    have e := pin_upper hn lp P (movedSet V F) hm (by linarith)
    rwa [moved_card] at e
  intro V _ v _ d hd ok
  exact (moved_pin V v F P).mpr fun j => r.sub d hd (ok j)


end PartialForecast
end Babai.Alt
end
end

section
/- Improved/TwoTests.lean -/
/-!
# Two separate records

In the first test the prefix is recorded exactly. In the second it
only has to lie on a list. Both estimates apply on the unit ball.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

variable {B C : Finset (A n)} {μ : Babai.Law B} {hB : B.Nonempty}
  {a b c H l s prob : ℝ} {event : A n → A n → Prop}

open Rates
variable {d : ℕ} {M τ β z x : ℝ} {F : Finset (Fin n)}

structure Scope (μ : Babai.Law B) (p k : ℕ) : Prop where
  plus : k+2 ≤ n
  large : 2*k ≤ n
  pk : p ≤ k
  pos : 1 ≤ k
  mix : μ.Mixes (Tuples n k) (precision n k)

lemma exact_saving (r : Scope μ p k) (hu : Valid P u) (norm : energy u ≤ 1)
    (le : d ≤ p) (cap : d+q ≤ k) (hM : 0 < M)
    (sum : ∑ y, |u y| ≤ M) (ht : 0 ≤ τ) (hb : 0 ≤ β)
    (hh : 0 < H) (hs : 0 ≤ s) (hc : 0 ≤ c) (bill : (n:ℝ)^p * H ≤ B.card*s)
    (price : s*(2*chargePins n p p) + spikeLoss n p p d M τ β ≤ singleProb n p*c)
    (tail : ∀ T ⊆ B, H ≤ (T.card:ℝ) → ∀ h : T.Nonempty,
      (Babai.Law.uniform h).Tail (Tuples n q) τ β) :
    Saving μ hB P u c := by
  have hk := r.plus
  have hp := r.pk
  have large := r.large
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have low := exact_record P (Babai.Alt.marginal r.mix hk hp) (half_precision hk r.pos)
    (by omega) (by omega) hh.le bill
  have nz := chargePins_nn n p p
  have nz' := chargePins_nn n p d
  have nn : 0 ≤ spikeLoss n p p d M τ β := by unfold spikeLoss;positivity
  refine from_record low (by unfold singleProb;positivity) nn zero_le_one hh.le
    (by rw [one_mul];exact price) (by positivity) hc norm ?_
  intro V _ T sub big
  have h : T.Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le big))
  obtain ⟨w,ok,avg⟩ := sparse_bound hk large le cap hp r.mix
    (by unfold precision;positivity) (precision_lt r.pos (by omega)).le (ticket P V)
    hu.2 norm sum (tail T sub big h) hb ht hM
  rw [ticket_size] at avg
  exact ⟨w,fun v _ _ => ⟨(ok v).1,(uniform_second _ _).mp (ok v).2⟩,avg⟩

lemma dense_cost (r : Scope μ p k) (hu : Valid P u) (norm : energy u ≤ 1)
    (bound : ∀ y, |u y| ≤ M⁻¹) (F : Finset (Fin n)) (hh : C.Nonempty)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (tests : LightTests (Babai.Law.uniform hh) k p q F.card M z)
    (price : 2*chargePins n F.card p*(countShapes q*z) ≤ a^2) :
    Cost μ (pin P F) C (shifted u) a := by
  have avg := light_average r.plus r.large r.pos r.mix hu.1 norm hu.2 F bound hz tests
  have hk := r.plus
  have hp := r.pk
  have large := r.large
  have mass := pin_upper (by omega) (by omega) P F (Babai.Alt.marginal r.mix hk hp)
    (precision_lt r.pos (by omega)).le
  exact Cost.of_gram hh mass ha price avg

lemma list_saving (r : Scope μ p k) (hu : Valid P u) (norm : energy u ≤ 1)
    (bound : ∀ y, |u y| ≤ M⁻¹)
    (hh : 0 < H) (hs : 0 ≤ s) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (many : 0 < F.card) (wide : 512*p ≤ F.card) (high : 512*1024^p ≤ (n:ℝ)^x)
    (report : PartialForecast B F s H l)
    (ha : 0 ≤ a) (hz : 0 ≤ z)
    (square : 2*chargePins n F.card p*(countShapes q*z) ≤ a^2)
    (price : s*(2*chargePins n F.card p) + l^p*a ≤ cost n (chargePins n F.card p) (-x)*c)
    (tests : ∀ T ⊆ B, H ≤ (T.card:ℝ) → ∀ h : T.Nonempty,
      LightTests (Babai.Law.uniform h) k p q F.card M z) :
    Saving μ hB P u c := by
  have hk := r.plus
  have hp := r.pk
  have large := r.large
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have low := report.predicts P (by omega) high wide (by omega)
    (Babai.Alt.marginal r.mix hk hp) (half_precision hk r.pos)
  have nz := chargePins_nn n F.card p
  refine from_record low (by unfold cost chargePins;positivity) ha (pow_nonneg hl _)
    hh.le price (by positivity) hc norm ?_
  intro V _ T sub big
  have h : T.Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le big))
  exact dense_cost r hu norm bound _ h ha hz (by rw [moved_card]; exact tests T sub big h)
    (by rw [moved_card];exact square)

end Diameter250.Split
end
end

section
/- Improved/Reassemble.lean -/
/-!
# Reassemble the split suffix

Splitting costs a factor of four in the final gain estimate. We split
only after taking a row, so no projection in the prefix is needed.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

variable {B C : Finset (A n)} {μ : Babai.Law B} {hB : B.Nonempty}
  {a b c H l s prob : ℝ} {event : A n → A n → Prop}


structure TwoPieces (μ : Babai.Law B) (hB : B.Nonempty) (p q : ℕ) (a : ℝ) : Prop where
  split : ∃ M : ℝ, 0 < M ∧ ∀ (P : Tuples n p) (u : Tuples n q → ℝ), Valid P u →
    energy u ≤ 1 →
    ((∑ y, |u y|) ≤ rowCost q * M → Saving μ hB P u a) ∧
    ((∀ y, |u y| ≤ rowCost q * M⁻¹) → Saving μ hB P u a)

lemma TwoPieces.join (r : TwoPieces μ hB p q a) (hu : Valid P u) :
    Saving μ hB P u (4*a*energy u) := by
  obtain ⟨M,hM,tests⟩ := r.split
  obtain ⟨w,hw,off,nw,eq⟩ := normalize hu.1 hu.2
  obtain ⟨v,z,e,hv,hz,nv,nz,mass,sup⟩ := decompose ⟨hw,off⟩ hM nw
  have left := (tests P v hv nv).1 mass
  have right := (tests P z hz nz).2 sup
  have both := (left.add right).scale (√(energy u))
  rw [←e,←eq,Real.sq_sqrt (energy_nonneg _),show energy u * (2*(a+a)) = 4*a*energy u by ring] at both
  exact both

theorem TwoPieces.damps (r : TwoPieces μ hB p q a)
    (len : ∀ v ∈ B, ∀ x ∈ B, v*x ∈ C) :
    OnLayer (μ.product (Babai.Law.uniform hB) len) (p+q) (4*a) := by
  intro f hf
  let η := μ.product (Babai.Law.uniform hB) len
  rw [← energy_marginal (cut_inj p q) (η.act f),← η.act_marginal (cut_action p q),
    ← energy_marginal (cut_inj p q) f]
  apply product_rows
  intro P t _ _
  exact r.join ⟨hf.rows P,disjoint_cut f P⟩ t

theorem level {S : Finset (A n)} {r : ℝ} {t : ℕ}
    (hr : 0 ≤ r) (hk : k ≤ t) (ht : t+2 ≤ n) (hs : t ≤ 2*k)
    (ha : 0 < a) (ha' : a ≤ 20)
    (μ : Babai.Law (ball S r)) (hm : μ.Mixes (Tuples n k) (precision n k))
    (data : ∀ j, k < j → j ≤ t → ∃ p q, j = p+q ∧
      TwoPieces μ ⟨1,one_ball _ _⟩ p q (rate n k a / 4)) :
    Level S (2*(⌈44/a⌉₊:ℝ)*r) t := by
  apply level_of_layers hr hk ht hs ha ha' μ (Babai.Law.uniform ⟨1,one_ball _ _⟩) hm
  intro j lo hi
  obtain ⟨p,q,rfl,d⟩ := data j lo hi
  convert d.damps (C:=ball S (2*r)) (fun _ hx _ hy =>
    ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr hx hy)) using 1
  ring

end Diameter250.Split
end
end

section
/- Improved/Packets.lean -/
/-!
# Reuse the list estimate when counting the record

For a fixed power and two displayed outputs b,Q,T, one can read YD
as Q applied to T. Thus the training list D has at most J possible
values. Retaining D verbatim does not cost |F|^u choices.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Decoder
open Classical
variable {n u m q : ℕ} {F : Finset (Fin n)} {S : Finset (A n)}
  {r J θ η s H : ℝ} {g X V : A n}

abbrev Label (n u : ℕ) := ℕ × A n × Block n u

def labels (S : Finset (A n)) (r : ℝ) (u : ℕ) : Finset (Label n u) :=
  range (n^2) ×ˢ ball S (4*r) ×ˢ pool (univ : Finset (Fin n)) u

def trainingLists (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (j : Label n u) :=
  listImages S r (fun i => j.2.1.val (j.2.2 i)) F

def tickets (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (u : ℕ) :
    Finset (Ticket n u) :=
  (labels S r u).biUnion fun j =>
    (trainingLists S r F j).image fun D => ((D,j.1),j.2)

lemma actual_ticket (hr : 0 ≤ r) (powers : ShortPowers S r g (n^2))
    (hv : V ∈ ball S r) (hx : X ∈ ball S r) {v : Trial n u}
    (h : v ∈ draws (ball S r) F u) :
    make g (X⁻¹*V) v ∈ tickets S r F u := by
  let a := make g (X⁻¹*V) v
  let j : Label n u := (a.1.2,a.2)
  have mem := mem_product.mp (bundled hr powers hv hx h)
  have la : j ∈ labels S r u := mem_product.mpr ⟨(mem_product.mp mem.1).2,mem.2⟩
  refine mem_biUnion.mpr ⟨j,la,mem_image.mpr ⟨v.1.2,?_,rfl⟩⟩
  obtain ⟨hy,hd⟩ := mem_product.mp (mem_product.mp h).1
  refine mem_filter.mpr ⟨mem_reachable.mpr ⟨v.1.1⁻¹,(mem_ball_inv hy),?_⟩,pool_mem.mp hd⟩
  have eq : j.2.1 * ((X⁻¹*V)*(g^v.2)⁻¹) = v.1.1 := by
    change (v.1.1*g^v.2*(X⁻¹*V)⁻¹)*((X⁻¹*V)*(g^v.2)⁻¹) = v.1.1
    group
  funext i
  change v.1.1.val.symm ((j.2.1*((X⁻¹*V)*(g^v.2)⁻¹)).val (v.1.2 i)) = v.1.2 i
  rw [eq]
  exact v.1.1.val.symm_apply_apply _

lemma count_tickets (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J) :
    ((tickets S r F u).card:ℝ) ≤ (n:ℝ)^2 * (((ball S (4*r)).card:ℝ) * n^u) * J := by
  let b (j : Label n u) := (trainingLists S r F j).image fun D => ((D,j.1),j.2)
  have k (j : Label n u) : ((b j).card:ℝ) ≤ J :=
    (Nat.cast_le.mpr card_image_le).trans (hJ _)
  refine (Nat.cast_le.mpr (show (tickets S r F u).card ≤
    ∑ j ∈ labels S r u, (b j).card from card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  apply (sum_le_sum (s:=labels S r u) (fun j _ => k j)).trans
  simp only [labels,sum_const,card_product,card_range,pool_card,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  exact le_rfl

lemma price_tickets (hr : 0 ≤ r) (powers : ShortPowers S r g (n^2))
    (hv : V ∈ ball S r) (hp : 0 ≤ H)
    (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J)
    (h : (((ball S (4*r)).card:ℝ) * (n:ℝ)^u * J)^m * H ≤
        (ball S r).card * (((ball S r).card:ℝ) * (F.card:ℝ)^u)^m * s) :
    ((((ball S r ×ˢ pool (draws (ball S r) F u) m).image (encode g V)).card:ℝ) * H ≤
      (ball S r ×ˢ pool (draws (ball S r) F u) m).card * s) := by
  have sub : (ball S r ×ˢ pool (draws (ball S r) F u) m).image (encode g V) ⊆
      pool (tickets S r F u) m := by
    intro z hz
    obtain ⟨⟨X,v⟩,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hv'⟩ := mem_product.mp ha
    exact pool_mem.mpr fun i => actual_ticket hr powers hv hx (pool_mem.mp hv' i)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hp).trans ?_
  simp only [pool_card,draws,card_product,card_range,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (count_tickets hJ) m) hp).trans ?_
  have a := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n:ℝ)^2)^m)
  simp only [mul_pow] at a ⊢
  linarith only [a]

lemma log_tickets (hn : 1 ≤ n) (hf : 0 < (F.card:ℝ)) (hp : 0 < J)
    (h : (m:ℝ)*(volume S (4*r) - volume S r + log J + u*(log n - log F.card)) +
        40*(η*q)*log n ≤ θ*volume S r) :
    (((ball S (4*r)).card:ℝ) * (n:ℝ)^u * J)^m * exp ((1-θ)*volume S r) ≤
      (ball S r).card * (((ball S r).card:ℝ) * (F.card:ℝ)^u)^m * (n:ℝ)^(-40*(η*q)) := by
  have a : 0 < ((ball S (4*r)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  have b : 0 < ((ball S r).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  rw [← log_le_log_iff (by positivity) (by positivity)]
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) hp.ne',log_mul a.ne' (by positivity),log_pow,log_exp,
    log_mul (by positivity) (by positivity),log_mul b.ne' (by positivity),log_pow,
    log_mul b.ne' (by positivity),log_pow,log_rpow (by positivity)]
  unfold volume at *
  linarith only [h]

end Babai.Alt.Decoder
end
end

section
/- Quantitative/Divisors.lean -/
/-!
# An elementary uniform divisor bound

The k-th moment with weights 1/d² is at most 2^(2^k).
Splitting d = ab absorbs one factor of the divisor count at each step.
-/

noncomputable section
open Real Finset
namespace Babai.Alt.Decoder.Factors
variable {n a b d k : ℕ}

def divisors (d : ℕ) := (Ioc 0 d).filter fun i => i ∣ d

lemma mem (h : 0 < d) : a ∈ divisors d ↔ a ∣ d := by
  refine ⟨fun e => (mem_filter.mp e).2,fun e => ?_⟩
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos e h,Nat.le_of_dvd h e⟩,e⟩

def count (d : ℕ) := ((divisors d).card:ℝ)

lemma positive (hd : 0 < d) : 0 < count d :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨d,(mem hd).mpr dvd_rfl⟩)

lemma submult (ha : 0 < a) (hb : 0 < b) : count (a*b) ≤ count a * count b := by
  let f (p : ℕ × ℕ) := p.1*p.2
  have u : divisors (a*b) ⊆ ((divisors a) ×ˢ (divisors b)).image f := by
    intro j hj
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ((mem (Nat.mul_pos ha hb)).mp hj)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨(mem ha).mpr hx,(mem hb).mpr hy⟩,rfl⟩
  unfold count
  rw [←Nat.cast_mul,←card_product]
  exact Nat.cast_le.mpr ((card_le_card u).trans card_image_le)

def weight (k d : ℕ) := count d ^ k * ((d:ℝ)⁻¹)^2

lemma nonneg (k d : ℕ) : 0 ≤ weight k d := by unfold weight count;positivity

lemma lower (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    weight k (a*b) ≤ weight k a * weight k b := by
  unfold weight
  rw [Nat.cast_mul,mul_inv,mul_pow]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (positive (Nat.mul_pos ha hb)).le (submult ha hb) k) (by positivity :
      0 ≤ ((a:ℝ)⁻¹)^2*((b:ℝ)⁻¹)^2)).trans_eq (by rw [mul_pow];ring)

lemma initial (hn : 1 ≤ n) :
    ∑ i ∈ Ioc 0 n, ((i:ℝ)⁻¹)^2 ≤ 2-(n:ℝ)⁻¹ := by
  induction n, hn using Nat.le_induction with
  | base => simp;norm_num
  | succ n hn ih =>
    rw [sum_Ioc_succ_top (by omega)]
    push_cast
    have np : 0 < (n:ℝ) := by positivity
    have t : (((n:ℝ)+1)⁻¹)^2 ≤ (n:ℝ)⁻¹-((n:ℝ)+1)⁻¹ := by
      field_simp
      linarith only [np]
    linarith only [ih,t]

def pairs (n : ℕ) := (Ioc 0 n).sigma fun d => divisors d
def split (x : Σ _ : ℕ, ℕ) := (x.2, x.1/x.2)

lemma split_info {x : Σ _ : ℕ, ℕ} (hx : x ∈ pairs n) :
    (split x).1 * (split x).2 = x.1 ∧ split x ∈ (Ioc 0 n) ×ˢ (Ioc 0 n) := by
  obtain ⟨p,q⟩ := mem_sigma.mp hx
  obtain ⟨h,l⟩ := mem_Ioc.mp p
  have dvd := (mem h).mp q
  have z := Nat.pos_of_dvd_of_pos dvd h
  have m := Nat.le_of_dvd h dvd
  exact ⟨Nat.mul_div_cancel' dvd,mem_product.mpr ⟨mem_Ioc.mpr ⟨z,m.trans l⟩,
    mem_Ioc.mpr ⟨Nat.div_pos m z,(Nat.div_le_self _ _).trans l⟩⟩⟩

lemma sum_step (n k : ℕ) :
    ∑ d ∈ Ioc 0 n, weight (k+1) d ≤ (∑ d ∈ Ioc 0 n, weight k d)^2 := by
  let F (z : ℕ × ℕ) := weight k z.1 * weight k z.2
  have h (x) (hx : x ∈ pairs n) : weight k x.1 ≤ F (split x) := by
    obtain ⟨e,m⟩ := split_info hx
    obtain ⟨u,v⟩ := mem_product.mp m
    exact e ▸ lower (mem_Ioc.mp u).1 (mem_Ioc.mp v).1 k
  have inj : Set.InjOn split (pairs n : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy eq
    have u := (split_info hx).1
    have v := (split_info hy).1
    rw [eq,v] at u
    have z : x.2 = y.2 := congrArg Prod.fst eq
    obtain ⟨x,s⟩ := x
    obtain ⟨y,t⟩ := y
    change y=x at u
    change s=t at z
    rw [u,z]
  have e : ∑ d ∈ Ioc 0 n, weight (k+1) d = ∑ x ∈ pairs n, weight k x.1 := by
    unfold pairs
    rw [sum_sigma]
    apply sum_congr rfl
    intro d _
    change weight (k+1) d = ∑ _ ∈ divisors d, weight k d
    rw [sum_const,nsmul_eq_mul]
    unfold weight count
    rw [pow_succ]
    ring
  rw [e]
  refine (sum_le_sum h).trans ?_
  rw [←sum_image inj]
  have sub : (pairs n).image split ⊆ (Ioc 0 n) ×ˢ (Ioc 0 n) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (split_info hy).2
  refine (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ =>
    mul_nonneg (nonneg k z.1) (nonneg k z.2))).trans_eq ?_
  rw [sum_product,sq,sum_mul]
  simp only [mul_sum]

lemma moment (hn : 1 ≤ n) (k : ℕ) :
    ∑ d ∈ Ioc 0 n, weight k d ≤ (2:ℝ)^(2^k:ℕ) := by
  induction k with
  | zero =>
    simp only [weight,pow_zero,one_mul,pow_one]
    exact (initial hn).trans (sub_le_self _ (by positivity))
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul]
    exact (sum_step n k).trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => nonneg _ _)) ih 2)

lemma divisor_bound (hd : 0 < d) (top : d ≤ n) (hk : (2:ℝ)^k ≤ log (n:ℝ))
    {r : ℝ} (hr : 3 ≤ r*(k:ℝ)) : count d ≤ (n:ℝ)^r := by
  have dp := Nat.cast_pos (α:=ℝ) |>.mpr hd
  have hn := hd.trans_le top
  have np := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by
    by_contra! bad
    have : k = 0 := by omega
    rw [this,Nat.cast_zero,mul_zero] at hr
    norm_num at hr)
  have x : weight k d ≤ (2:ℝ)^(2^k:ℕ) :=
    (single_le_sum (f:=weight k) (fun _ _ => nonneg _ _) (mem_Ioc.mpr ⟨hd,top⟩)).trans (moment hn k)
  unfold weight at x
  rw [←log_le_log_iff (mul_pos (pow_pos (positive hd) _) (by positivity))
    (by positivity),log_mul (by have := positive hd;positivity) (by positivity),
    log_pow,log_pow,log_inv,log_pow] at x
  push_cast at x
  rw [←log_le_log_iff (positive hd) (by positivity),Real.log_rpow np]
  apply le_of_mul_le_mul_left _ kp
  linarith only [x,log_le_log dp (Nat.cast_le.mpr top),hk,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
      (show 0 ≤ (2:ℝ)^k by positivity),mul_le_mul_of_nonneg_right hr (log_nonneg (Nat.one_le_cast.mpr hn))]

end Babai.Alt.Decoder.Factors
end
end

section
/- Quantitative/Periods.lean -/
/-!
# Two samples suffice for prediction

Let d be the selected period. A label of period a has index i = d/gcd(a,d).
At most i times the class size times the harmonic sum have this index.
The chance per trial is at most 2W/i. For the other trial, sum the
probabilities over the input labels first. The number of possible
indices is bounded by the divisor count of d.
-/

open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Decoder.Two
open Classical
variable {n u m d K k q i : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W U J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

def index (g : A n) (d : ℕ) (z : Fin n) := d / (d.gcd (period g z))

lemma index_info (hd : 0 < d) (g : A n) (z : Fin n) :
    index g d z ∈ Ioc 0 d ∧ index g d z ∣ d ∧ d/index g d z ∣ period g z := by
  have a := Nat.gcd_dvd_left d (period g z)
  have b := Nat.gcd_pos_of_pos_left (period g z) hd
  refine ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd a) b,Nat.div_le_self _ _⟩,
    Nat.div_dvd_of_dvd a,?_⟩
  unfold index
  rw [Nat.div_div_self a hd.ne']
  exact Nat.gcd_dvd_right _ _

lemma index_count (p : Peak g d) (hi : i ∈ Ioc 0 d) :
    ((univ.filter fun z => index g d z = i).card:ℝ) ≤
      (i:ℝ)*((colour g d).card:ℝ)*(1+log n) := by
  have nn := p.pos.trans_le p.top
  have nnL := log_nonneg (Nat.one_le_cast.mpr nn)
  by_cases div : i ∣ d
  · have hp := Nat.div_pos (Nat.le_of_dvd p.pos div) (mem_Ioc.mp hi).1
    have sub : (univ.filter fun z => index g d z = i) ⊆
        (univ.filter fun z => d/i ∣ period g z) := by
      intro z hz
      rw [← (mem_filter.mp hz).2]
      exact mem_filter.mpr ⟨mem_univ _,(index_info p.pos g z).2.2⟩
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp)
    refine (p.multiples hp).trans_eq ?_
    rw [← mul_assoc,← mul_assoc,← Nat.cast_mul (d/i) i,Nat.div_mul_cancel div]
  have eq : (univ.filter fun z => index g d z = i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact div ((mem_filter.mp hz).2 ▸ (index_info p.pos g z).2.1)
  rw [eq,card_empty,Nat.cast_zero]
  positivity

lemma index_sum (p : Peak g d) :
    ∑ z, (index g d z:ℝ)⁻¹ ≤ (colour g d).card * (1+log (n:ℝ)) * Factors.count d := by
  have eq (z : Fin n) : (index g d z:ℝ)⁻¹ =
      ∑ i ∈ Factors.divisors d, bit (index g d z = i)*(i:ℝ)⁻¹ := by
    rw [sum_eq_single_of_mem _ ((Factors.mem p.pos).mpr (index_info p.pos g z).2.1)]
    · rw [bit_yes rfl,one_mul]
    intro i _ hi
    rw [bit_no (Ne.symm hi),zero_mul]
  simp_rw [eq]
  rw [sum_comm]
  refine (sum_le_sum (g:=fun _ : ℕ => ((colour g d).card * (1+log (n:ℝ)))) ?_).trans_eq ?_
  · intro i hi
    have u := (mem_filter.mp hi).1
    have a := Nat.cast_pos (α:=ℝ) |>.mpr (mem_Ioc.mp u).1
    rw [← sum_mul,bit_sum univ (fun z => index g d z = i)]
    refine (mul_le_mul_of_nonneg_right (index_count p u) (by positivity : 0 ≤ (i:ℝ)⁻¹)).trans_eq ?_
    field_simp
  rw [sum_const,nsmul_eq_mul,mul_comm]
  rfl

lemma index_eq (hx : x ∈ colour g d) (z : Fin n) :
    period g z * index g d z = (period g x).lcm (period g z) := by
  have pd : 0 < d := (mem_colour.mp hx) ▸ period_pos g x
  rw [mem_colour.mp hx]
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (period g z) pd)
  rw [Nat.gcd_mul_lcm,index,mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_comm]

lemma orbit_weight (hn : (range (n^2)).Nonempty)
    (hx : x ∈ colour g d) (z : Fin n) (hw : 0 < W)
    (T : Fin n → Finset (Fin n)) (hT : ∀ y, ((T y).card:ℝ) ≤ W) :
    (Law.uniform hn).prob (success g x z T) ≤ 2*W*(index g d z:ℝ)⁻¹ := by
  have pd : 0 < d := (mem_colour.mp hx) ▸ period_pos g x
  have ip : 0 < (index g d z:ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp (index_info pd g z).1).1
  let l := (period g x).lcm (period g z)
  have h : l ≤ n^2 := (Nat.lcm_le_mul (period_pos g x) (period_pos g z)).trans
    (by rw [sq];exact Nat.mul_le_mul (period_le _ _) (period_le _ _))
  have a : ((↑(n^2/l):ℝ)+1)*l ≤ ↑(n^2:ℕ)*2 := by
    rw [add_mul,one_mul,← Nat.cast_mul]
    have t : n^2/l*l ≤ n^2 := Nat.div_mul_le_self _ _
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr t,Nat.cast_le (α:=ℝ) |>.mpr h]
  change ((range (n^2)).card:ℝ)⁻¹ * (∑ b ∈ range (n^2), bit (success g x z T b)) ≤ _
  rw [bit_sum _ (success g x z T),inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hn)),
    card_range,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ ip]
  refine (mul_le_mul_of_nonneg_right (block_count g x z (n^2) T hT) ip.le).trans ?_
  have s := mul_le_mul_of_nonneg_right a hw.le
  rw [show (l:ℝ) = period g z * (index g d z:ℝ) by rw [← Nat.cast_mul,index_eq hx]] at s
  linarith only [s]

section Training
variable (h : Trained hb hf l W t)
include h

lemma allowance (hx : x ∈ colour g d) (z : Fin n) (hw : 0 < W) :
    (Law.uniform (can_draw hb hf u)).prob (fun v => allows g l v x z) ≤ 2*W*(index g d z:ℝ)⁻¹ := by
  have hn : (range (n^2)).Nonempty := by
    obtain ⟨v,hv⟩ := can_draw hb hf u
    exact ⟨_,(mem_product.mp hv).2⟩
  rw [Law.prob,Law.uniform_pair (hb.product (pool_ready hf u)) hn]
  exact (Law.uniform _).cap _ _ fun v _ => orbit_weight hn hx z hw
    (fun y => l v.2 (outcome v) (v.1.val y)) (fun _ => h.1 _ _ _)

lemma fixed_output (hw : 0 < W) (z : Fin n) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => agrees g l v x z) ≤
      (2*W*(index g d z:ℝ)⁻¹) * W := by
  let μ := Law.uniform (can_draw hb hf u)
  let R := 2*W*(index g d z:ℝ)⁻¹
  have mass : ∑ x ∈ colour g d, μ.prob (fun v => allows g l v x z) ≤ W := by
    simp only [Law.prob]
    rw [← Law.linear_sum _ _ (fun x v => bit (allows g l v x z))]
    exact μ.cap _ _ fun v _ => h.width v z
  apply le_trans _ (mul_le_mul_of_nonneg_left mass (show 0 ≤ R by unfold R;positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [probability,sq]
  exact mul_le_mul_of_nonneg_right
    (allowance h hx z hw) (Law.prob_nonneg _ _)

lemma pairs (p : Peak g d) (hw : 0 < W) :
    ∑ x ∈ colour g d, (run hb hf u 2).mean (fun v => ((options g l v x).card:ℝ)) ≤
      (colour g d).card * (2*W^2*(1+log (n:ℝ))*Factors.count d) := by
  have e (x : Fin n) :
      (run hb hf u 2).mean (fun v => ((options g l v x).card:ℝ)) =
      ∑ z, (run hb hf u 2).prob (fun v => agrees g l v x z) :=
    Law.mean_count _ _ (fun z v => agrees g l v x z)
  simp_rw [e]
  rw [sum_comm]
  refine (sum_le_sum (fun z _ => fixed_output h hw z)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (index_sum p)
    (by positivity : 0 ≤ 2*W)) hw.le).trans_eq (by ring)

lemma deleted (p : Peak g d) (hw : 300 ≤ W) (hp : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => U < (options g l v x).card) ≤
      (colour g d).card / 100 := by
  have wp : 0 < W := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  refine (sum_le_sum (fun x _ => (run hb hf u 2).markov
    (f:=fun v => ((options g l v x).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ e => le_of_lt e))).trans ((pairs h p wp).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

omit h in
def certified (g : A n) (F : Finset (Fin n)) (l : Look n u) (U : ℝ)
    (v : Panel n u m) := F.filter fun x => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U

theorem often (p : Peak g d) (hw : 300 ≤ W) (hU : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (c : t ≤ 3/25) :
    1/2 ≤ (run hb hf u 2).prob
      (fun v => (colour g d).card ≤ 2*(certified g (colour g d) l U v).card) := by
  apply many_good _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U)
  let μ := run hb hf u 2
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => U < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (h.missed 2) (deleted h p hw hU room)).trans (by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)])

end Training

def raw (g : A n) (l : Look n u) (a : Packet n u m) (x : Fin n) :=
  univ.filter fun y => ∀ i, reads g l (a i) x y

def truncate (g : A n) (l : Look n u) (U : ℝ) (a : Packet n u m) (x : Fin n) :=
  if ((raw g l a x).card:ℝ) ≤ U then raw g l a x else ∅

lemma truncated_width (g : A n) (l : Look n u) (U : ℝ) (a : Packet n u m) (hw : 0 ≤ U) (x : Fin n) :
    ((truncate g l U a x).card:ℝ) ≤ U := by
  unfold truncate
  split
  · assumption
  rw [card_empty,Nat.cast_zero]
  positivity

lemma translated (g V X : A n) (l : Look n u) (v : Panel n u m) (x : Fin n) :
    raw g l (encode g V (X,v)) x = movedSet (X⁻¹*V) (options g l v x) := by
  let T := X⁻¹ * V
  ext y
  rw [movedSet,mem_map_equiv,raw,options,mem_filter,mem_filter]
  refine and_congr (by simp) ?_
  have e (i) : reads g l (make g T (v i)) x y ↔ allows g l (v i) x (T.val.symm y) := by
    simpa only [Equiv.apply_symm_apply] using reads_make g T l (v i) x (T.val.symm y)
  simp only [agrees,encode,← show T = X⁻¹*V from rfl,e]

lemma correct (g V X : A n) (l : Look n u) (v : Panel n u m)
    (hx : x ∈ certified g F l U v) :
    (X⁻¹).val (V.val x) ∈ truncate g l U (encode g V (X,v)) x := by
  obtain ⟨_,ht,hs⟩ := mem_filter.mp hx
  rw [truncate,translated,moved_card,ite_eq_left hs,movedSet]
  exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

theorem make_forecast (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g (n^2))
    (hw : 300 ≤ W) (hU : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (hu : 1 ≤ u) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S (2*r) D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ (u:ℝ) * log W * t)
    (miss : t ≤ 3/25)
    (pay : ((2:ℕ):ℝ)*(volume S (4*r) - volume S r + u*log n) + 40*(η*q)*log n ≤ θ*volume S r) :
    Nonempty (Forecast (ball S r) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S r)) (U)) := by
  obtain ⟨l,h⟩ := learn hb p.positive hr hu (by linarith : 1 < W) hp hJ cost
  exact ⟨⟨Panel n u 2, Packet n u 2, _, pool_ready (can_draw hb p.positive u) 2,
    certified g (colour g d) l U, encode g, fun _ => truncate g l U,
    fun _ _ => filter_subset _ _, often h p hw hU room miss,
    fun V _ => recovers g V _, fun _ hv => price hr powers hv (exp_pos _).le _
      (log_price (p.pos.trans_le p.top) pay),
    fun _ _ a _ => truncated_width _ _ _ a hU.le,
    fun _ _ _ _ _ _ _ hx => correct _ _ _ _ _ hx⟩⟩

end Babai.Alt.Decoder.Two
end
end

section
/- Improved/Success.lean -/
/-!
# Two independent guesses

Keeping a small positive fraction of correct labels is enough.
At a given letter the chance of success twice is the square of
the one-test chance. We use the tangent line to this square at 3/20.
-/
open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Decoder.Two
open Classical
variable {n u m d K k q i : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W U J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}


lemma some_labels {G I : Type*} {C : Finset G} (ν : Law C) (f : Finset I)
    (hf : f.Nonempty) (P : I → G → Prop)
    [∀ v, DecidablePred (fun i => P i v)]
    (h : ∑ x ∈ f, ν.prob (fun v => ¬P x v) ≤ 79/80 * (f.card:ℝ)) :
    1/256 ≤ ν.prob (fun v => f.card ≤ 256*(f.filter fun x => P x v).card) := by
  let Q (v : G) := f.card ≤ 256*(f.filter fun x => P x v).card
  have bound : 255/256 * (f.card:ℝ) * ν.prob (fun v => ¬Q v) ≤ 79/80 * (f.card:ℝ) := by
    have c := ν.mean_count f (fun x v => ¬P x v)
    refine le_trans (ν.markov (fun _ _ => by positivity) ?_) (c.le.trans h)
    intro v _ hv
    have count := card_filter_add_card_filter_not (s:=f) (p:=fun x => P x v)
    unfold Q at hv
    have u : 255*f.card ≤ (f.filter fun x => ¬P x v).card * 256 := by omega
    have w : 255*(f.card:ℝ) ≤ ((f.filter fun x => ¬P x v).card:ℝ)*256 := by exact_mod_cast u
    linarith only [w]
  rw [ν.complement] at bound
  have fp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hf)
  change 1/256 ≤ ν.prob Q
  apply le_of_mul_le_mul_right _ fp
  linarith only [bound,fp]

variable (h : Trained hb hf l W t)
include h in
lemma two_attempts (c : t ≤ 85/100) :
    ∑ x ∈ colour g d, (run hb hf u 2).prob (fun v => ¬agrees g l v x x) ≤
      391/400 * ((colour g d).card:ℝ) := by
  let ν := Law.uniform (can_draw hb hf u)
  let e (x : Fin n) := ν.prob (fun v => ¬allows g l v x x)
  have ps (x : Fin n) (_ : x ∈ colour g d) :
      (run hb hf u 2).prob (fun v => ¬agrees g l v x x) ≤ 289/400 + 3/10*e x := by
    unfold e ν
    rw [Law.complement,probability,Law.complement]
    nlinarith only [sq_nonneg ((Law.uniform (can_draw hb hf u)).prob (fun v =>
      allows g l v x x) - 3/20)]
  refine (sum_le_sum ps).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  have z : ∑ x ∈ colour g d, e x ≤ (colour g d).card * t := h.misses
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (colour g d).card)]

include h in
theorem partial_often (p : Peak g d) (hw : 300 ≤ W) (hU : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (c : t ≤ 85/100) :
    1/256 ≤ (run hb hf u 2).prob
      (fun v => (colour g d).card ≤ 256*(certified g (colour g d) l U v).card) := by
  apply some_labels _ _ hf (fun x v => agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U)
  let μ := run hb hf u 2
  have e (x : Fin n) (_ : x ∈ colour g d) := μ.split_le
    (P:=fun v => ¬agrees g l v x x) (Q:=fun v => U < (options g l v x).card)
    (T:=fun v => ¬(agrees g l v x x ∧ ((options g l v x).card:ℝ) ≤ U))
    (fun _ _ h => or_iff_not_imp_left.mpr fun p => lt_of_not_ge fun q => h ⟨not_not.mp p,q⟩)
  refine (sum_le_sum e).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (two_attempts h c) (deleted h p hw hU room)).trans (by linarith)


/-- The examples are read using the inverse of the training word. It
remains in the same ball, so we need the list bound only at radius r. -/
private lemma training_same (μ : Law (ball S r ×ˢ pool F u)) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J) :
    μ.given outcome Prod.snd ≤ log J := by
  apply μ.given_size _ _ (fun D => listImages S r D F) _ hp (fun _ _ => hJ _)
  intro v hv
  obtain ⟨hb,hp⟩ := mem_product.mp hv
  refine mem_filter.mpr ⟨mem_reachable.mpr ⟨v.1⁻¹,(mem_ball_inv hb),?_⟩,pool_mem.mp hp⟩
  exact funext fun i => v.1.val.symm_apply_apply (v.2 i)

private theorem learn_same (hb : (ball S r).Nonempty) (hf : F.Nonempty)
    (hu : 1 ≤ u) (hw : 1 < W) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J)
    (cost : log J ≤ (u:ℝ) * log W * t) :
    ∃ l : Look n u, Trained hb hf l W t := by
  let μ := Law.uniform (hb.product (pool_ready hf u))
  obtain ⟨x,_⟩ := id hf
  obtain ⟨i,hi⟩ := cheap μ x hu
  have hF : ∀ v ∈ ball S r ×ˢ pool F u, coord i v ∈ F :=
    fun _ hv => pool_mem.mp (mem_product.mp hv).2 i
  refine ⟨lookup μ x i W,fun _ _ _ => μ.likely_size _ _ hF (zero_lt_one.trans hw) _,?_⟩
  let miss (z : Sample n u) := coord i z ∉ μ.likely (side x i) (coord i) F W (side x i z)
  refine le_trans (b:=μ.prob miss) (le_of_eq ?_) ?_
  · rw [Law.prob,← Law.fresh hb hf i (fun v => bit (miss v))]
    refine μ.congr fun v _ => (Law.uniform hf).congr fun y _ => ?_
    exact congrArg bit (propext (not_congr (actual μ x i W v y)))
  have a := (mul_le_mul_of_nonneg_left (μ.likely_loss (side x i) _ hF (W:=W))
    (Nat.cast_nonneg (α:=ℝ) u)).trans (hi.trans ((training_same μ hp hJ).trans cost))
  rw [← mul_assoc] at a
  exact le_of_mul_le_mul_left a (mul_pos (Nat.cast_pos.mpr hu) (log_pos hw))


theorem make_partial (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g (n^2))
    (hw : 300 ≤ W) (hU : 0 < U)
    (room : 200*W^2*(1+log (n:ℝ))*Factors.count d ≤ U)
    (hu : 1 ≤ u) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S r D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ (u:ℝ) * log W * t)
    (miss : t ≤ 85/100)
    (pay : ((2:ℕ):ℝ)*(volume S (4*r) - volume S r + log J + u*(log n - log (colour g d).card)) + 40*(η*q)*log n ≤ θ*volume S r) :
    Nonempty (PartialForecast (ball S r) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S r)) (U)) := by
  obtain ⟨l,h⟩ := learn_same hb p.positive hu (by linarith : 1 < W) hp hJ cost
  exact ⟨⟨Panel n u 2, Packet n u 2, _, pool_ready (can_draw hb p.positive u) 2,
    certified g (colour g d) l U, encode g, fun _ => truncate g l U,
    fun _ _ => filter_subset _ _, partial_often h p hw hU room miss,
    fun V _ => recovers g V _, fun _ hv => price_tickets hr powers hv (exp_pos _).le hJ
      (log_tickets (p.pos.trans_le p.top) (Nat.cast_pos.mpr (card_pos.mpr p.positive)) hp pay),
    fun _ _ a _ => truncated_width _ _ _ a hU.le,
    fun _ _ _ _ _ _ _ hx => correct _ _ _ _ _ hx⟩⟩

end Babai.Alt.Decoder.Two
end
end
