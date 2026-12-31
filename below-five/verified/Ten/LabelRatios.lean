import Ten.ReferenceEntries
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# The three coordinate groups

The square and long-line tests are formulated in conjugates of a
single elementary abelian group. The signed shifts change the
coordinates, including the conjugation by the middle reference label.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G U : Type*} [Group G] {D : G → Prop} {P Q R : Subgroup G} {a b c : U → U → G}

def SquareFree (D : G → Prop) (P R : Subgroup G) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ R, ∀ w ∈ R,
  D x → D y → D (x⁻¹*y) → D z → D w → D (z⁻¹*w) →
  (x*z)^2 = 1 → (y*w)^2 = 1 → (x*z*(y*w))^2 = 1 → False

def LongFree (D : G → Prop) (P Q R : Subgroup G) : Prop :=
  ∀ T : Finset G, 10^6 < T.card → (∀ x ∈ T, x ∈ P) →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → D (x⁻¹*y)) →
    ∀ b ∈ Q, ∀ c ∈ R, (b = 1 ∨ D b) → (c = 1 ∨ D c) →
    (∀ x ∈ T, Commute x (b*c)) → b = 1 ∧ c = 1

structure Clear (D : G → Prop) (P Q R : Subgroup G) : Prop where
  square : SquareFree D P R
  lineP : LongFree D P Q R
  lineR : LongFree D R P Q

structure Ratios (D : G → Prop) (P : Subgroup G) (a : U → U → G) : Prop where
  inside : ∀ i j, a i j ∈ P
  same : ∀ i, a i i = 1
  apart : ∀ i, Function.Injective (a i)
  diff : ∀ i j k, j ≠ k → D ((a i j)⁻¹*a i k)
  commute : ∀ i j k, Commute (a i j) (a i k)

theorem Ratios.nontriv (h : Ratios D P a) {i j : U} (e : i ≠ j) : D (a i j) := by
  have t := h.diff i i j e
  rwa [h.same,inv_one,one_mul] at t

theorem Ratios.possible (h : Ratios D P a) (i j : U) : a i j = 1 ∨ D (a i j) := by
  by_cases e : i = j
  · exact .inl (e ▸ h.same _)
  · exact .inr (h.nontriv e)

theorem reflectedLine (q : LongFree D P Q R)
    (ha : Ratios D P a) (hb : Ratios D Q b) (hc : Ratios D R c)
    (i j k : U) (T : Finset U) (many : 10^6 < T.card) (v w : U)
    (line : ∀ u ∈ T, Commute (a i u) (b j v*c k w)) : v = j ∧ w = k := by
  let S := T.image (a i)
  have size : 10^6 < S.card := by unfold S;rw [card_image_of_injective _ (ha.apart i)];exact many
  have inside (x : G) (hx : x ∈ S) : x ∈ P := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact ha.inside i u
  have diff (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ S) (ne : x ≠ y) : D (x⁻¹*y) := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨u',_,rfl⟩ := mem_image.mp hy
    exact ha.diff i u u' (fun e => ne (congrArg (a i) e))
  have comm (x : G) (hx : x ∈ S) : Commute x (b j v*c k w) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact line u hu
  obtain ⟨e,f⟩ := q S size inside diff _ (hb.inside j v) _ (hc.inside k w)
    (hb.possible _ _) (hc.possible _ _) comm
  exact ⟨hb.apart j (e.trans (hb.same j).symm),hc.apart k (f.trans (hc.same k).symm)⟩

theorem Clear.test (q : Clear D P Q R) {A B C : U → G} (v : U)
    (ha : Ratios D P (outer A)) (hb : Ratios D Q (middle B))
    (hc : Ratios D R (last B C v)) : Inspected A B C v where
  matching i j k l m n a' b' c' d' e' f' := q.square _ (ha.inside i j) _ (ha.inside i k)
    _ (hc.inside l m) _ (hc.inside l n) (ha.nontriv a') (ha.nontriv c') (ha.diff i j k e')
    (hc.nontriv b') (hc.nontriv d') (hc.diff l m n f')
  left i w := reflectedLine q.lineP ha hb hc i v w
  right i w := reflectedLine q.lineR hc ha hb w i v
  commuteLeft := ha.commute
  commuteRight := hc.commute

variable {J : Subgroup G} {f : U → G}

def colour (J : Subgroup G) (g : G) := J.map (MulAut.conj g).toMonoidHom
def ratio (f : U → G) (g : G) (i j : U) := MulAut.conj g ((f i)⁻¹*f j)

structure Labels (D : G → Prop) (J : Subgroup G) (f : U → G) : Prop where
  sq : ∀ a ∈ J, a^2=1
  cm : ∀ a ∈ J, ∀ b ∈ J, Commute a b
  inj : Function.Injective f
  inside : ∀ i, f i ∈ J
  small : ∀ i j, i ≠ j → D ((f i)⁻¹*f j)

def StableD (D : G → Prop) := ∀ g x, D x → D (MulAut.conj g x)

theorem Labels.selfInv (h : Labels D J f) (i : U) : (f i)⁻¹ = f i := by
  have e := h.sq _ (h.inside i)
  rw [pow_two] at e
  exact inv_eq_of_mul_eq_one_right e

theorem Labels.cmPair (h : Labels D J f) (i j : U) : Commute (f i) (f j) :=
  h.cm _ (h.inside i) _ (h.inside j)

theorem Labels.ratios (h : Labels D J f) (d : StableD D) (g : G) :
    Ratios D (colour J g) (ratio f g) := by
  have inc (i j : U) : (f i)⁻¹*f j ∈ J := J.mul_mem (J.inv_mem (h.inside i)) (h.inside j)
  constructor
  · intro i j
    exact ⟨_,inc i j,rfl⟩
  · intro i
    rw [ratio,inv_mul_cancel,map_one]
  · intro i j k e
    exact h.inj (mul_left_cancel ((MulAut.conj g).injective e))
  · intro i j k ne
    rw [ratio,ratio,← map_inv,← map_mul,show ((f i)⁻¹*f j)⁻¹*((f i)⁻¹*f k) = (f j)⁻¹*f k by group]
    exact d _ _ (h.small j k ne)
  · intro i j k
    exact (h.cm _ (inc i j) _ (inc i k)).map (MulAut.conj g).toMonoidHom

def rear (x : G) (i : Index G) := i.2.2⁻¹ * if i.2.1 then 1 else x
def front (x : G) (i : Index G) := i.1 * if i.2.1 then x else 1
def shift (x : G) (f : U → G) (i : Index G) := factor (fun a => x*f a) i

variable (h : Labels D J f) (x : G) (i j k : Index G)

include h in
theorem outerRatio : outer (shift x f i) = ratio f (rear x i) := by
  funext u v
  rcases i with ⟨l,s,r⟩
  cases s
  · simp only [outer,shift,factor,signed,ratio,rear,Bool.false_eq_true,↓reduceIte,MulAut.conj_apply,mul_inv_rev,inv_inv,h.selfInv]
    group
  · simp only [outer,shift,factor,signed,ratio,rear,↓reduceIte,MulAut.conj_apply]
    group

include h in
theorem middleRatio : middle (shift x f j) = ratio f (front x j) := by
  funext u v
  rcases j with ⟨l,s,r⟩
  have e := (h.cmPair u v).eq
  cases s
  · simp only [middle,shift,factor,signed,ratio,front,Bool.false_eq_true,↓reduceIte,MulAut.conj_apply,mul_inv_rev,inv_inv,h.selfInv]
    group
    rw [mul_assoc _ (f u) (f v),e,← mul_assoc]
  · simp only [middle,shift,factor,signed,ratio,front,↓reduceIte,MulAut.conj_apply,mul_inv_rev,h.selfInv]
    group
    rw [mul_assoc _ (f u) (f v),e,← mul_assoc]

include h in
theorem lastRatio (v : U) :
    last (shift x f j) (shift x f k) v = ratio f (shift x f j v*front x k) := by
  funext u w
  change shift x f j v * middle (shift x f k) u w * (shift x f j v)⁻¹ = _
  rw [middleRatio h x k,ratio,ratio,MulAut.conj_apply,MulAut.conj_apply]
  group

include h in
theorem inspectOfClear (d : StableD D) (v : U)
    (c : Clear D (colour J (rear x i)) (colour J (front x j))
      (colour J (shift x f j v*front x k))) :
    Inspected (shift x f i) (shift x f j) (shift x f k) v := by
  apply c.test
  · rw [outerRatio h x i]
    exact h.ratios d _
  · rw [middleRatio h x j]
    exact h.ratios d _
  · rw [lastRatio h x j k v]
    exact h.ratios d _

end Ten.Three
end

#print axioms Ten.Three.Clear.test
#print axioms Ten.Three.Labels.ratios
#print axioms Ten.Three.inspectOfClear
