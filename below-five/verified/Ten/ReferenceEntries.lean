import Ten.SignedMasks

/-!
# Moving the reference triple to the identity

Take all triples whose product lies in a fixed elementary abelian
coset. In coordinates centred at one of them, every marked entry is
an involution and any two marked entries commute. The frame for the
three coordinate groups depends only on the middle reference label.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Three

variable {U G : Type*} [Group G] (A B C : U → G)
    {S : Finset (Triple U)} {x : G} {J : Subgroup G}

def path (y : Triple U) := A (first y)*(B (second y)*C (third y))

def outer (u v : U) := (A u)⁻¹*A v
def middle (u v : U) := B v*(B u)⁻¹
def last (u v w : U) := B u * (C w*(C v)⁻¹) * (B u)⁻¹

def delta (r y : Triple U) :=
  outer A (first r) (first y) * middle B (second r) (second y) *
    last B C (second r) (third r) (third y)

def base (x : G) (r : Triple U) := (A (first r))⁻¹*x

theorem changeBase (x : G) (r y : Triple U) :
    delta A B C r y =
    base A x r * ((x⁻¹*path A B C y)*(x⁻¹*path A B C r)⁻¹) * (base A x r)⁻¹ := by
  unfold delta outer middle last base path
  group

theorem entryDelta {r y : Triple U}
    (hr : r ∈ entries (path A B C) S x J) (hy : y ∈ entries (path A B C) S x J) :
    ∃ g ∈ J, delta A B C r y = base A x r*g*(base A x r)⁻¹ :=
  ⟨_,J.mul_mem (mem_filter.mp hy).2 (J.inv_mem (mem_filter.mp hr).2),changeBase A B C x r y⟩

structure Aligned (T : Finset (Triple U)) : Prop where
  inv : ∀ r ∈ T, ∀ y ∈ T, delta A B C r y ^ 2 = 1
  comm : ∀ r ∈ T, ∀ y ∈ T, ∀ z ∈ T, Commute (delta A B C r y) (delta A B C r z)

theorem aligned (sq : ∀ g ∈ J, g^2=1) (cm : ∀ g ∈ J, ∀ h ∈ J, Commute g h) :
    Aligned A B C (entries (path A B C) S x J) := by
  constructor
  · intro r hr y hy
    obtain ⟨g,hg,e⟩ := entryDelta A B C hr hy
    have b (z : G) : (z*g*z⁻¹)^2 = z*g^2*z⁻¹ := by rw [pow_two,pow_two];group
    rw [e,b,sq g hg,mul_one,mul_inv_cancel]
  · intro r hr y hy z hz
    obtain ⟨g,hg,e⟩ := entryDelta A B C hr hy
    obtain ⟨h,hh,d⟩ := entryDelta A B C hr hz
    rw [e,d]
    show _ * _ = _ * _
    have q (b : G) (s t : G) : b*s*b⁻¹*(b*t*b⁻¹) = b*(s*t)*b⁻¹ := by group
    rw [q,q,(cm g hg h hh).eq]

end Ten.Three
end

/-!
## Tests at one middle label

The matching test uses the two outer coordinates. The line tests
ask whether many ratios of one coordinate commute with a product
of ratios from the remaining two.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Three

variable {U G : Type*} [Group G] {A B C : U → G} {T : Finset (Triple U)}

structure Inspected (A B C : U → G) (v : U) : Prop where
  matching : ∀ i j k l m n : U, i ≠ j → l ≠ m → i ≠ k → l ≠ n → j ≠ k → m ≠ n →
    (outer A i j * last B C v l m)^2 = 1 →
    (outer A i k * last B C v l n)^2 = 1 →
    (outer A i j * last B C v l m * (outer A i k * last B C v l n))^2 = 1 → False
  left : ∀ i w : U, ∀ L : Finset U, 10^6 < L.card → ∀ b c,
    (∀ u ∈ L, Commute (outer A i u) (middle B v b * last B C v w c)) →
    b = v ∧ c = w
  right : ∀ i w : U, ∀ L : Finset U, 10^6 < L.card → ∀ a b,
    (∀ u ∈ L, Commute (last B C v w u) (outer A i a * middle B v b)) →
    a = i ∧ b = v
  commuteLeft : ∀ i j k, Commute (outer A i j) (outer A i k)
  commuteRight : ∀ i j k, Commute (last B C v i j) (last B C v i k)

def Checked (A B C : U → G) (T : Finset (Triple U)) :=
  ∀ r ∈ T, Inspected A B C (second r)

theorem atSlice {r y : Triple U} (e : second y = second r) :
    delta A B C r y = outer A (first r) (first y) *
      last B C (second r) (third r) (third y) := by
  rw [delta,middle,e,mul_inv_cancel,mul_one]

theorem noMatch (align : Aligned A B C T) (ok : Checked A B C T) (v : U) :
    Avoid first third (T.filter fun y => second y = v) := by
  intro r hr y hy z hz i j k l m n
  obtain ⟨hr,u⟩ := mem_filter.mp hr
  obtain ⟨hy,u'⟩ := mem_filter.mp hy
  obtain ⟨hz,u''⟩ := mem_filter.mp hz
  have a := align.inv r hr y hy
  have b := align.inv r hr z hz
  have c := (align.comm r hr y hy z hz).mul_pow 2
  rw [a,b,mul_one] at c
  rw [atSlice (u'.trans u.symm)] at a c
  rw [atSlice (u''.trans u.symm)] at b c
  exact (ok r hr).matching _ _ _ _ _ _ i j k l m n a b c

end Ten.Three
end

/-!
## The two long-line arguments

All marked entries commute in the frame determined by a marked
reference. On a line varying one of the outer coordinates this
forces commutation with the product of the other two ratios.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Three

variable {U G : Type*} [Group G] {A B C : U → G} {T : Finset (Triple U)}

theorem uniqueTriple {x y : Triple U} (e : first x = first y) (d : second x = second y)
    (f : third x = third y) : x = y := Prod.ext e (Prod.ext d f)

theorem removeFirst {u a b c : G} (h : Commute u (a*b*c)) (k : Commute u a) :
    Commute u (b*c) := by
  have t := k.inv_right.mul_right h
  rwa [mul_assoc a b c,inv_mul_cancel_left] at t

theorem removeLast {u a b c : G} (h : Commute u (a*b*c)) (k : Commute u c) :
    Commute u (a*b) := by
  have t := h.mul_right k.inv_right
  rwa [mul_inv_cancel_right] at t

theorem firstLine (align : Aligned A B C T) (ok : Checked A B C T) :
    LineBound third first second T (10^6) := by
  intro v w many
  let L := T.filter fun x => second x = v ∧ third x = w
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < L.card by exact lt_trans (by norm_num) many)
  obtain ⟨rT,rv,rw'⟩ := mem_filter.mp hr
  have m := ok r rT
  have inj : Set.InjOn first (↑L : Set (Triple U)) := by
    intro x hx y hy e
    obtain ⟨_,a,b⟩ := mem_filter.mp hx
    obtain ⟨_,c,d⟩ := mem_filter.mp hy
    exact uniqueTriple e (a.trans c.symm) (b.trans d.symm)
  have big : 10^6 < (L.image first).card := by rw [card_image_of_injOn inj];exact many
  have forced (y : Triple U) (hy : y ∈ T) : second y = second r ∧ third y = third r := by
    refine m.left (first r) (third r) _ big _ _ ?_
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨xT,xv,xw⟩ := mem_filter.mp hx
    have c := align.comm r rT x xT y hy
    have e : delta A B C r x = outer A (first r) (first x) := by
      rw [atSlice (xv.trans rv.symm),last,xw,rw',mul_inv_cancel,mul_one,mul_inv_cancel,mul_one]
    rw [e,delta] at c
    exact removeFirst c (m.commuteLeft _ _ _)
  intro x hx y hy e
  exact uniqueTriple e ((forced x hx).1.trans (forced y hy).1.symm)
    ((forced x hx).2.trans (forced y hy).2.symm)

theorem thirdLine (align : Aligned A B C T) (ok : Checked A B C T) :
    LineBound first third second T (10^6) := by
  intro v w many
  let L := T.filter fun x => second x = v ∧ first x = w
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < L.card by exact lt_trans (by norm_num) many)
  obtain ⟨rT,rv,rw'⟩ := mem_filter.mp hr
  have m := ok r rT
  have inj : Set.InjOn third (↑L : Set (Triple U)) := by
    intro x hx y hy e
    obtain ⟨_,a,b⟩ := mem_filter.mp hx
    obtain ⟨_,c,d⟩ := mem_filter.mp hy
    exact uniqueTriple (b.trans d.symm) (a.trans c.symm) e
  have big : 10^6 < (L.image third).card := by rw [card_image_of_injOn inj];exact many
  have forced (y : Triple U) (hy : y ∈ T) : first y = first r ∧ second y = second r := by
    refine m.right (first r) (third r) _ big _ _ ?_
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨xT,xv,xw⟩ := mem_filter.mp hx
    have c := align.comm r rT x xT y hy
    have e : delta A B C r x = last B C (second r) (third r) (third x) := by
      rw [atSlice (xv.trans rv.symm),outer,xw,rw',inv_mul_cancel,one_mul]
    rw [e,delta] at c
    exact removeLast c (m.commuteRight _ _ _)
  intro x hx y hy e
  exact uniqueTriple ((forced x hx).1.trans (forced y hy).1.symm)
    ((forced x hx).2.trans (forced y hy).2.symm) e

end Ten.Three
end

/-!
## Testing only the middle label

All three factors may have different label maps after the masks
have been exposed. The two tests imply every coset bound required
for the retained sample.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Three

variable {U I G : Type*} [Group G] {A B C : U → G}
    {S : Finset (Triple U)}

theorem tested (ok : Checked A B C S) : Patterns (path A B C) S := by
  intro x J sq cm
  have a := aligned A B C (x:=x) (S:=S) sq cm
  have t : Checked A B C (entries (path A B C) S x J) :=
    fun r hr => ok r (mem_filter.mp hr).1
  exact ⟨noMatch a t,thirdLine a t,firstLine a t⟩

variable [Fintype U] (F : I → U → G)

def inspect (i : Triple I) (v : U) : Prop :=
  Inspected (F (first i)) (F (second i)) (F (third i)) v

theorem verified (i : Triple I) :
    Patterns (word F i) (retained (inspect F) i) :=
  tested (A:=F (first i)) (B:=F (second i)) (C:=F (third i))
    (fun _ hy => (mem_filter.mp hy).2)

variable [Nonempty U] [Fintype G] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : Acting G E} {ξ : E}
    {σ : Law G} {f : U → G} {H : ℝ}

def Passed (σ : Law G) (f : U → G) :=
  ∀ v, 0.9999 ≤ ∑ i, (tripleLaw (masks σ)).w i *
    (if inspect (factor f) i v then (1:ℝ) else 0)

theorem fromTests (hh : 0 < H) (sym : σ.rev = σ)
    (small : σ.inside (a.gauge ξ) (0.00005*H))
    (rad : ∀ u, (a.gauge ξ).dist (f u) ≤ H)
    (prob : Passed σ f) :
    GoodLaw a ξ H (Fintype.card U) :=
  fromMasks hh sym small rad (inspect (factor f)) prob (fun i _ => verified _ i)

end Ten.Three
end

#print axioms Ten.Three.aligned
#print axioms Ten.Three.noMatch
#print axioms Ten.Three.firstLine
#print axioms Ten.Three.thirdLine
#print axioms Ten.Three.fromTests
