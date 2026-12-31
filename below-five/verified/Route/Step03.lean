import Route.Step02

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Improved, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/-!
# The three-letter argument with a unit-radius supply

Adapted from Adam Thomas's proof in diameter/Improved on adam/faster-diameter,
commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4. This is the code in
LinkedSets through ThreeQuery under a separate namespace, with unit radius
in the definitions of the available short words and Escape. The procedure
in prepare.py checks the source files against the upstream hashes.

The large list already lives inside the alphabet. The longer ambient
alphabet that supplies the three-letter law will be treated separately.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
def anchor {n : ℕ} (_S : Finset (A n)) : ℝ := 1
lemma anchor_nonneg {n : ℕ} (S : Finset (A n)) : 0 ≤ anchor S := zero_le_one
def Escape {n : ℕ} (S : Finset (A n)) : Prop :=
  ∀ T : Finset (Fin n), (T.card:ℝ) < log (n:ℝ)^(151/100:ℝ) →
    ∃ g ∈ ball S (2*anchor S), Pins g T ∧ n < 4*(moved g).card
end Diameter250.Initial.UnitTri
end

/-!
# Following two letters with a single set

For each still possible image x ↦ y, a set U anchored at x has the same
image V under *every* short word realising that image. To ensure this,
close U under words of twice the length fixing x. A product of two
realisations, the first inverted, is such a word.

After a trial one only needs a lower bound on the new U and an upper
bound on its possible images. Closing the lower set uses at most n
more steps, since growth stops when no new point can be added.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

def Sends (S : Finset (A n)) (T : Finset (Fin n)) (x y : Fin n) (g : A n) :=
  g ∈ ball S (2*anchor S) ∧ Pins g T ∧ g.val x = y

def Live (S : Finset (A n)) (T : Finset (Fin n)) (x y : Fin n) :=
  ∃ g, Sends S T x y g

lemma Sends.fewer (q : Sends S Z x y g) (h : T ⊆ Z) : Sends S T x y g :=
  ⟨q.1,fun _ hi => q.2.1 _ (h hi),q.2.2⟩

lemma Live.fewer (q : Live S Z x y) (h : T ⊆ Z) : Live S T x y := by
  obtain ⟨v,hv⟩ := q
  exact ⟨v,hv.fewer h⟩

structure Linked (S : Finset (A n)) (T : Finset (Fin n)) (x y : Fin n)
    (U V : Finset (Fin n)) : Prop where
  stable : Preserved S (2*anchor S) (insert x T) U
  sends : ∀ {g}, Sends S T x y g → U.image g.val = V

lemma Linked.extend (q : Linked S T x y U V) (h : T ⊆ Z) : Linked S Z x y U V :=
  ⟨Build.stable_more q.stable (insert_subset_insert x h),fun hg => q.sends (hg.fewer h)⟩

lemma Linked.single (S : Finset (A n)) (x y : Fin n) :
    Linked S ∅ x y {x} {y} := by
  refine ⟨?_,fun h => by rw [image_singleton,h.2.2]⟩
  intro g _ p i hi
  rw [mem_singleton.mp hi,p _ (mem_insert_self _ _)]
  exact mem_singleton_self _

lemma Linked.size (q : Linked S T x y U V) (h : Live S T x y) : V.card = U.card := by
  obtain ⟨w,hw⟩ := h
  rw [←q.sends hw,card_image_of_injective _ w.val.injective]

lemma same_image (h : Preserved S (2*anchor S) (insert x T) U)
    (a : Sends S T x y v) (b : Sends S T x y g) : U.image v.val = U.image g.val := by
  have p : Pins (g⁻¹*v) (insert x T) := by
    intro i hi
    change g.val.symm (v.val i) = i
    apply g.val.symm_apply_eq.mpr
    rcases mem_insert.mp hi with rfl|e
    · exact a.2.2.trans b.2.2.symm
    exact (a.2.1 i e).trans (b.2.1 i e).symm
  have t : g⁻¹*v ∈ ball S (2*(2*anchor S)) := by
    have hn := anchor_nonneg S
    rw [two_mul]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv b.1) a.1
  apply eq_of_subset_of_card_le _ (by
    rw [card_image_of_injective _ g.val.injective,card_image_of_injective _ v.val.injective])
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨_,h _ t p _ hj,g.val.apply_symm_apply (v.val j)⟩

def cost (S : Finset (A n)) : ℝ := 2*anchor S+n*(2*(2*anchor S))

lemma cost_nonneg (S : Finset (A n)) : 0 ≤ cost S := by
  have hp := anchor_nonneg S
  unfold cost
  positivity

lemma Linked.follow (q : Linked S T x y U V) (a : Live S T x y)
    (L : Finset (Fin n)) (F : Finset (Fin n) → Finset (Fin n))
    (m : ∀ g ∈ ball S (cost S), Pins g T → ∀ i ∈ L, g.val i ∈ F (U.image g.val)) :
    ∃ U' V', Linked S T x y U' V' ∧ L ⊆ U' ∧ U' ⊆ F U ∧ V' ⊆ F V := by
  have hp := anchor_nonneg S
  have f : Build.From S (2*anchor S) ((0:ℕ)*(2*(2*anchor S))) (insert x T) L L :=
    fun i hi => ⟨i,hi,1,one_ball _ _,⟨fun _ _ => rfl,fun _ _ _ hj => hj⟩,rfl⟩
  obtain ⟨U',l,p,w⟩ := f.close (by positivity) (Nat.zero_le _) (Nat.zero_le _) (Subset.refl _)
  obtain ⟨g,hg⟩ := a
  refine ⟨U',U'.image g.val,⟨p,fun hv => same_image p hv hg⟩,l,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,v,hv,c,rfl⟩ := w i hi
    have b := m v (ball_mono (le_add_of_nonneg_left (by positivity : 0 ≤ 2*anchor S)) hv)
      (fun _ he => c.pins _ (mem_insert_of_mem he)) j hj
    rwa [Pair.permutes (c.keeps _ q.stable)] at b
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj,v,hv,c,rfl⟩ := w t ht
  have pin : Pins (g*v) T := by
    intro i hi
    change g.val (v.val i) = i
    rw [c.pins _ (mem_insert_of_mem hi),hg.2.1 _ hi]
  have b := m (g*v) (mem_ball_mul (by positivity) (by positivity) hg.1 hv) pin j hj
  have hu : U.image (g*v).val = V := by
    rw [show (g*v).val = g.val * v.val by rfl]
    change image (g.val ∘ v.val) U = V
    rw [←image_image,Pair.permutes (c.keeps _ q.stable),q.sends hg]
  rw [hu] at b
  exact b

end Diameter250.Initial.UnitTri
end

/-!
# A fixed row distinguishes two sets

The first two moments of the difference only see the disjoint parts.
In the third-moment truncation we use the entire sets so that even
points in their intersection are allowed a row error.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

variable {Y : Sym n → Finset (Fin n)}

lemma cross (h : Sample μ (δ n) 3) (a : Target μ ∅ Y d) (dj : Disjoint U V)
    (eq : V.card = U.card) :
    μ.mean (fun w => tally Y U w.val * tally Y V w.val) ≤
      ((1+3*δ n)*expected U d)^2 := by
  have t {i j : Fin n} (hi : i ∈ U) (hj : j ∈ V) :
      μ.mean (fun w => hit Y i w.val * hit Y j w.val) ≤ (rate n d)^2 := by
    have c : j ∉ ({i} : Finset (Fin n)) :=
      fun e => disjoint_left.mp dj hi (mem_singleton.mp e ▸ hj)
    have z := a.cost h (empty_subset _) (by simp : ({i} : Finset (Fin n)).card < max 3 (min 4 3))
      c (a.probe (empty_subset _) (mem_singleton_self i)) (fun _ => bit_pos _)
    rw [pow_two]
    exact z.trans (mul_le_mul_of_nonneg_left (a.hi h (by simp)) (rate_nn h.tall d))
  rw [tally_linear μ _ _ (tally Y V),←rate_total,mul_pow,
    sq (U.card:ℝ),mul_assoc,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  simp only [tally,mul_sum]
  rw [μ.linear_sum V (fun j w => hit Y i w.val * hit Y j w.val),
    ←eq,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ hj => t hi hj

lemma apart_gap (h : Sample μ (δ n) 3) (a : Target μ ∅ Y d) (half : 100*d ≤ 51*n)
    (dj : Disjoint U V) (eq : V.card = U.card) (small : 20*U.card ≤ n)
    (top : expected U d ≤ Q) :
    1/2*expected U d ≤ μ.mean (fun w => (tally Y U w.val-tally Y V w.val)^2) := by
  have c := cross h a dj eq
  have e := tiny h.tall
  have z := expected_nn U d
  have k := (mul_le_mul_of_nonneg_left top e.1.le).trans (error_q h.tall)
  have m := mul_le_mul_of_nonneg_right k z
  have t := mul_le_mul_of_nonneg_left m e.1.le
  have l := mul_le_mul_of_nonneg_right e.2 z
  have v := a.second_lo h (by simp : ∀ i ∈ V, i ∉ (∅ : Finset (Fin n))) half (by rwa [eq])
  rw [show expected V d = expected U d by rw [expected,expected,eq]] at v
  have form (s t : ℝ) : 2*s*t = 2*(s*t) := by ring
  simp only [sub_sq,form,μ.mean_add,μ.mean_sub,μ.scale]
  linarith only [z,m,t,l,c,v,a.second_lo h (by simp) half small]

lemma tally_remove (Y : Sym n → Finset (Fin n)) (U V : Finset (Fin n)) (σ : Sym n) :
    tally Y U σ-tally Y V σ = tally Y (U \ V) σ-tally Y (V \ U) σ := by
  have q (S T : Finset (Fin n)) :
      tally Y (S \ T) σ + tally Y (S ∩ T) σ = tally Y S σ := by
    unfold tally
    rw [←sum_union (disjoint_left.mpr fun _ h e => (mem_sdiff.mp h).2 (mem_inter.mp e).2)]
    congr 1
    ext i
    simp
  have t := q V U
  rw [inter_comm] at t
  linarith only [t,q U V]

lemma full_gap (h : Sample μ (δ n) 3) (a : Target μ ∅ Y d) (half : 100*d ≤ 51*n)
    (eq : V.card = U.card) (b : Balanced U d) (sep : U.card ≤ 4*(U \ V).card) :
    1/8*expected U d ≤ μ.mean (fun w => (tally Y U w.val-tally Y V w.val)^2) := by
  have q := card_le_card (show U \ V ⊆ U from sdiff_subset)
  have ge : expected (U \ V) d ≤ expected U d :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) (by positivity)
  have lo : expected U d ≤ 4*expected (U \ V) d := by
    rw [expected,expected,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sep) (by positivity)
  have diff : (V \ U).card = (U \ V).card := by
    have e := card_sdiff_add_card_inter V U
    rw [inter_comm] at e
    have := card_sdiff_add_card_inter U V
    omega
  have m := apart_gap h a half
    (disjoint_left.mpr (fun _ i j => (mem_sdiff.mp i).2 (mem_sdiff.mp j).1) :
       Disjoint (U \ V) (V \ U)) diff (by have := b.small;omega) (ge.trans b.high)
  have e : (fun w : A n => (tally Y U w.val-tally Y V w.val)^2) =
      (fun w : A n => (tally Y (U \ V) w.val-tally Y (V \ U) w.val)^2) :=
    funext fun w => congrArg (· ^ 2) (tally_remove Y U V w.val)
  rw [e]
  linarith only [lo,m]

abbrev hits (D U : Finset (Fin n)) (σ : Sym n) := tally (fun _ => D) U σ

def wins (D E U V : Finset (Fin n)) (σ : Sym n) :=
  hits E V σ < hits D U σ ∨ hits E U σ < hits D V σ

lemma clip (sub : D ⊆ E) (U V : Finset (Fin n)) (σ : Sym n) (M : ℝ) (p : 0 ≤ M) :
    M*(hits D U σ-hits D V σ)^2 ≤
      hits D U σ^3+hits D V σ^3 + M^3*bit (wins D E U V σ) +
      M^2*((hits E U σ-hits D U σ)+(hits E V σ-hits D V σ)) := by
  have mono (W : Finset (Fin n)) : hits D W σ ≤ hits E W σ :=
    sum_le_sum fun _ _ => bit_mono (fun a => sub a)
  have c := mono U
  have d := mono V
  rcases le_total (hits D V σ) (hits D U σ) with b|b
  · have t := one_side (tally_nn ..) b d p (E:=wins D E U V σ) Or.inl
    linarith only [t,pow_nonneg (tally_nn (fun _ => D) V σ) 3,
      mul_nonneg (sq_nonneg M) (sub_nonneg.mpr c)]
  have t := one_side (tally_nn ..) b c p (E:=wins D E U V σ) Or.inr
  linarith only [t,pow_nonneg (tally_nn (fun _ => D) U σ) 3,
    mul_nonneg (sq_nonneg M) (sub_nonneg.mpr d)]

lemma recover {z e p : ℝ} (low : Q⁻¹ ≤ z) (u : e*Q^3 ≤ 1/10000)
    (w : Q^3*(1/8*z) ≤ 48*Q^2*z + (Q^3)^3*p + (Q^3)^2*(16*e*z)) : gain ≤ p := by
  have a := Q_pos
  have b := Q_large
  have v := (inv_le_iff_one_le_mul₀ a).mp low
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ Q^2*z from
    mul_nonneg (sq_nonneg Q) ((inv_pos.mpr a).le.trans low))
  have d := mul_le_mul_of_nonneg_right u
    (show 0 ≤ Q^3*z from mul_nonneg (pow_nonneg a.le _) ((inv_pos.mpr a).le.trans low))
  have r : (Q^3)^3*gain = Q := by
    unfold gain
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < (Q^3)^3 by positivity)
  rw [r]
  linarith only [w,c,d,mul_le_mul_of_nonneg_left v (sq_nonneg Q),
    mul_le_mul_of_nonneg_left b a.le,a]

lemma chance (h : Sample μ (δ n) 3) (a : Target μ ∅ (fun _ => D) d)
    (u : Target μ ∅ (fun _ => E) d) (sub : D ⊆ E) (half : 100*d ≤ 51*n)
    (eq : V.card = U.card) (b : Balanced U d) (sep : U.card ≤ 4*(U \ V).card) :
    gain ≤ μ.prob (fun w => wins D E U V w.val) := by
  have ev : expected V d = expected U d := by rw [expected,expected,eq]
  have bv : Balanced V d := ⟨by rw [eq];exact b.small,by rw [ev];exact b.low,by rw [ev];exact b.high⟩
  have p := pow_pos Q_pos 3
  have e := μ.mono fun w _ => clip sub U V w.val (Q^3) p.le
  rw [μ.scale,μ.mean_add,μ.mean_add,μ.mean_add,μ.scale,μ.scale,μ.mean_add,
    μ.mean_sub,μ.mean_sub] at e
  have c := (mul_le_mul_of_nonneg_left (full_gap h a half eq b sep) p.le).trans e
  apply recover b.low (error_Q h.tall (by decide))
  apply c.trans
  unfold hits Law.prob
  apply add_le_add
  · apply add_le_add_left
    have r := a.moment h (by simp) bv (by simp)
    rw [ev] at r
    linarith only [r,a.moment h (by simp) b (by simp)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have i (W : Finset (Fin n)) := a.mean_lo h (by simp : ∀ j ∈ W, j ∉ (∅ : Finset (Fin n)))
  have j (W : Finset (Fin n)) := u.mean_hi h (by simp : ∀ j ∈ W, j ∉ (∅ : Finset (Fin n)))
  have l := i V
  have r := j V
  rw [ev] at l r
  linarith only [l,r,i U,j U]

end Diameter250.Initial.UnitTri
end

/-!
# One choice of pins for all tasks

Each trial pins the two prefix letters and the source of a fixed row,
after undoing the random relabelling. Some tasks use only the prefix.
A task records a bound on the size of its set and a lower bound on the
size of the part missing from its image.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

structure Data (S : Finset (A n)) where
  P : Finset (Fin n)
  G : Arcs n
  H : Arcs n
  d : ℕ
  B : Finset (A n)
  μ : Babai.Law B
  graph : Diagram P G H d
  pins : P.card = 2
  edges : (1-2*fine n)*n*d ≤ (G.card:ℝ)
  acts : Shifts S (cost S) B P G H
  sample : Sample μ (fine n) 3
  o : Fin n
  full : (1-4*fine n)*d ≤ (#(row G o):ℝ)

def State (S : Finset (A n)) (s e : ℝ) (T : Finset (Fin n)) (x y : Fin n) :=
  Live S T x y → ∃ U V, Linked S T x y U V ∧
    (U.card:ℝ) ≤ (1+e)*s ∧ (1-e)*s ≤ (#(U \ V):ℝ)

lemma State.begin (S : Finset (A n)) (h : x ≠ y) : State S 1 0 ∅ x y := by
  intro _
  exact ⟨_,_,Linked.single S x y,by simp,by simp; exact ⟨x,by simp [h]⟩⟩

lemma State.extend (q : State S s e T x y) (h : T ⊆ Z) : State S s e Z x y := by
  intro a
  obtain ⟨U,V,f,t,l⟩ := q (a.fewer h)
  exact ⟨U,V,f.extend h,t,l⟩

namespace Data
variable (c : Data S)

def add (T : Finset (Fin n)) (v : A n) :=
  T ∪ (insert c.o c.P).image v.val.symm

def D := row c.G c.o
def E := row c.H c.o

lemma sub : c.D ⊆ c.E := fun _ t => row_iff.mpr (c.graph.sub (row_iff.mp t))

include c in
lemma tall : Tall n := c.graph.tall
lemma pos : 1 ≤ (c.d:ℝ) := Nat.one_le_cast.mpr c.graph.pos

lemma extends_set (T : Finset (Fin n)) (v : A n) : T ⊆ c.add T v := subset_union_left

lemma price (T : Finset (Fin n)) (v : A n) : (c.add T v).card ≤ T.card+3 :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans
    ((card_insert_le _ _).trans (by rw [c.pins]))) _)

lemma pinned (a : Pins g (c.add T v)) : Pins g (c.P.image v.val.symm) :=
  fun _ hi => a _ (mem_union_right _ (image_subset_image (subset_insert c.o c.P) hi))

lemma move (hv : v ∈ c.B) (hg : g ∈ ball S (cost S)) (pin : Pins g (c.add T v))
    (i : Fin n) (hi : v.val i ∈ c.D) : v.val (g.val i) ∈ c.E := by
  have a : (v.val (v.val.symm c.o),v.val i) ∈ c.G := by
    rw [Equiv.apply_symm_apply]
    exact row_iff.mp hi
  have b := c.acts hv hg (c.pinned pin) a
  rw [pin _ (mem_union_right _ (mem_image_of_mem _ (mem_insert_self c.o c.P))),
    Equiv.apply_symm_apply] at b
  exact row_iff.mpr b

lemma aim_low : Target c.μ ∅ (fun _ => c.D) c.d (fine n) :=
  ⟨by simp,fun _ _ _ => rfl,fun _ => c.graph.outG.out c.o,by simp,
    by rw [c.μ.const]; exact c.full⟩

lemma aim_high : Target c.μ ∅ (fun _ => c.E) c.d (fine n) :=
  ⟨by simp,fun _ _ _ => rfl,fun _ => c.graph.bounded.out c.o,by simp,
    by simpa only [c.μ.const] using c.full.trans (Nat.cast_le.mpr (card_le_card c.sub))⟩

lemma time : 2*anchor S ≤ cost S := by
  have hp := anchor_nonneg S
  exact le_add_of_nonneg_right (by positivity)

lemma compare (hv : v ∈ c.B) (hg : g ∈ ball S (2*anchor S))
    (pin : Pins g (c.add T v)) (eq : U.image g.val = V) :
    hits c.D U v.val ≤ hits c.E V v.val := by
  rw [←eq]
  unfold hits tally
  rw [sum_image g.val.injective.injOn]
  exact sum_le_sum fun i _ => bit_mono (c.move hv (ball_mono time hg) pin i)

lemma end_pair (hv : v ∈ c.B) (q : Linked S T x y U V)
    (m : wins c.D c.E U V v.val) : ¬Live S (c.add T v) x y := by
  rintro ⟨g,hg⟩
  have eq := q.sends (hg.fewer (c.extends_set T v))
  rcases m with l|l
  · exact l.not_ge (c.compare hv hg.1 hg.2.1 eq)
  apply l.not_ge
  refine c.compare hv (mem_ball_inv hg.1) (Pair.pin_inverse hg.2.1) ?_
  rw [←eq,image_image]
  simp

lemma likely_end (q : Linked S T x y U V) (eq : V.card = U.card)
    (b : Balanced U c.d) (sep : U.card ≤ 4*(U \ V).card) :
    gain ≤ c.μ.prob (fun w => ¬Live S (c.add T w) x y) := by
  have lo := fixed_target c.μ (c.graph.outG.out c.o)
    (show (1-4*δ n)*c.d ≤ (c.D.card:ℝ) by
      unfold D
      linarith only [c.full,mul_le_mul_of_nonneg_right (finer c.tall)
        (Nat.cast_nonneg (α:=ℝ) c.d)])
  have hi := fixed_target c.μ (c.graph.bounded.out c.o)
    (lo.large.trans (by rw [c.μ.const]; exact Nat.cast_le.mpr (card_le_card c.sub)))
  apply (chance c.sample.coarse lo hi c.sub c.graph.half eq b sep).trans
  exact c.μ.prob_mono fun _ hv m => c.end_pair hv q m

end Data

end Diameter250.Initial.UnitTri
end

/-!
# A single deficit controls the separation after growth

Grow U by taking all in-neighbours, optionally retaining U. The same
operation on U ∪ V covers all possibilities. Subtract the trivial upper
bound on the part coming from V. Only the first two moments of a row
count are needed, so at most three letters are queried.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

lemma often (μ : Babai.Law B) {f : A n → ℝ} (p : 0 < a)
    (z : ∀ v ∈ B, 0 ≤ f v) (u : 2*μ.mean f ≤ a) :
    gain ≤ μ.prob (fun v => f v ≤ a) := by
  have l := μ.markov (P:=fun v => ¬ f v ≤ a) z
    (fun _ _ h => (lt_of_not_ge h).le)
  rw [μ.complement] at l
  have lo : gain ≤ 1/2 := by
    unfold gain
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ Q^8 by
        apply le_trans _ (pow_le_pow_right₀ Q_one (by decide : (1:ℕ) ≤ 8))
        rw [pow_one]
        linarith only [Q_large])).trans (by norm_num)
  exact lo.trans (le_of_mul_le_mul_left (by linarith only [u,l]) p)

def amount (keep : Bool) (d : ℕ) : ℝ := if keep then (d:ℝ)+1 else d

lemma amount_ge (keep : Bool) (d : ℕ) : (d:ℝ) ≤ amount keep d := by
  cases keep <;> simp [amount]

def spread (keep : Bool) (G : Arcs n) (W : Finset (Fin n)) (σ : Sym n) :=
  if keep then W ∪ before G W σ else before G W σ

lemma spread_cap (keep : Bool) (b : Bounded H d) (W : Finset (Fin n)) (σ : Sym n) :
    ((spread keep H W σ).card:ℝ) ≤ W.card*amount keep d := by
  cases keep
  · simpa only [spread,amount,Bool.false_eq_true,ite_false,Nat.cast_mul] using
      Nat.cast_le (α:=ℝ) |>.mpr (before_cap b W σ)
  have u := (card_union_le W (before H W σ)).trans (Nat.add_le_add_left (before_cap b W σ) _)
  simp only [spread,amount,ite_true,mul_add,mul_one,add_comm ((W.card:ℝ)*d)]
  exact_mod_cast u

lemma united (sub : G ⊆ H) (keep : Bool) (U V : Finset (Fin n)) (σ : Sym n) :
    spread keep G (U ∪ V) σ ⊆ spread keep G U σ ∪ spread keep H V σ := by
  have q : before G (U ∪ V) σ ⊆ before G U σ ∪ before H V σ := by
    intro i hi
    obtain ⟨j,hj,m⟩ := before_iff.mp hi
    rcases mem_union.mp hj with h|h
    · exact mem_union_left _ (before_iff.mpr ⟨j,h,m⟩)
    exact mem_union_right _ (before_iff.mpr ⟨j,h,sub m⟩)
  cases keep
  · exact q
  intro i hi
  change i ∈ (U ∪ before G U σ) ∪ (V ∪ before H V σ)
  change i ∈ (U ∪ V) ∪ before G (U ∪ V) σ at hi
  rcases mem_union.mp hi with e|e
  · simp only [mem_union] at e ⊢
    tauto
  have a := q e
  simp only [mem_union] at a ⊢
  tauto

namespace Data
variable (c : Data S)

lemma new_size (W : Finset (Fin n)) :
    (1-5*fine n-5*expected W c.d)*(expected W c.d*n) ≤
      c.μ.mean (fun v => (#(before c.G W v.val \ W):ℝ)) := by
  have e := sum_le_sum (s:=Wᶜ) fun _ hx => (c.graph.outG.aim c.sample c.edges _).chance_before c.sample (mem_compl.mp hx)
  simp only [sdiff_count,c.μ.linear_sum Wᶜ (fun x v => bit (x ∈ before c.G W v.val))]
  apply le_trans _ e
  rw [sum_const,nsmul_eq_mul]
  have eq : ((Wᶜ).card:ℝ) = n-(W.card:ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast (by rw [add_comm,card_add_card_compl,Fintype.card_fin] :
      Wᶜ.card + W.card = n)
  rw [eq]
  have z := expected_nn W c.d
  have w : (W.card:ℝ) ≤ expected W c.d*n := by
    rw [expected_total c.tall]
    exact le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr c.graph.pos)
  linarith only [mul_le_mul_of_nonneg_right w z,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.card) (sq_nonneg (expected W c.d)),
    mul_nonneg c.sample.bounds.1.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.card) z)]

def loss (keep : Bool) (W : Finset (Fin n)) (v : A n) :=
  (W.card:ℝ)*amount keep c.d - (spread keep c.G W v.val).card

lemma loss_mean (keep : Bool) (W : Finset (Fin n)) :
    c.μ.mean (c.loss keep W) ≤ (5*fine n+5*expected W c.d)*((W.card:ℝ)*c.d) := by
  have m (v : A n) (_ : v ∈ c.B) :
      c.loss keep W v ≤ (W.card:ℝ)*c.d - (#(before c.G W v.val \ W):ℝ) := by
    cases keep
    · exact sub_le_sub_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) _
    have a : (#(W ∪ before c.G W v.val):ℝ) =
        W.card + (#(before c.G W v.val \ W):ℝ) := by
      have e := card_sdiff_add_card_inter (before c.G W v.val) W
      have t := card_union_add_card_inter W (before c.G W v.val)
      rw [inter_comm] at e
      exact_mod_cast (show #(W ∪ before c.G W v.val) =
        W.card + #(before c.G W v.val \ W) by omega)
    simp only [loss,amount,spread,ite_true,a]
    linarith only
  have u := c.μ.mono m
  rw [c.μ.mean_sub,c.μ.const] at u
  have t := c.new_size W
  rw [expected_total c.tall] at t
  linarith only [u,t]

lemma low_loss (keep : Bool) (hs : 0 < s) (thin : (W.card:ℝ) ≤ 4*s)
    (price : 40*fine n+160*(s*((c.d:ℝ)/n)) ≤ a) :
    gain ≤ c.μ.prob (fun v => c.loss keep W v ≤ a*(s*amount keep c.d)) := by
  have p := c.sample.bounds.1
  have q := c.pos
  have z := amount_ge keep c.d
  have t : 0 < a := lt_of_lt_of_le (by positivity) price
  have b : 0 < amount keep c.d := by linarith only [q,z]
  apply often c.μ (by positivity) (fun v _ => sub_nonneg.mpr (spread_cap keep c.graph.outG W v.val))
  apply (mul_le_mul_of_nonneg_left (c.loss_mean keep W) (by norm_num : (0:ℝ) ≤ 2)).trans
  have u : expected W c.d ≤ 4*s*((c.d:ℝ)/n) :=
    mul_le_mul_of_nonneg_right thin (by positivity)
  have h := mul_le_mul (add_le_add_right
    (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 5)) (5*fine n))
    (mul_le_mul thin z (Nat.cast_nonneg _) (by positivity)) (by positivity)
    (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right price (show 0 ≤ s*amount keep c.d by positivity)]

end Data

end Diameter250.Initial.UnitTri
end

/-!
# Growth with a common trial

All candidate images are allowed to change after the new pins are imposed.
The lower set grows by taking neighbours and closing under short words
fixing its anchor.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

abbrev Condition (n : ℕ) := Finset (Fin n) → Fin n → Fin n → Prop

def Done (S : Finset (A n)) : Condition n := fun T x y => ¬ Live S T x y

def Lasts (P : Condition n) := ∀ {T Z : Finset (Fin n)} {x y}, T ⊆ Z → P T x y → P Z x y

lemma State.lasts (S : Finset (A n)) (s e : ℝ) : Lasts (State S s e) :=
  fun h p => State.extend p h

lemma Done.lasts (S : Finset (A n)) : Lasts (Done S) :=
  fun h p a => p (a.fewer h)

lemma always (μ : Babai.Law B) {L : A n → Prop} (p : ∀ v ∈ B, L v) :
    gain ≤ μ.prob L := by
  exact gain_le.trans (μ.lower _ _ fun v hv => (bit_yes (p v hv)).symm.le)

lemma diff_lower {R F I : Finset (Fin n)} (h : I ⊆ R ∪ F) (q : V ⊆ F) :
    (I.card:ℝ) ≤ (#(R \ V):ℝ) + F.card := by
  have t : R ∪ F ⊆ (R \ V) ∪ F := by
    intro i hi
    rcases mem_union.mp hi with l|l
    · by_cases m : i ∈ V
      · exact mem_union_right _ (q m)
      exact mem_union_left _ (mem_sdiff.mpr ⟨l,m⟩)
    exact mem_union_right _ l
  exact_mod_cast (card_le_card (h.trans t)).trans (card_union_le _ _)

lemma union_size (U V : Finset (Fin n)) :
    (#(U ∪ V):ℝ) = (#(U \ V):ℝ) + V.card := by
  have e := card_sdiff_add_card_inter U V
  have t := card_union_add_card_inter U V
  exact_mod_cast (show #(U ∪ V) = #(U \ V) + V.card by omega)

namespace Data
variable (c : Data S)

def Step (P Q : Condition n) :=
  ∀ {T x y}, P T x y → gain ≤ c.μ.prob (fun v => Q (c.add T v) x y)

lemma carry (hv : v ∈ c.B) (hg : g ∈ ball S (cost S)) (pin : Pins g (c.add T v))
    (keep : Bool) :
    ∀ i ∈ spread keep c.G U v.val, g.val i ∈ spread keep c.H (U.image g.val) v.val := by
  have q (i : Fin n) (hi : i ∈ before c.G U v.val) :
      g.val i ∈ before c.H (U.image g.val) v.val := by
    obtain ⟨j,hj,e⟩ := before_iff.mp hi
    exact before_iff.mpr ⟨_,mem_image_of_mem _ hj,c.acts hv hg (c.pinned pin) e⟩
  cases keep
  · exact q
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact mem_union_left _ (mem_image_of_mem _ h)
  exact mem_union_right _ (q _ h)

lemma up_once (keep : Bool) (hs : 0 < s) (ha : 0 ≤ a) (q : Linked S T x y U V)
    (top : (U.card:ℝ) ≤ (1+e)*s) (low : (1-e)*s ≤ (#(U \ V):ℝ))
    (hv : v ∈ c.B) (u : c.loss keep (U ∪ V) v ≤ a*(s*amount keep c.d)) :
    State S (s*amount keep c.d) (e+a) (c.add T v) x y := by
  intro alive
  obtain ⟨R,J,m,l,b,p⟩ := (q.extend (c.extends_set T v)).follow alive
    (spread keep c.G U v.val) (fun W => spread keep c.H W v.val)
    (fun _ hg pin => c.carry hv hg pin keep)
  have k := (Nat.cast_nonneg (α:=ℝ) c.d).trans (amount_ge keep c.d)
  refine ⟨R,J,m,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_le_card b)).trans
    apply (spread_cap keep c.graph.bounded U v.val).trans
    linarith only [mul_le_mul_of_nonneg_right top k,
      mul_nonneg ha (mul_nonneg hs.le k)]
  have z := diff_lower ((united c.graph.sub keep U V v.val).trans
    (union_subset_union l (Subset.refl _))) p
  unfold loss at u
  rw [union_size] at u
  linarith only [u,z,spread_cap keep c.graph.bounded V v.val,mul_le_mul_of_nonneg_right low k]

lemma up (keep : Bool) (hs : 0 < s) (small : e ≤ 1)
    (price : 40*fine n+160*(s*((c.d:ℝ)/n)) ≤ a) :
    c.Step (State S s e) (State S (s*amount keep c.d) (e+a)) := by
  intro T x y p
  by_cases o : Live S T x y
  · obtain ⟨U,V,q,top,lo⟩ := p o
    have b := q.size o
    have t : (#(U ∪ V):ℝ) ≤ 4*s := by
      apply (Nat.cast_le.mpr (card_union_le _ _)).trans
      rw [b,Nat.cast_add]
      linarith only [top,mul_le_mul_of_nonneg_right small hs.le]
    have a0 : 0 ≤ a := by have := c.sample.bounds.1; exact (by positivity : 0 ≤ 40*fine n+160*(s*((c.d:ℝ)/n))).trans price
    apply (c.low_loss keep hs t price).trans
    exact c.μ.prob_mono fun _ hv u => c.up_once keep hs a0 q top lo hv u
  exact always c.μ fun w _ h => (o (h.fewer (c.extends_set T w))).elim

end Data

end Diameter250.Initial.UnitTri
end

/-!
# Intersections with a fixed row

Keep the part of U in the row after relabelling and close it as before.
For the lower estimate it suffices to count the part of U outside V.
For the upper estimate use the slightly larger row on all of U.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

lemma noise (hn : Tall n) (p : 0 ≤ z) (b : r^2 ≤ 16*z+272*fine n*z^2) :
    |r| ≤ 4*√z+17*((log (n:ℝ))⁻¹*z) := by
  have l := hn.plus
  have m : 0 ≤ 4*√z+17*((log (n:ℝ))⁻¹*z) := by positivity
  apply le_of_sq_le_sq _ m
  rw [sq_abs]
  apply b.trans
  rw [fine,←inv_pow]
  linarith only [sq_sqrt p, mul_nonneg (sqrt_nonneg z)
    (mul_nonneg (inv_nonneg.mpr l.le) p),sq_nonneg ((log (n:ℝ))⁻¹*z)]

namespace Data
variable (c : Data S)

def dev (W D : Finset (Fin n)) (v : A n) :=
  (((cut W D v.val).card:ℝ) - expected W c.d)^2

lemma fluctuation (_p : 0 ≤ z) (W : Finset (Fin n)) (q : expected W c.d ≤ 2*z)
    (h : Target c.μ ∅ (fun _ => D) c.d (fine n)) :
    c.μ.mean (c.dev W D) ≤ 4*z + 68*fine n*z^2 := by
  unfold dev
  simp only [cut_size]
  apply (h.variance c.sample (by simp : ∀ i ∈ W, i ∉ (∅ : Finset (Fin n)))).trans
  linarith only [q,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (expected_nn W c.d) q 2)
    c.sample.bounds.1.le]

lemma inside (hv : v ∈ c.B) (hg : g ∈ ball S (cost S)) (pin : Pins g (c.add T v)) :
    ∀ i ∈ cut U c.D v.val, g.val i ∈ cut (U.image g.val) c.E v.val := by
  intro i hi
  obtain ⟨h,m⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_image_of_mem _ h,c.move hv hg pin i m⟩

lemma down_once (q : Linked S T x y U V)
    (top : (U.card:ℝ) ≤ (1+e)*s) (low : (1-e)*s ≤ (#(U \ V):ℝ))
    (scale : z = s*((c.d:ℝ)/n)) (hz : 0 ≤ z)
    (fee : 4*√z+17*((log (n:ℝ))⁻¹*z) ≤ a*z)
    (hv : v ∈ c.B) (bound : c.dev (U \ V) c.D v + c.dev U c.E v ≤ 16*z + 272*fine n*z^2) :
    State S z (e+a) (c.add T v) x y := by
  intro alive
  obtain ⟨R,J,m,l,b,p⟩ := (q.extend (c.extends_set T v)).follow alive
    (cut U c.D v.val) (fun W => cut W c.E v.val)
    (fun _ hg pin => c.inside hv hg pin)
  have sub : cut (U \ V) c.D v.val ⊆ R \ J := by
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    obtain ⟨iU,iV⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨l (mem_filter.mpr ⟨iU,h'⟩),fun t => iV (mem_filter.mp (p t)).1⟩
  unfold dev at bound
  have r : 0 ≤ (c.d:ℝ)/n := by positivity
  refine ⟨R,J,m,?_,?_⟩
  · have d := (abs_le.mp ((noise c.tall hz ((le_add_of_nonneg_left (sq_nonneg _)).trans
      bound)).trans fee)).2
    have u : expected U c.d ≤ (1+e)*z := by
      rw [scale,←mul_assoc]
      exact mul_le_mul_of_nonneg_right top r
    linarith only [d,u,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card b)]
  have d := (abs_le.mp ((noise c.tall hz ((le_add_of_nonneg_right (sq_nonneg _)).trans
    bound)).trans fee)).1
  have u : (1-e)*z ≤ expected (U \ V) c.d := by
    rw [scale,←mul_assoc]
    exact mul_le_mul_of_nonneg_right low r
  linarith only [d,u,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)]

lemma down (hs : 0 < s) (small : e ≤ 1) (scale : z = s*((c.d:ℝ)/n))
    (fee : 4*√z+17*((log (n:ℝ))⁻¹*z) ≤ a*z) :
    c.Step (State S s e) (State S z (e+a)) := by
  intro T x y p
  by_cases o : Live S T x y
  · obtain ⟨U,V,q,top,lo⟩ := p o
    have hp := c.tall.pos
    have dp := zero_lt_one.trans_le c.pos
    have hz : 0 < z := by rw [scale]; positivity
    have b : expected U c.d ≤ 2*z := by
      rw [scale,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [top,mul_le_mul_of_nonneg_right small hs.le]) (by positivity)
    have t : expected (U \ V) c.d ≤ 2*z :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
        (by positivity) : expected (U \ V) c.d ≤ expected U c.d) b
    have f := c.sample.bounds.1
    have r := often c.μ (f:=fun v => c.dev (U \ V) c.D v + c.dev U c.E v)
      (show 0 < 16*z + 272*fine n*z^2 by positivity)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (by rw [c.μ.mean_add]
          linarith only [c.fluctuation hz.le _ t c.aim_low,c.fluctuation hz.le _ b c.aim_high])
    exact r.trans (c.μ.prob_mono fun _ hv u => c.down_once q top lo scale hz.le fee hv u)
  exact always c.μ fun w _ h => (o (h.fewer (c.extends_set T w))).elim

end Data

end Diameter250.Initial.UnitTri
end

/-!
# Shared trials at different stages

For each ordered pair there is a task with k stages. It can skip a
trial, and when it advances its weight at least halves. Finished tasks
have weight zero. One common sequence of O(k + log n) trials suffices,
even though the pairs can be at completely different stages.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

namespace Data

variable {c : Data S} {P₁ P₂ : Condition n} {f : ℕ → Condition n} {i : ℕ}

structure Tasks (c : Data S) (k : ℕ) (f : ℕ → Condition n) : Prop where
  begin : ∀ x y, x ≠ y → f 0 ∅ x y
  stays : ∀ i ≤ k, Lasts (f i)
  works : ∀ i < k, c.Step (f i) (f (i+1))

def Path (c : Data S) (k : ℕ) (P : Condition n) := ∃ f, Tasks c k f ∧ f k = P

lemma start (c : Data S) : c.Path 0 (State S 1 0) :=
  ⟨fun _ => State S 1 0,⟨fun _ _ h => State.begin S h,fun _ _ => State.lasts S 1 0,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩,rfl⟩

lemma Path.more (q : c.Path k P₁) (step : c.Step P₁ P₂) (last : Lasts P₂) :
    c.Path (k+1) P₂ := by
  obtain ⟨f,a,rfl⟩ := q
  let g := fun i => if i ≤ k then f i else P₂
  refine ⟨g,⟨?_,?_,?_⟩,by simp [g]⟩
  · simpa only [g,Nat.zero_le,ite_true] using a.begin
  · intro i _
    by_cases h : i ≤ k
    · simpa only [g,ite_eq_left h] using a.stays i h
    simpa only [g,ite_eq_right h] using last
  intro i hi
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|rfl
  · simp only [g,ite_eq_left h.le,ite_eq_left (show i+1 ≤ k by omega)]
    exact a.works i h
  simp only [g,le_refl,ite_true,ite_eq_right (by omega : ¬ i+1 ≤ i)]
  exact step

def weight (k i : ℕ) : ℝ := if i < k then 2^(k-i) else 0

lemma weight_nn (k i : ℕ) : 0 ≤ weight k i := by
  unfold weight
  split <;> positivity

lemma weight_low (h : i < k) : 1 ≤ weight k i := by
  rw [weight,ite_eq_left h]
  exact one_le_pow₀ (by norm_num)

lemma halved (h : i < k) : weight k (i+1) ≤ weight k i / 2 := by
  rw [weight,weight,ite_eq_left h]
  split
  · rw [show k-i=k-(i+1)+1 by omega,pow_succ]
    exact le_of_eq (by ring)
  positivity

open Classical in
def advance (c : Data S) (k : ℕ) (f : ℕ → Condition n)
    (T : Finset (Fin n)) (x y : Fin n) (i : ℕ) (v : A n) :=
  if i < k ∧ f (i+1) (c.add T v) x y then i+1 else i

def Works (k : ℕ) (f : ℕ → Condition n) (T : Finset (Fin n)) (x y : Fin n) (i : ℕ) :=
  i ≤ k ∧ (i < k → x ≠ y) ∧ (x ≠ y → f i T x y)

lemma Tasks.advance (q : Tasks c k f) (h : Works k f T x y i) (v : A n) :
    Works k f (c.add T v) x y (c.advance k f T x y i v) := by
  unfold Data.advance
  split
  · rename_i a
    exact ⟨a.1,fun _ => h.2.1 a.1,fun _ => a.2⟩
  exact ⟨h.1,h.2.1,fun p => q.stays i h.1 (c.extends_set _ _) (h.2.2 p)⟩

lemma Tasks.mean (q : Tasks c k f) (h : Works k f T x y i) :
    c.μ.mean (fun v => weight k (c.advance k f T x y i v)) ≤
      (1-gain/2)*weight k i := by
  by_cases t : i < k
  · let E (v : A n) := f (i+1) (c.add T v) x y
    have b : gain ≤ c.μ.prob E := q.works i t (h.2.2 (h.2.1 t))
    have z (v : A n) (_ : v ∈ c.B) :
        weight k (c.advance k f T x y i v) ≤ weight k i - (weight k i/2)*bit (E v) := by
      by_cases m : E v
      · rw [Data.advance,ite_eq_left ⟨t,m⟩,bit_yes m,mul_one]
        linarith only [halved t]
      rw [Data.advance,ite_eq_right (fun l => m l.2),bit_no m,mul_zero,sub_zero]
    apply (c.μ.mono z).trans
    rw [c.μ.mean_sub,c.μ.const,c.μ.scale]
    unfold Law.prob at b
    linarith only [mul_le_mul_of_nonneg_left b (weight_nn k i)]
  simp [Data.advance,weight,t,c.μ.const]

end Data

end Diameter250.Initial.UnitTri
end

/-!
# A common set of pins

Sum the weights over all pairs. At every round at least one relabelling
decreases their sum by the predicted factor. When the sum drops below
one every pair must be finished.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

namespace Data
variable {c : Data S} {f : ℕ → Condition n}

def total (k : ℕ) (u : Fin n × Fin n → ℕ) := ∑ p, weight k (u p)

lemma decay : 0 ≤ 1-gain/2 := by linarith only [gain_le]

lemma Tasks.many (q : Tasks c k f) (r : ℕ) :
    ∃ (T : Finset (Fin n)) (u : Fin n × Fin n → ℕ), T.card ≤ 3*r ∧
    (∀ p : Fin n × Fin n, Works k f T p.1 p.2 (u p)) ∧
    total k u ≤ (1-gain/2)^r*((n:ℝ)^2*2^k) := by
  induction r with
  | zero =>
    let u (p : Fin n × Fin n) := if p.1 = p.2 then k else 0
    refine ⟨∅,u,by simp,?_,?_⟩
    · intro p
      by_cases t : p.1 = p.2
      · simp [u,t,Works]
      rw [show u p = 0 by simp [u,t]]
      exact ⟨Nat.zero_le _,fun _ => t,q.begin _ _⟩
    have h (p : Fin n × Fin n) (_ : p ∈ univ) : weight k (u p) ≤ 2^k := by
      unfold weight
      split
      · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      positivity
    apply (sum_le_sum h).trans
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul,sq,pow_zero,one_mul]
  | succ r ih =>
    obtain ⟨T,u,cap,ok,e⟩ := ih
    let w (v : A n) (p : Fin n × Fin n) := c.advance k f T p.1 p.2 (u p) v
    obtain ⟨v,_,t⟩ := minimum c.μ (fun v => total k (w v))
    refine ⟨c.add T v,w v,by have := c.price T v;omega,fun p => q.advance (ok p) v,?_⟩
    apply t.trans
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left e decay)
    unfold total
    rw [c.μ.linear_sum univ (fun p v => weight k (w v p)),mul_sum]
    exact sum_le_sum fun p _ => q.mean (ok p)

lemma enough (hn : Tall n) (small : (k:ℝ) ≤ 10*log (n:ℝ)) :
    (1-gain/2)^(20*draws n)*((n:ℝ)^2*2^k) < 1 := by
  have b : 3*log (n:ℝ) ≤ (draws n:ℝ)*gain := (div_le_iff₀ gain_pos).mp (Nat.le_ceil _)
  have h := hn.pos
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ decay (by linarith only [Real.add_one_le_exp (-(gain/2))] :
      1-gain/2 ≤ exp (-(gain/2))) _) (by positivity))
  rw [←Real.exp_nat_mul,←Real.log_lt_log_iff (by positivity) zero_lt_one,
    log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_one]
  push_cast
  linarith only [small,b,hn.plus,mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_two_lt_d9] : log 2 ≤ 1) (Nat.cast_nonneg (α:=ℝ) k)]

lemma cheap (hn : Tall n) (cap : T.card ≤ 3*(20*draws n)) :
    (T.card:ℝ) < log (n:ℝ)^(151/100:ℝ) := by
  have p := hn.plus
  have u := Q_pos
  have t : (T.card:ℝ) ≤ 240*Q^8*log (n:ℝ) := by
    have c := Nat.cast_le (α:=ℝ) |>.mpr cap
    push_cast at c
    linarith only [c,draws_price hn]
  apply lt_of_le_of_lt t
  rw [←Real.log_lt_log_iff (by positivity) (by positivity),log_rpow p,
      log_mul (by positivity) p.ne',log_mul (by positivity) (by positivity),log_pow,Q,log_exp]
  push_cast
  linarith only [hn.deep,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 240)]

theorem Path.rules_out (q : c.Path k (Done S)) (small : (k:ℝ) ≤ 10*log (n:ℝ))
    (esc : Escape S) : False := by
  obtain ⟨f,a,b⟩ := q
  obtain ⟨T,u,cap,good,m⟩ := a.many (20*draws n)
  obtain ⟨g,hg,pin,far⟩ := esc T (cheap c.tall cap)
  obtain ⟨x,_,_,ne⟩ := outside (W:=∅) far (by simp)
  let p := (x,g.val x)
  have w := good p
  have h : weight k (u p) < 1 :=
    (single_le_sum (f:=fun t => weight k (u t)) (fun _ _ => weight_nn ..)
      (mem_univ p)).trans_lt (m.trans_lt (enough c.tall small))
  have e : u p = k := le_antisymm w.1 (le_of_not_gt fun l => h.not_ge (weight_low l))
  have y := w.2.2 ne
  rw [e,b] at y
  exact y ⟨g,hg,pin,rfl⟩

end Data

end Diameter250.Initial.UnitTri
end

/-!
# Reaching a scale with a useful row count

A set of size between s/2 and 2s and a difference of size at least s/2
suffice, provided that sd/n lies in a fixed compact subinterval of the
positive real axis.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

open Build
lemma slack : 2*exp 90 ≤ Q := by
  rw [Q,←log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num)
    (exp_pos _).ne',log_exp,log_exp]
  linarith only [Real.log_two_lt_d9]

lemma slack_low : 2*Q⁻¹ ≤ exp (-90) := by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ Q_pos,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  exact slack

lemma fee_base (hn : Tall n) : 40*fine n ≤ (log (n:ℝ))⁻¹ := by
  have p := hn.plus
  rw [fine,←div_eq_mul_inv,div_le_iff₀ (by positivity),sq,←mul_assoc,inv_mul_cancel₀ p.ne',one_mul]
  linarith only [hn.L]

lemma far_end : exp (-40) ≤ 1/10^6 :=
  (exp_le_exp.mpr (by norm_num : (-40:ℝ) ≤ (1-40)/2)).trans (dropoff_bound (by norm_num))

namespace Data
variable {c : Data S}

theorem Path.conclude (h : c.Path k (State S s e)) (esc : Escape S)
    (short : (k:ℝ) ≤ 5*log (n:ℝ)) (err : e ≤ 1/2)
    (p : 0 < s) (thin : 40*s ≤ n)
    (lo : exp (-90) ≤ s*((c.d:ℝ)/n)) (hi : s*((c.d:ℝ)/n) ≤ exp 90) : False := by
  have a : c.Step (State S s e) (Done S) := by
    intro T x y m
    by_cases f : Live S T x y
    · obtain ⟨U,V,l,q,w⟩ := m f
      have t : (U.card:ℝ) ≤ 2*s := by
        linarith only [q,mul_le_mul_of_nonneg_right err p.le,p]
      have low : s ≤ 2*(#(U \ V):ℝ) := by
        linarith only [w,mul_le_mul_of_nonneg_right err p.le]
      have b : s ≤ 2*(U.card:ℝ) :=
        low.trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by norm_num))
      apply c.likely_end l (l.size f) _
      · exact_mod_cast (show (U.card:ℝ) ≤ 4*(#(U \ V):ℝ) by linarith only [t,low])
      have d0 : 0 ≤ (c.d:ℝ)/n := by positivity
      refine ⟨?_,?_,?_⟩
      · exact_mod_cast (show 20*(U.card:ℝ) ≤ n by linarith only [t,thin])
      · unfold expected
        linarith only [slack_low,lo,mul_le_mul_of_nonneg_right b d0]
      unfold expected
      linarith only [hi,slack,mul_le_mul_of_nonneg_right t d0]
    exact always c.μ fun v _ r => f (r.fewer (c.extends_set T v))
  apply (h.more a (Done.lasts S)).rules_out _ esc
  rw [Nat.cast_succ]
  linarith only [short,c.tall.L]

lemma central (c : Data S) (esc : Escape S) (high : log (n:ℝ) ≤ log (c.d:ℝ)+80) :
    False := by
  have t := c.tall
  have q := zero_lt_one.trans_le c.pos
  apply c.start.conclude esc (by simp [t.plus.le]) (by norm_num) zero_lt_one
    (by linarith only [t.huge])
  · rw [one_mul,←Real.le_log_iff_exp_le (div_pos q t.pos),log_div q.ne' t.pos.ne']
    linarith only [high]
  rw [one_mul]
  have u := c.graph.half
  apply le_trans _ (one_le_exp (by norm_num : (0:ℝ) ≤ 90))
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (by omega : c.d ≤ n)) t.pos.le

end Data

end Diameter250.Initial.UnitTri
end

/-!
# Bounded degrees

Retain the old set when taking in-neighbours, so the nominal multiplier
is d+1 even in degree one. The errors involving sd/n telescope since
the increase of the nominal size is exactly sd.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

lemma small_fees (hn : Tall n) (h : (k:ℝ) ≤ 5*log (n:ℝ)) (p : 10000*s ≤ n)
    (u : e ≤ 40*k*fine n+160*(s/n)) : e ≤ 1/2 := by
  have b : s/(n:ℝ) ≤ 1/10000 := (div_le_iff₀ hn.pos).mpr (by linarith only [p])
  have a : 40*k*fine n ≤ 1/4 := by
    rw [fine,←div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hn.plus)]
    linarith only [h,mul_le_mul_of_nonneg_right hn.L hn.plus.le]
  linarith only [a,b,u]

namespace Data
variable (c : Data S)

theorem low (esc : Escape S) (l : log (c.d:ℝ) ≤ 80) : False := by
  have p := c.tall.pos
  have t := c.tall.plus
  have q := c.pos
  have dp := zero_lt_one.trans_le c.pos
  have h := Real.exp_le_exp.mpr l
  rw [Real.exp_log dp] at h
  have run (i : ℕ) (m : (i:ℝ) ≤ 5*log (n:ℝ)) : ∃ s e,
      c.Path i (State S s e) ∧ 0 < s ∧ (i:ℝ)/2 ≤ log s ∧
      10000*s ≤ n ∧ e ≤ 40*i*fine n+160*(s/n) := by
    induction i with
    | zero =>
      refine ⟨1,0,c.start,zero_lt_one,by simp,by linarith only [c.tall.huge],?_⟩
      simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add]
      positivity
    | succ i ih =>
      rw [Nat.cast_succ] at m
      have cap : (i:ℝ) ≤ 5*log (n:ℝ) := by linarith only [m]
      obtain ⟨s,e,r,z,logbound,thin,b⟩ := ih cap
      have err := small_fees c.tall cap thin b
      have stop : s*((c.d:ℝ)/n) < exp (-90) := by
        by_contra! enough
        apply r.conclude esc cap err z (by linarith only [thin,z]) enough
        rw [←mul_div_assoc,div_le_iff₀ p]
        have top : (c.d:ℝ) ≤ exp 90 := h.trans (Real.exp_le_exp.mpr (by norm_num))
        rw [mul_comm (exp 90)]
        exact
          mul_le_mul (show s ≤ n by linarith only [thin,z]) top dp.le p.le
      let a := 40*fine n+160*(s*((c.d:ℝ)/n))
      have u := r.more (c.up true z (by linarith only [err]) (le_refl a))
        (State.lasts _ _ _)
      change c.Path (i+1) (State S (s*((c.d:ℝ)+1)) (e+a)) at u
      refine ⟨_,_,u,by positivity,?_,?_,?_⟩
      · rw [Nat.cast_succ,log_mul z.ne' (by positivity)]
        have lo := log_le_log (by norm_num) (show (2:ℝ) ≤ c.d+1 by linarith only [q])
        linarith only [logbound,lo,Real.log_two_gt_d9]
      · have w := stop.le.trans ((exp_le_exp.mpr (by norm_num :
          (-90:ℝ) ≤ -40)).trans far_end)
        rw [←mul_div_assoc,div_le_iff₀ p] at w
        linarith only [w,mul_le_mul_of_nonneg_left q z.le,p]
      rw [Nat.cast_succ]
      unfold a
      simp only [div_eq_mul_inv] at b ⊢
      linarith only [b]
  have m := Nat.ceil_lt_add_one (show 0 ≤ 4*log (n:ℝ) by positivity)
  obtain ⟨s,e,_,z,l',u,_⟩ := run ⌈4*log (n:ℝ)⌉₊ (by linarith only [m,c.tall.L])
  have w := log_le_log z (show s ≤ n by linarith only [u,z])
  linarith only [w,l',t,Nat.le_ceil (4*log (n:ℝ))]

end Data

end Diameter250.Initial.UnitTri
end

/-!
# Summing the errors along a short rotation

At an interior position p of the rotation the operation costs a uniform
O(1/log n) plus an exponentially decreasing function of the distance
to the nearer endpoint. Distinct positions are separated, so the second
sum is bounded by two geometric series.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

open Build
variable {L θ : ℝ} {j i : ℕ}

def charge (L p : ℝ) := 17*L⁻¹ + 160*(dropoff p + dropoff (L-p))

def fees (L θ : ℝ) (i : ℕ) :=
  ∑ j ∈ range i, charge L (place L θ (j+1))

lemma modest (a : Spin L θ 40 k) (e : i ≤ k) : fees L θ i ≤ 1/2 := by
  have b {j : ℕ} (h : j ∈ range i) : j+1 ≤ k := by have := mem_range.mp h;omega
  have l := pack_sum (by norm_num : (30:ℝ) ≤ 40) (range i)
    (fun j => place L θ (j+1)) (m:=40)
    (fun _ h => (a.between (by omega) (b h)).1.le)
    (fun _ h _ u f => a.apart (b h) (b u) (by omega))
  have r := pack_sum (by norm_num : (30:ℝ) ≤ 40) (range i)
    (fun j => L - place L θ (j+1)) (m:=40)
    (fun _ h => (a.between (by omega) (b h)).2.le)
    (by
      intro i h j u f
      rw [show L-place L θ (i+1)-(L-place L θ (j+1)) =
        place L θ (j+1)-place L θ (i+1) by ring]
      exact a.apart (b u) (b h) (by omega))
  have t : (i:ℝ)*L⁻¹ ≤ 1/40 := by
    rw [←div_eq_mul_inv,div_le_iff₀ a.pos]
    linarith only [a.expense,Nat.cast_le (α:=ℝ) |>.mpr e]
  unfold fees charge
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_add_distrib]
  linarith only [l,r,t,dropoff_bound (by norm_num : (30:ℝ) ≤ 40)]

lemma pay_up (hn : Tall n) (h : b = s*(d:ℝ)) (p : log b = z)
    (bp : 0 < b) (high : 40 < log (n:ℝ)-z) :
    40*fine n+160*(s*((d:ℝ)/n)) ≤ charge (log (n:ℝ)) z := by
  have q : b/(n:ℝ) ≤ dropoff (log (n:ℝ)-z) := by
    rw [dropoff,←Real.log_le_iff_le_exp (div_pos bp hn.pos),
      log_div bp.ne' hn.pos.ne',p]
    linarith only [high]
  unfold charge
  rw [←mul_div_assoc,←h]
  linarith only [q,fee_base hn,inv_pos.mpr hn.plus,dropoff_pos z]

lemma pay_down {z : ℝ} (p : log b = z) (bp : 0 < b) :
    4*√b+17*(L⁻¹*b) ≤ charge L z*b := by
  have h : √b ≤ dropoff z*b := by
    rw [←log_le_log_iff (sqrt_pos_of_pos bp) (mul_pos (dropoff_pos _) bp),
      log_mul (dropoff_pos _).ne' bp.ne',log_sqrt bp.le,dropoff,log_exp,p]
    linarith only
  unfold charge
  linarith only [h,mul_pos (dropoff_pos (L-z)) bp,mul_pos (dropoff_pos z) bp]

namespace Data
variable (c : Data S)

lemma rotate (r : Spin (log (n:ℝ)) (log (c.d:ℝ)) 40 k) (h : i ≤ k) :
    c.Path i (State S (exp (place (log (n:ℝ)) (log (c.d:ℝ)) i))
      (fees (log (n:ℝ)) (log (c.d:ℝ)) i)) := by
  induction i with
  | zero => simpa only [place_zero,exp_zero,fees,range_zero,sum_empty] using c.start
  | succ i ih =>
    have e : i ≤ k := by omega
    have m := ih e
    have err := (modest r e).trans (by norm_num : (1:ℝ)/2 ≤ 1)
    have p := zero_lt_one.trans_le c.pos
    have t := c.tall.pos
    let z := place (log (n:ℝ)) (log (c.d:ℝ)) (i+1)
    have a : fees (log (n:ℝ)) (log (c.d:ℝ)) (i+1) =
        fees (log (n:ℝ)) (log (c.d:ℝ)) i + charge (log (n:ℝ)) z := sum_range_succ _ _
    rw [a]
    refine m.more (P₂:=State S _ _) ?_ (State.lasts _ _ _)
    rcases r.step i with b|b
    · have u := congrArg exp b
      rw [exp_add,exp_log p] at u
      have f := pay_up c.tall u (log_exp z) (exp_pos _) (r.between (by omega) h).2
      rw [u]
      intro T x y a
      exact c.up false (exp_pos _) err f a
    have u := congrArg exp b
    rw [exp_sub,exp_add,exp_log p,exp_log t,mul_div_assoc] at u
    intro T x y a
    exact c.down (exp_pos _) err u (pay_down (log_exp z) (exp_pos _)) a

end Data

end Diameter250.Initial.UnitTri
end

/-!
# The three-letter obstruction is impossible

The preliminary law only needs to answer three queries. A relabelling
may be used to grow some sets, intersect others, and do the final test
for still other pairs.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.UnitTri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

open Build
namespace Data
variable (c : Data S)

include c in
theorem impossible (esc : Escape S) : False := by
  rcases le_or_gt (log (c.d:ℝ)) 80 with h|h
  · exact c.low esc h
  rcases le_or_gt (log (n:ℝ)) (log (c.d:ℝ)+80) with l|l
  · exact c.central esc l
  obtain ⟨i,b⟩ := spin (by norm_num : (30:ℝ) ≤ 40)
    (by linarith only [h] : 2*40 < log (c.d:ℝ))
    (by linarith only [l] : log (c.d:ℝ)+2*40 < log (n:ℝ))
  have t := c.tall.pos
  have p := zero_lt_one.trans_le c.pos
  have e := abs_le.mp b.final_angle
  let s := exp (place (log (n:ℝ)) (log (c.d:ℝ)) i)
  have s0 : 0 < s := exp_pos _
  have z : log (s*((c.d:ℝ)/n)) =
      place (log (n:ℝ)) (log (c.d:ℝ)) i + log (c.d:ℝ) - log (n:ℝ) := by
    rw [log_mul s0.ne' (div_pos p t).ne',log_div p.ne' t.ne',show log s = place (log (n:ℝ)) (log (c.d:ℝ)) i from log_exp _]
    ring
  have f := c.rotate b le_rfl
  apply f.conclude esc (by linarith only [b.length,c.tall.plus]) (modest b le_rfl) s0
  · change 40*s ≤ n
    rw [←log_le_log_iff (by positivity) t,log_mul (by norm_num) s0.ne',show log s = place (log (n:ℝ)) (log (c.d:ℝ)) i from log_exp _]
    linarith only [h,e.2,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 40)]
  · rw [←Real.le_log_iff_exp_le (mul_pos s0 (div_pos p t)),z]
    linarith only [e.1]
  rw [←Real.log_le_iff_le_exp (mul_pos s0 (div_pos p t)),z]
  linarith only [e.2]

end Data

end Diameter250.Initial.UnitTri
end

#print axioms Diameter250.Initial.UnitTri.Data.impossible
