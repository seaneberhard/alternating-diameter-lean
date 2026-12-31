import Ten.HitSelection

/-!
# One choice of the mask for several rows
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three


variable {I : Type*} [Fintype I] {p : Law I} {m r : ℕ} {c : ℝ}

theorem someMask (A : ℕ → I → Prop) (h : ∀ i < m, c ≤ prob p (A i))
    (rate : (r:ℝ) < m*c) :
    ∃ s, p.w s ≠ 0 ∧ r ≤ ((range m).filter fun i => A i s).card := by
  have t := meanCountGe p (range m) A fun i hi => h i (mem_range.mp hi)
  rw [card_range] at t
  by_contra! bad
  apply (lt_of_lt_of_le rate t).not_ge
  refine le_trans ?_ (meanConst p (r:ℝ)).le
  unfold mean
  apply sum_le_sum
  intro s _
  by_cases e : p.w s = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bad s e).le) (p.nn s)

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {σ : Law G} {B : ℕ} {U E : Finset X} {A : Blocks X B} {a : G} {C : ℝ}
variable {L : ℕ} {V : Finset G} {α M K : ℝ}

def useful (P : Probes V X m L) (A : Blocks X B) (E : Finset X) (s : G) (t : ℝ) :=
  (range m).filter fun i => t ≤ ((singleHits A (P.U i) E (P.a i) s).card:ℝ)

theorem selectMask (P : Probes V X m L) (low : PairLower σ X) (mix : Spread σ id X C)
    (cost : 0 ≤ C) (ha : 0 < α) (hk : 0 < K) (rel : 8*C ≤ α*K)
    (hn : 0 < (Fintype.card X:ℝ))
    (hv : 4*α*Fintype.card X ≤ (A.domain.card:ℝ)-1)
    (hM : M = L*E.card/(Fintype.card X:ℝ)) (h : 1 ≤ M)
    (rare : C*(M*B/Fintype.card X+2*((E.card:ℝ)/Fintype.card X)) ≤ α)
    (rate : (r:ℝ) < m*(α/(2*K))) :
    ∃ s, σ.w s ≠ 0 ∧ r ≤ (useful P A E s (α/4*M)).card := by
  refine someMask (fun i s => α/4*M ≤ ((singleHits A (P.U i) E (P.a i) s).card:ℝ)) ?_ rate
  intro i hi
  exact manyHits low mix cost ha hk rel hn hv (by rwa [P.size i hi]) h rare (P.off _ hi)


end Ten.Markers
end

/-!
## Reading restrictions from the successful probes

All words are charged to the same gauge. A pair of labels and a
mask cost at most three units. The conjugated difference of two
words thus costs at most eight.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three


variable {G X : Type*} [Group G] [MulAction G X]
    {B L m r u : ℕ} {C V : Finset G} {d : Law.Gauge G}
    {H t : ℝ} {A : Blocks X B} {E : Finset X} {s : G}

def steps (d : Law.Gauge G) (H : ℝ) : Filtration G where
  ball l := {x | d.dist x ≤ l*(8*H)}
  start := by simp [d.unit]
  step := by
    intro n g h hg hh
    change d.dist g ≤ (1:ℕ)*(8*H) at hg
    change d.dist h ≤ (n:ℝ)*(8*H) at hh
    change d.dist (g*h) ≤ ((n+1:ℕ):ℝ)*(8*H)
    push_cast at hg ⊢
    linarith only [hg,hh,d.triangle g h]

theorem probePrice (P : Probes C X m L) (near : ∀ g ∈ C, d.dist g ≤ H)
    (short : d.dist s ≤ H) (i : ℕ) (hi : i < m) (q : G) (hq : q ∈ C)
    (g : G) (hg : g ∈ C) :
    P.a i*s*(q⁻¹*g)*(P.a i*s)⁻¹ ∈ (steps d H).ball 1 := by
  have diff (a b : G) (ha : a ∈ C) (hb : b ∈ C) : d.dist (a⁻¹*b) ≤ 2*H := by
    refine (d.triangle a⁻¹ b).trans ?_
    rw [d.rev]
    linarith only [near a ha,near b hb]
  obtain ⟨a,ha,b,hb,eq⟩ := P.fromPair i hi
  have high := diff a b ha hb
  rw [← eq] at high
  change d.dist _ ≤ ((1:ℕ):ℝ)*(8*H)
  rw [Nat.cast_one]
  refine (d.triangle _ _).trans ?_
  rw [d.rev]
  linarith only [high,short,d.triangle (P.a i) s,diff q g hq hg,
    d.triangle (P.a i*s) (q⁻¹*g)]

theorem rowChoice (P : Probes C X m L) (sub : V ⊆ C)
    (near : ∀ g ∈ C, d.dist g ≤ H) (short : d.dist s ≤ H)
    (rigid : Rigid A C) (count : r ≤ (useful P A E s t).card)
    (grow : u ≤ ⌈t*B⌉₊) :
    Nonempty (Rows G X (steps d H) V E r u) := by
  refine ⟨⟨useful P A E s t,count,fun i => P.a i*s,fun i =>
    singleHits A (P.U i) E (P.a i) s,?_,?_,?_⟩⟩
  · intro i hi q hq g hg
    exact probePrice P near short i (mem_range.mp (mem_filter.mp hi).1)
      q (sub hq) g (sub hg)
  · intro i _ j hj before x hx
    have hit := mem_filter.mp (singleMarked hx)
    have fixed := P.fixes i j before (mem_range.mp (mem_filter.mp hj).1) _ hit.1
    have inv : (P.a j)⁻¹ • x = x := inv_smul_eq_iff.mpr fixed.symm
    rw [mul_inv_rev,mul_smul,inv]
    exact hit.2.1
  intro i hi
  refine ⟨expandedSet A (P.U i) E (P.a i) s,?_,?_⟩
  · rw [expandedCard]
    apply grow.trans
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (Nat.cast_nonneg _)
  exact fun _ hg _ hh eq => expandRigid rigid (sub hg) (sub hh) eq


end Ten.Markers
end

/-!
## Growth of the agreement set

The successive sizes are rounded up. Once the common agreement set
has q letters the separation property allows only one word.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three


def target (q L : ℕ) (R : ℝ) (i : ℕ) := min q ⌈(L:ℝ)*R^i⌉₊

variable {q L i e stepsN : ℕ} {R t : ℝ}

theorem atZero (q L : ℕ) (R : ℝ) : target q L R 0 ≤ L := by
  simp [target]

theorem atLast (h : (q:ℝ) ≤ L*R^stepsN) : target q L R stepsN = q := by
  apply min_eq_left
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

theorem aboveStart (r : 1 ≤ R)
    (started : target q L R i ≤ e) (small : e < q) :
    L ≤ e ∧ (L:ℝ)*R^i ≤ e := by
  have h : ⌈(L:ℝ)*R^i⌉₊ ≤ e :=
    (min_le_iff.mp started).resolve_left small.not_ge
  have u := Nat.ceil_le.mp h
  exact ⟨Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ r)).trans u),u⟩

theorem nextSize (r : 1 ≤ R)
    (started : target q L R i ≤ e) (small : e < q) (high : (e:ℝ)*R ≤ t) :
    target q L R (i+1) ≤ ⌈t⌉₊ := by
  refine (min_le_right _ _).trans (Nat.ceil_mono ?_)
  rw [pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (aboveStart r started small).2 (zero_le_one.trans r)).trans high

variable {n α C b : ℝ}

theorem parameters (hn : 0 < n) (cost : 0 ≤ C) (hb : 0 ≤ b)
    (enough : n ≤ (L:ℝ)*L) (room : R ≤ α/4*L*b/n)
    (few : C*(((L:ℝ)*q/n)*b/n+2*((q:ℝ)/n)) ≤ α)
    (r : 1 ≤ R) (started : target q L R i ≤ e) (small : e < q) :
    1 ≤ (L:ℝ)*e/n ∧ C*(((L:ℝ)*e/n)*b/n+2*((e:ℝ)/n)) ≤ α ∧
      target q L R (i+1) ≤ ⌈α/4*((L:ℝ)*e/n)*b⌉₊ := by
  have le : (L:ℝ) ≤ e := by exact_mod_cast (aboveStart r started small).1
  refine ⟨(one_le_div hn).mpr (enough.trans (mul_le_mul_of_nonneg_left le
    (Nat.cast_nonneg _))),?_,nextSize r started small ?_⟩
  · have hi : (e:ℝ) ≤ q := by exact_mod_cast small.le
    exact le_trans (by gcongr) few
  refine (mul_le_mul_of_nonneg_left room (Nat.cast_nonneg _)).trans_eq ?_
  ring


end Ten.Markers
end

/-!
## Reading restrictions on blocks

This finite version keeps both the lower and upper bounds for
the masking law explicit. We use m potential rows, keep r of them
and read u alternatives from every retained row.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three


variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [Nonempty X] [MulAction G X]
    {B k m r u q l : ℕ} {A : Blocks X B} {C : Finset G} {σ : Law G}
    {H α D K R : ℝ} {d : Law.Gauge G}

structure Budget (n B k m r u q l : ℕ) (V W : ℕ) (α D K R : ℝ) : Prop where
  amount : 0 < α
  price : 0 ≤ D
  cutoff : 0 < K
  weight : 8*D ≤ α*K
  cover : 4*α*n ≤ (V:ℝ)-1
  many : (r:ℝ) < m*(α/(2*K))
  positive : 0 < m
  options : 0 < u
  space : q + k*B ≤ V
  words : n^(m*k) < W
  pin : n^k*u^l < W
  growth : 1 ≤ R
  finish : (q:ℝ) ≤ (k*B:ℕ)*R^l
  start : (n:ℝ) ≤ ((k*B:ℕ):ℝ)*(k*B:ℕ)
  gain : R ≤ α/4*(k*B:ℕ)*B/n
  loss : D*((((k*B:ℕ):ℝ)*q/n)*B/n+2*((q:ℝ)/n)) ≤ α

theorem blocks (pay : Budget (Fintype.card X) B k m r u q l A.domain.card C.card α D K R)
    (rigid : Rigid A C)
    (sep : ∀ g ∈ C, ∀ h ∈ C, g ≠ h → (agreeSet (X:=X) g h).card < q)
    (near : ∀ g ∈ C, d.dist g ≤ H) (short : σ.inside d H)
    (low : PairLower σ X) (mix : Spread σ id X D) :
    ∃ P : Finset G, u^r ≤ P.card ∧ ∀ g ∈ P, d.dist g ≤ r*(8*H) := by
  have np : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨P,_,determines⟩ := markers rigid (fun g hg h hh e =>
    (Nat.add_le_add_right (sep g hg h hh e).le _).trans pay.space) pay.words
  have ne := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) pay.words)
  obtain ⟨V,sub,size,agree⟩ := largeClass ne (determines 0 pay.positive)
  have enough : u^l < V.card :=
    lt_of_mul_lt_mul_left' (lt_of_lt_of_le pay.pin size)
  refine readMany (R:=steps d H) (target q (k*B) R) r l pay.options enough
    ((atZero q (k*B) R).trans_eq (P.size 0 pay.positive).symm) agree ?_ ?_
  · intro T inc E ht common
    rw [atLast pay.finish] at ht
    by_contra! large
    obtain ⟨g,hg,h,hh,diff⟩ := one_lt_card.mp large
    apply (sep g (sub (inc hg)) h (sub (inc hh)) diff).not_ge
    exact ht.trans (card_le_card fun x hx =>
      mem_filter.mpr ⟨mem_univ _,common g hg h hh x hx⟩)
  intro i _ E hi he
  rw [atLast pay.finish] at he
  have b := parameters np pay.price (Nat.cast_nonneg _) pay.start
    pay.gain pay.loss pay.growth hi he
  obtain ⟨s,hs,good⟩ := selectMask P low mix pay.price pay.amount pay.cutoff
    pay.weight np pay.cover rfl b.1 b.2.1 pay.many
  exact rowChoice P sub near (short s hs) rigid good b.2.2


end Ten.Markers
end

#print axioms Ten.Markers.selectMask
#print axioms Ten.Markers.probePrice
#print axioms Ten.Markers.rowChoice
#print axioms Ten.Markers.nextSize
#print axioms Ten.Markers.parameters
#print axioms Ten.Markers.blocks
