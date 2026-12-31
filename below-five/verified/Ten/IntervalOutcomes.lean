import Ten.CosetBlocks
import Ten.PowerDivisors
import Ten.ThreeFactors
import Ten.UniformReload

/-!
# Rounded powers for the block argument

The common allowance for rounding is n to the power 0.00001.
All lower thresholds on n are independent of the permutation group.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}

structure Large (n D : ℝ) : Prop where
  base : 1 ≤ n
  margin : 10^15 ≤ n^(0.00001:ℝ)
  price : 0 ≤ D
  small : 8*D ≤ 1e-14*n^(0.00001:ℝ)

theorem eventuallyLarge (d : 0 ≤ D) : ∀ᶠ n : ℕ in atTop, Large n D := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(0.00001:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (0.00001:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,lim.eventually (eventually_ge_atTop (10^15:ℝ)),
    lim.eventually (eventually_ge_atTop (8*D*10^14))] with n hn h l
  exact ⟨by exact_mod_cast hn,h,d,by linarith only [l]⟩

structure Band (n : ℝ) (k : ℕ) (x y : ℝ) : Prop where
  lo : n^x ≤ k
  hi : (k:ℝ) ≤ n^y

variable {x y a b : ℝ}

theorem Large.pos (h : Large n D) : 0 < n := zero_lt_one.trans_le h.base

theorem Large.absorb (h : Large n D) {c : ℝ} (small : c ≤ (10:ℝ)^15)
    (le : x+0.00001 ≤ y) : c*n^x ≤ n^y := by
  refine (mul_le_mul_of_nonneg_right (small.trans h.margin)
    (rpow_nonneg h.pos.le x)).trans ?_
  rw [← rpow_add h.pos,add_comm]
  exact rpow_le_rpow_of_exponent_le h.base le

theorem rounded (h : Large n D) (hx : 0 ≤ x) :
    Band n ⌈n^x⌉₊ x (x+0.00001) := by
  refine ⟨Nat.le_ceil _,?_⟩
  have one := one_le_rpow h.base hx
  refine le_trans ?_ (h.absorb (by norm_num : (2:ℝ) ≤ 10^15) le_rfl)
  linarith only [one,Nat.ceil_lt_add_one (rpow_nonneg h.pos.le x)]

theorem Band.mul (hn : 0 < n) (p : Band n k x y) (q : Band n m a b) :
    Band n (k*m) (x+a) (y+b) := by
  constructor <;> rw [Nat.cast_mul,rpow_add hn]
  · exact mul_le_mul p.lo q.lo (by positivity) (by positivity)
  exact mul_le_mul p.hi q.hi (by positivity) (by positivity)

theorem Band.relax (hn : 1 ≤ n) (p : Band n k x y) (l : a ≤ x) (u : y ≤ b) :
    Band n k a b :=
  ⟨(rpow_le_rpow_of_exponent_le hn l).trans p.lo,
    p.hi.trans (rpow_le_rpow_of_exponent_le hn u)⟩

theorem Band.pos (p : Band n k x y) (hn : 0 < n) : 0 < k :=
  Nat.cast_pos.mp ((rpow_pos_of_pos hn _).trans_le p.lo)


end Ten.Markers
end

/-!
## Sizes of blocks, probes and classes
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}

structure Sizes (n ω t : ℝ) (B k m r q u : ℕ) : Prop where
  lower : 0.5069 ≤ ω
  upper : ω ≤ 0.56
  height : n^(2*ω-0.9981) ≤ t
  block : Band n B (0.9998-ω) (0.99981-ω)
  number : Band n k (2*ω-0.9994) (2*ω-0.99939)
  tries : Band n m 0.0011 0.00111
  keep : Band n r 0.00107 0.00108
  cutoff : Band n q 0.85 0.85001
  letters : Band n u (1e-12*t) (2e-12*t)

theorem Large.initial (h : Large n D) (lo : 0.5069 ≤ ω)
    (height : n^(2*ω-0.9981) ≤ t) : 10^15 ≤ t :=
  h.margin.trans ((rpow_le_rpow_of_exponent_le h.base (by linarith only [lo])).trans height)

theorem makeSizes (h : Large n D) (lo : 0.5069 ≤ ω) (hi : ω ≤ 0.56)
    (height : n^(2*ω-0.9981) ≤ t) :
    Sizes n ω t ⌈n^(0.9998-ω)⌉₊ ⌈n^(2*ω-0.9994)⌉₊
      ⌈n^(0.0011:ℝ)⌉₊ ⌈n^(0.00107:ℝ)⌉₊ ⌈n^(0.85:ℝ)⌉₊ ⌈n^(1e-12*t)⌉₊ := by
  have big := h.initial lo height
  refine ⟨lo,hi,height,?_,?_,?_,?_,?_,?_⟩
  · exact (rounded h (show 0 ≤ 0.9998-ω by linarith only [hi])).relax h.base le_rfl
      (by linarith)
  · exact (rounded h (show 0 ≤ 2*ω-0.9994 by linarith only [lo])).relax h.base le_rfl
      (by linarith)
  · exact (rounded h (by norm_num : 0 ≤ (0.0011:ℝ))).relax h.base le_rfl (by norm_num)
  · exact (rounded h (by norm_num : 0 ≤ (0.00107:ℝ))).relax h.base le_rfl (by norm_num)
  · exact (rounded h (by norm_num : 0 ≤ (0.85:ℝ))).relax h.base le_rfl (by norm_num)
  exact (rounded h (show 0 ≤ 1e-12*t by linarith only [big])).relax h.base le_rfl
    (by linarith only [big])

variable (h : Large n D) (s : Sizes n ω t B k m r q u)
include h s

theorem probeSize : Band n (k*B) (ω+0.0004) (ω+0.00042) :=
  (s.number.mul h.pos s.block).relax h.base (by linarith) (by linarith)

theorem probeArea : Band n (k*B*B) 1.0002 1.00023 :=
  ((probeSize h s).mul h.pos s.block).relax h.base (by linarith) (by linarith)

theorem areaSquared : n ≤ ((k*B:ℕ):ℝ)*(k*B:ℕ) := by
  have p := probeSize h s
  have z := ((p.mul h.pos p).relax (b:=ω+ω+1) h.base
    (show 1 ≤ ω+0.0004+(ω+0.0004) by linarith only [s.lower]) (by linarith)).lo
  rwa [rpow_one,Nat.cast_mul] at z


end Ten.Markers
end

/-!
## Growth of the agreement set and losses from repeated blocks
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}
variable (h : Large n D) (s : Sizes n ω t B k m r q u)
include h s

theorem areaGain :
    n^(0.0001:ℝ) ≤ 1e-14/4*(k*B:ℕ)*B/n := by
  rw [le_div_iff₀ h.pos]
  have a := (probeArea h s).lo
  rw [Nat.cast_mul] at a
  have e : n^(0.0001:ℝ)*n = n^(1.0001:ℝ) := by
    rw [show (1.0001:ℝ)=0.0001+1 by norm_num,rpow_add h.pos,rpow_one]
  rw [e]
  have b := h.absorb (by norm_num : (4*10^14:ℝ) ≤ 10^15)
    (by norm_num : (1.0001:ℝ)+0.00001 ≤ 1.0002)
  linarith only [b,a]

theorem lossOne :
    n^(0.00001:ℝ)*((((k*B:ℕ):ℝ)*q/n)*B/n) ≤ 1 := by
  have z := (probeArea h s).mul h.pos s.cutoff
  have b := mul_le_mul_of_nonneg_left z.hi (rpow_nonneg h.pos.le (0.00001:ℝ))
  rw [← rpow_add h.pos,Nat.cast_mul,Nat.cast_mul (k*B)] at b
  have f := b.trans (rpow_le_rpow_of_exponent_le h.base
    (by norm_num : (0.00001:ℝ)+(1.00023+0.85001) ≤ 2))
  rw [rpow_two] at f
  have np := h.pos
  field_simp
  linarith only [f]

theorem lossTwo :
    n^(0.00001:ℝ)*((q:ℝ)/n) ≤ 1 := by
  rw [← mul_div_assoc,div_le_iff₀ h.pos,one_mul]
  refine (mul_le_mul_of_nonneg_left s.cutoff.hi (rpow_nonneg h.pos.le _)).trans ?_
  rw [← rpow_add h.pos]
  exact (rpow_le_rpow_of_exponent_le h.base
    (by norm_num : (0.00001:ℝ)+0.85001 ≤ 1)).trans_eq (rpow_one n)

theorem areaLoss :
    D*((((k*B:ℕ):ℝ)*q/n)*B/n+2*((q:ℝ)/n)) ≤ 1e-14 := by
  have np := h.pos
  let x := (((k*B:ℕ):ℝ)*q/n)*B/n+2*((q:ℝ)/n)
  have dd := mul_le_mul_of_nonneg_right h.small (show 0 ≤ x by unfold x;positivity)
  unfold x at dd
  linarith only [dd,lossOne h s,lossTwo h s]

theorem finishSize :
    (q:ℝ) ≤ (k*B:ℕ)*(n^(0.0001:ℝ))^(10000:ℕ) := by
  have z := (probeSize h s).pos h.pos
  have p : (1:ℝ) ≤ (k*B:ℕ) := by exact_mod_cast (show 1 ≤ k*B from z)
  refine s.cutoff.hi.trans ?_
  rw [← rpow_mul_natCast h.pos.le]
  refine le_trans ?_ (le_mul_of_one_le_left (rpow_nonneg h.pos.le _) p)
  exact rpow_le_rpow_of_exponent_le h.base (by norm_num)


end Ten.Markers
end

#print axioms Ten.Markers.eventuallyLarge
#print axioms Ten.Markers.rounded
#print axioms Ten.Markers.makeSizes
#print axioms Ten.Markers.probeArea
#print axioms Ten.Markers.areaGain
#print axioms Ten.Markers.areaLoss

/-!
# Enough independent positions and enough room in the domain
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}

theorem Large.enough (h : Large n D) : 10^15 ≤ n :=
  h.margin.trans ((rpow_le_rpow_of_exponent_le h.base
    (by norm_num : (0.00001:ℝ) ≤ 1)).trans_eq (rpow_one n))

variable (h : Large n D) (s : Sizes n ω t B k m r q u)
include h s

theorem rate :
    (r:ℝ) < m*(1e-14/(2*n^(0.00001:ℝ))) := by
  have np := h.pos
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  have p := mul_le_mul_of_nonneg_right s.keep.hi (rpow_nonneg np.le (0.00001:ℝ))
  rw [← rpow_add np] at p
  have t := h.absorb (by norm_num : (4*10^14:ℝ) ≤ 10^15)
    (by norm_num : ((0.00108:ℝ)+0.00001)+0.00001 ≤ 0.0011)
  linarith only [p,t,s.tries.lo,rpow_pos_of_pos np ((0.00108:ℝ)+0.00001)]

theorem room {V : ℕ} (v : 1e-13*n ≤ V) : q + k*B ≤ V := by
  have b := (probeSize h s).hi
  have a := h.absorb (by norm_num : (10^14:ℝ) ≤ 10^15)
    (show ω+0.00042+0.00001 ≤ 1 by linarith only [s.upper])
  have c := h.absorb (by norm_num : (10^14:ℝ) ≤ 10^15)
    (by norm_num : (0.85001:ℝ)+0.00001 ≤ 1)
  rw [rpow_one] at a c
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_add]
  linarith only [a,b,c,v,h.pos,s.cutoff.hi]

theorem pinsCheap : (m:ℝ)*k ≤ 1e-15*t := by
  have v := (s.tries.mul h.pos s.number).hi
  rw [Nat.cast_mul] at v
  have e := h.absorb (by norm_num : (10^15:ℝ) ≤ 10^15)
    (show 0.00111+(2*ω-0.99939)+0.00001 ≤ 2*ω-0.9981 by linarith)
  linarith only [e,v,s.height]

theorem choices {N W l : ℕ} (limit : (l:ℝ) ≤ 10000) (eq : n = (N:ℝ)) (size : n^(1e-7*t) < W) :
    N^(m*k) < W ∧ N^k*u^l < W := by
  have np := h.pos
  have tp : 0 < t := (rpow_pos_of_pos np _).trans_le s.height
  have b := pinsCheap h s
  have lo : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from s.tries.pos np)
  have j := (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) k) lo).trans b
  constructor
  · apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_pow,← eq,← rpow_natCast]
    refine lt_of_le_of_lt (rpow_le_rpow_of_exponent_le h.base ?_) size
    rw [Nat.cast_mul]
    linarith only [b,tp]
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← eq,← rpow_natCast]
  refine lt_of_le_of_lt ?_ size
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) s.letters.hi l) (rpow_nonneg np.le _)) ?_
  rw [← rpow_mul_natCast np.le,← rpow_add np]
  apply rpow_le_rpow_of_exponent_le h.base
  linarith only [j,tp,mul_le_mul_of_nonneg_left limit tp.le]


end Ten.Markers
end

/-!
## Reading the resulting number of words

There are at least n^0.00107 retained positions. The loss of the
constant in the exponent of the number of choices per position
fits in the difference between 0.00107 and 0.00105.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}
variable (h : Large n D) (s : Sizes n ω t B k m r q u)
include h s

theorem wordCount : n^(t*n^(0.00105:ℝ)) ≤ (↑(u^r):ℝ) := by
  have z := (rpow_pos_of_pos h.pos _).trans_le s.height
  have p := h.absorb (by norm_num : (10^12:ℝ) ≤ 10^15)
    (by norm_num : (0.00105:ℝ)+0.00001 ≤ 0.00107)
  have b := mul_le_mul_of_nonneg_left (p.trans s.keep.lo) z.le
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (rpow_nonneg h.pos.le _) s.letters.lo r)
  rw [← rpow_mul_natCast h.pos.le]
  apply rpow_le_rpow_of_exponent_le h.base
  linarith only [b]

theorem length {H : ℝ} (hh : 0 ≤ H) :
    (r:ℝ)*(8*H) ≤ 8*H*n^(0.0011:ℝ) := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (s.keep.hi.trans
    (rpow_le_rpow_of_exponent_le h.base (by norm_num))) (by positivity)

theorem priceAll {N V W : ℕ} (eq : n = (N:ℝ)) (v : 1e-13*n ≤ V)
    (size : n^(1e-7*t) < W) :
    Budget N B k m r u q 10000 V W 1e-14 D (n^(0.00001:ℝ)) (n^(0.0001:ℝ)) := by
  subst n
  have c := choices h s (l:=10000) (by norm_num) rfl size
  refine ⟨by norm_num,h.price,rpow_pos_of_pos h.pos _,h.small,?_,rate h s,
    s.tries.pos h.pos,s.letters.pos h.pos,room h s v,c.1,c.2,
    one_le_rpow h.base (by norm_num),finishSize h s,areaSquared h s,
    areaGain h s,areaLoss h s⟩
  linarith only [v,h.enough]

theorem fits : 2*(B:ℝ) ≤ n^(1-ω-0.0001) := by
  refine le_trans (mul_le_mul_of_nonneg_left s.block.hi (by norm_num : (0:ℝ) ≤ 2)) ?_
  exact h.absorb (by norm_num) (by linarith)


end Ten.Markers
end

/-!
## Applying the block lemma at a trace height
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}
open Ten.Centres Ten.Involution

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {P J : Subgroup G} {S : Finset G} {σ : Law G} {H : ℝ} {d : Law.Gauge G}

def Abundant (d : Law.Gauge G) (n H t : ℝ) :=
  ∃ V : Finset G, n^(t*n^(0.00105:ℝ)) ≤ V.card ∧
    ∀ g ∈ V, d.dist g ≤ 8*H*n^(0.0011:ℝ)

theorem cosetVolume (eq : n = (Fintype.card X:ℝ)) (h : Large n D)
    (lo : 0.5069 ≤ ω) (hi : ω ≤ 0.56) (height : n^(2*ω-0.9981) ≤ t)
    (thick : Thick S J (n^(1e-7*t))) (cm : Centralizes J P)
    (T : Finset X) (many : 1e-12*n ≤ T.card)
    (big : ∀ x ∈ T, n^(1-ω-0.0001) ≤ (patch P x).card)
    (off : ∀ a, d.dist a ≤ 2*H → a ≠ 1 → (fixedCount X a:ℝ) < n^(0.85:ℝ))
    (hh : 0 ≤ H) (near : ∀ g ∈ S, d.dist g ≤ H)
    (short : σ.inside d H) (low : PairLower σ X) (mix : Spread σ id X D) :
    Abundant d n H t := by
  let : Nonempty X := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (eq ▸ h.pos))
  obtain ⟨C,sub,size,lock⟩ := onCoset X thick cm
  have s := makeSizes h lo hi height
  obtain ⟨A,rigid,cover⟩ := paving (s.block.pos h.pos) lock T fun x hx =>
    by exact_mod_cast (fits h s).trans (big x hx)
  have v : 1e-13*n ≤ A.domain.card := by
    have e : (T.card:ℝ) ≤ 2*A.domain.card := by exact_mod_cast cover
    linarith only [many,e,h.pos]
  have pay := priceAll h s eq v size
  have bound : ∀ x ∈ C, d.dist x ≤ H := fun x hx => near _ (sub hx)
  have few : ∀ a, d.dist a ≤ 2*H → a ≠ 1 → fixedCount X a < ⌈n^(0.85:ℝ)⌉₊ :=
    fun a ha e => Nat.lt_ceil.mpr (off a ha e)
  obtain ⟨V,sz,cheap⟩ := blocks pay rigid (separate bound few) bound short low mix
  exact ⟨V,(wordCount h s).trans (Nat.cast_le.mpr sz),fun g hg =>
    (cheap g hg).trans (length h s hh)⟩


end Ten.Markers
end

/-!
## Two applications to cosets

A single estimate handles both the abelian and the centralizer
cases. The latter is stated in terms of the orbits of the power.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

open Real Filter Ten.Involution Ten.Centres

def LongOrbits {n : ℕ} {H : Subgroup (Perm (Fin n))} (P : Subgroup H) (ω : ℝ) :=
  1e-12*(n:ℝ) ≤ ((univ.filter fun x : Fin n =>
    (n:ℝ)^(1-ω-0.0001) ≤ (patch P x).card).card:ℝ)

theorem wideLong {n : ℕ} {H : Subgroup (Perm (Fin n))}
    {P : Subgroup H} {ω : ℝ} (hn : 1 ≤ (n:ℝ)) (lo : 0.5069 ≤ ω)
    (b : 1e-12*(n:ℝ) < ((largeOrbits P (Fin n) ((n:ℝ)^(0.493:ℝ))).card:ℝ)) :
    LongOrbits P ω := by
  refine b.le.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(rpow_le_rpow_of_exponent_le hn
    (by linarith only [lo] : 1-ω-0.0001 ≤ (0.493:ℝ))).trans (mem_filter.mp hx).2.le⟩

theorem orbitGain :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {P J : Subgroup H}
    {σ : Law H} {d : Law.Gauge H} {R t ω : ℝ} {S : Finset H},
    0.5069 ≤ ω → ω ≤ 0.56 → (n:ℝ)^(2*ω-0.9981) ≤ t →
    Thick S J ((n:ℝ)^(1e-7*t)) → Centralizes J P → LongOrbits P ω →
    (∀ g, d.dist g ≤ 2*R → g ≠ 1 → (fixedCount (Fin n) g:ℝ) < (n:ℝ)^(0.85:ℝ)) →
    0 ≤ R → (∀ g ∈ S, d.dist g ≤ R) → σ.inside d R →
    PairLower σ (Fin n) → Prescribes σ id (Fin n) → Abundant d n R t := by
  filter_upwards [eventuallyLarge (D:=mapCost) (by unfold mapCost;positivity)] with n h
  intro H P J σ d R t ω S lo hi height big cm cover off hh near short low mix
  unfold LongOrbits at cover
  exact cosetVolume (X:=Fin n) (by rw [Fintype.card_fin]) h lo hi height big cm _ cover
    (fun _ hx => (mem_filter.mp hx).2) off hh near short low mix.spread


end Ten.Markers
end

#print axioms Ten.Markers.pinsCheap
#print axioms Ten.Markers.choices
#print axioms Ten.Markers.wordCount
#print axioms Ten.Markers.priceAll
#print axioms Ten.Markers.cosetVolume
#print axioms Ten.Markers.wideLong
#print axioms Ten.Markers.orbitGain

/-!
# Periods and fixed letters of a power

We count the original periods dividing the exponent of a power.
This also applies to the powers of the auxiliary permutation.
-/

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Ten.Periods

open MulAction Ten.Three Ten.Involution

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

theorem periodInOrbit (g : G) (x : X) :
    period g x ≤ (patch (Subgroup.zpowers g) x).card := by
  let f := fun y : X => g • y
  have inOrbit (i : ℕ) : f^[i] x ∈ patch (Subgroup.zpowers g) x := by
    induction i with
    | zero => exact patchSelf _ _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact patchStable (Subgroup.mem_zpowers g) _ _ ih
  have e : (range (period g x)).card ≤ (patch (Subgroup.zpowers g) x).card := by
    refine card_le_card_of_injOn (fun i => f^[i] x) (fun i _ => inOrbit i) ?_
    apply Function.iterate_injOn_Iio_minimalPeriod.mono
    exact fun i hi => mem_range.mp hi
  rwa [card_range] at e

variable [Fintype X] {A : ℝ} {b : ℕ}

omit [Fintype G] in
theorem fixedByPeriods (g : G) (hb : 0 < b)
    (cap : ∀ j : ℕ, (count X g j:ℝ) ≤ A) :
    (fixedCount X (g^b):ℝ) ≤ b.divisors.card*A := by
  let W (j : ℕ) := univ.filter fun x : X => period g x = j
  have c : fixedCount X (g^b) ≤ (b.divisors.biUnion W).card := by
    apply card_le_card
    intro x hx
    have dv := pow_smul_eq_iff_period_dvd.mp (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨period g x,Nat.mem_divisors.mpr ⟨dv,hb.ne'⟩,
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (Nat.cast_le.mpr (c.trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have t := sum_le_sum (s:=b.divisors) fun i _ => cap i
  rwa [sum_const,nsmul_eq_mul] at t

theorem tooShort (g : G) (k L : ℕ) (h : ∀ j ∈ Icc 1 L, (fixedCount X (g^(k*j)):ℝ) ≤ A) :
    ((univ.filter fun x : X => period (g^k) x ≤ L).card:ℝ) ≤ L*A := by
  let V (j : ℕ) := univ.filter fun x : X => (g^(k*j)) • x = x
  have sub : (univ.filter fun x : X => period (g^k) x ≤ L) ⊆ (Icc 1 L).biUnion V := by
    intro x hx
    refine mem_biUnion.mpr ⟨period (g^k) x,mem_Icc.mpr ⟨positive _ _,(mem_filter.mp hx).2⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [pow_mul]
    exact pow_smul_eq_iff_period_dvd.mpr (dvd_refl _)
  refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have z := sum_le_sum h
  rwa [sum_const,nsmul_eq_mul,Nat.card_Icc,show L+1-1=L by omega] at z


end Ten.Periods
end

/-!
## Long orbits for every power up to n

If few letters have any given period for g then a positive fraction
of the letters still have long orbits for g^k. We apply the divisor
estimate to exponents at most n², uniformly in k and in the cutoff.
-/

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Ten.Periods

open MulAction Ten.Markers Ten.Three Ten.Involution Equiv

variable {n k : ℕ} {H : Subgroup (Perm (Fin n))} {ω : ℝ}

theorem longFromShort (g : H)
    (small : ((univ.filter fun x : Fin n =>
      period g x ≤ ⌊(n:ℝ)^(1-ω-0.0001)⌋₊).card:ℝ) ≤ (n:ℝ)/2) :
    LongOrbits (Subgroup.zpowers g) ω := by
  let L := (n:ℝ)^(1-ω-0.0001)
  let P := Subgroup.zpowers g
  let A := univ.filter fun x : Fin n => period g x ≤ ⌊L⌋₊
  let T := univ.filter fun x : Fin n => L ≤ (patch P x).card
  have sub : (univ : Finset (Fin n)) ⊆ A ∪ T := by
    intro x _
    by_cases h : L ≤ (patch P x).card
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,Nat.le_floor ?_⟩))
    exact (Nat.cast_le.mpr (periodInOrbit g x)).trans (le_of_not_ge h)
  have e := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at e
  have z : (n:ℝ) ≤ (A.card:ℝ)+T.card := by exact_mod_cast e
  change (A.card:ℝ) ≤ (n:ℝ)/2 at small
  change 1e-12*(n:ℝ) ≤ T.card
  linarith only [small,z,Nat.cast_nonneg (α:=ℝ) n]

theorem powerLarge :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} (g : H) {ω : ℝ},
      0.5069 ≤ ω → (∀ j : ℕ, (count (Fin n) g j:ℝ) ≤ (n:ℝ)^ω) →
      ∀ k : ℕ, 0 < k → k ≤ n → LongOrbits (Subgroup.zpowers (g^k)) ω := by
  filter_upwards [uniformFactors (by norm_num : 0 < (0.00001:ℝ))
    (by norm_num : 0 < (2:ℝ)),eventuallyLarge (D:=0) le_rfl] with n divs big
  intro H g ω lo cap k hk kn
  have np := big.pos
  let L := ⌊(n:ℝ)^(1-ω-0.0001)⌋₊
  have hl : (L:ℝ) ≤ (n:ℝ)^(1-ω-0.0001) := Nat.floor_le (by positivity)
  have ln : (L:ℝ) ≤ n := hl.trans ((rpow_le_rpow_of_exponent_le big.base
    (show 1-ω-0.0001 ≤ 1 by linarith only [lo])).trans_eq (rpow_one _))
  have bound (j : ℕ) (hj : j ∈ Icc 1 L) :
      (fixedCount (Fin n) (g^(k*j)):ℝ) ≤ (n:ℝ)^(0.00001:ℝ)*(n:ℝ)^ω := by
    obtain ⟨jp,jl⟩ := mem_Icc.mp hj
    have top : (↑(k*j):ℝ) ≤ (n:ℝ)^(2:ℝ) := by
      rw [rpow_two,pow_two,Nat.cast_mul]
      exact mul_le_mul (Nat.cast_le.mpr kn) ((Nat.cast_le.mpr jl).trans ln)
        (by positivity) (by positivity)
    exact (fixedByPeriods g (Nat.mul_pos hk jp) cap).trans
      (mul_le_mul_of_nonneg_right (divs _ top) (by positivity))
  apply longFromShort
  refine (tooShort g k L bound).trans ?_
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
  rw [← rpow_add np,← rpow_add np]
  have z := big.absorb (by norm_num : (2:ℝ) ≤ 10^15)
    (show 1-ω-0.0001+(0.00001+ω)+0.00001 ≤ 1 by linarith)
  rw [rpow_one] at z
  linarith only [z]


end Ten.Periods
end

#print axioms Ten.Periods.periodInOrbit
#print axioms Ten.Periods.fixedByPeriods
#print axioms Ten.Periods.tooShort
#print axioms Ten.Periods.powerLarge

/-!
# Both coset alternatives give a group with long orbits
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Interval.Row

open Ten.Three Ten.Involution Ten.Centres Ten.Markers
universe u
variable {p : Plan} (r : Row p)


theorem inRange :
    ∀ᶠ n : ℕ in atTop, ∀ {ω : ℝ} {k j : ℕ},
    ω ≤ 0.56 → (k:ℝ) ≤ (n:ℝ)^ω → j ≤ r.J → k*j ≤ n := by
  have a := (tendsto_rpow_atTop (by norm_num : 0 < (0.44:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [a.eventually (eventually_ge_atTop (r.J:ℝ)),
    eventually_ge_atTop 1] with n z hn
  intro ω k j hi le lt
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have t := le.trans (rpow_le_rpow_of_exponent_le nn hi)
  have b : (j:ℝ) ≤ (n:ℝ)^(0.44:ℝ) := (Nat.cast_le.mpr lt).trans z
  have q := mul_le_mul t b (Nat.cast_nonneg _) (by positivity)
  rw [← rpow_add (zero_lt_one.trans_le nn),show (0.56:ℝ)+0.44=1 by norm_num,
    rpow_one] at q
  exact_mod_cast q

variable {n : ℕ} {H : Subgroup (Perm (Fin n))}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)

def HasCoset (ω : ℝ) (t : ℕ) (W : ℝ) : Prop :=
  ∃ J P : Subgroup H, Thick (zone a ξ (10^12*W)) J (fibres n t) ∧
    Centralizes J P ∧ LongOrbits P ω

theorem wideCoset {t : ℕ} {W ω : ℝ} (hn : 1 ≤ (n:ℝ)) (hw : 0 < W)
    (lo : 0.5069 ≤ ω) (wide : r.Wide a ξ t W) : HasCoset a ξ ω t W := by
  obtain ⟨J,ab,⟨x,U,sz,whereU⟩,big⟩ := wide
  refine ⟨J,J,⟨x,U,?_,?_⟩,ab.cm,wideLong hn lo big⟩
  · have h : 1 ≤ r.Z := r.weighted
    refine lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn ?_) sz
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg _)
  intro u hu
  have b := whereU u hu
  refine ⟨b.1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b.2).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [r.small]) hw.le

theorem eitherCoset :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {t k : ℕ} {g : H} {W ω : ℝ}, 0.5069 ≤ ω → ω ≤ 0.56 →
    (∀ i : ℕ, (Periods.count (Fin n) g i:ℝ) ≤ (n:ℝ)^ω) →
    0 < k → (k:ℝ) ≤ (n:ℝ)^ω → 0 < W →
    HeavyPower (zone a ξ (10^12*W)) (g^k) r.J (fibres n t) ∨ r.Wide a ξ t W →
    HasCoset a ξ ω t W := by
  filter_upwards [r.inRange,Periods.powerLarge,eventually_ge_atTop 1] with n le long hn
  intro H E _ _ a ξ t k g W ω lo hi cap pos short hw ex
  rcases ex with ⟨j,jp,jl,b⟩|w
  · rw [← pow_mul] at b
    exact ⟨_,_,b,cyclicCase _,long g lo cap (k*j) (Nat.mul_pos pos jp) (le hi short jl)⟩
  exact r.wideCoset a ξ (by exact_mod_cast hn) hw lo w


end Ten.Interval.Row
end

/-!
## Replacing both coset exits by a gain in volume

The initial law needs the upper tuple estimate and a lower bound
only on prescribed ordered pairs. A fixed-letter obstruction is
still reported separately. At a stop the current trace is retained.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Interval.Row

open Ten.Three Ten.Involution Ten.Centres Ten.Markers
universe u
variable {p : Plan} (r : Row p)


theorem afterCoset :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {t : ℕ} {σ : Law H} {ω W : ℝ},
    0.5069 ≤ ω → ω ≤ 0.56 → (n:ℝ)^(2*ω-0.9981) ≤ t → 0 < W →
    σ.inside (a.gauge ξ) (10^12*W) → PairLower σ (Fin n) → Prescribes σ id (Fin n) →
    HasCoset a ξ ω t W → ¬manyFixed a ξ W →
    Abundant (a.gauge ξ) n (10^12*W) t := by
  filter_upwards [orbitGain] with n gain
  intro H E _ _ a ξ t σ ω W lo hi height hw small low mix cos off
  obtain ⟨J,P,thick,cm,long⟩ := cos
  refine gain lo hi height thick cm long ?_ (by positivity)
    (fun _ h => (mem_filter.mp h).2) small low mix
  intro g bound ne
  exact lt_of_not_ge fun f => off ⟨g,by linarith only [bound,hw],ne,f⟩

theorem withGains {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {y w ω : ℝ} {g : H} {σ : Law H}, p.x ≤ y → y ≤ p.Y → 0 < w →
    0.5069 ≤ ω → ω ≤ 0.56 → 2*ω-0.9981 ≤ p.x →
    (∀ i : ℕ, (Periods.count (Fin n) g i:ℝ) ≤ (n:ℝ)^ω) →
    2*r.J*(n:ℝ)^ω*(a.gauge ξ).dist g ≤ r.δ*√w → Reached a ξ p.x w →
    σ.rev = σ → σ.inside (a.gauge ξ) (0.00005*(r.R*√w)) →
    PairLower σ (Fin n) → Prescribes σ id (Fin n) →
    Reached a ξ y (w*(n:ℝ)^(p.charge y+ε)) ∨
      ∃ v : ℝ, ∃ t : ℕ, ∃ W : ℝ, p.x ≤ v ∧ v < y ∧ (n:ℝ)^v = (t:ℝ) ∧
        0 < W ∧ w ≤ W^2 ∧ W^2 ≤ w*(n:ℝ)^(p.charge v+ε) ∧ AtTrace a ξ t (W^2) ∧
        (Hit a ξ p.β W ∨ manyFixed a ξ W ∨ Abundant (a.gauge ξ) n (10^12*W) t) := by
  filter_upwards [r.withMasks.{u} he,r.eitherCoset.{u},afterCoset.{u},eventually_ge_atTop 1]
    with n result cos gain hn
  intro H E _ _ a ξ y w ω g σ start top hw lo hi beginAt cap near ready sym small low mix
  rcases result a ξ start top hw cap near ready sym small mix with done|⟨k,hk,le,_,other⟩
  · exact .inl done
  obtain ⟨v,t,W,left,right,eq,pos,more,price,data,test⟩ := other
  refine .inr ⟨v,t,W,left,right,eq,pos,more,price,(Saved.now data).toTrace,?_⟩
  by_cases fixed : manyFixed a ξ W
  · exact .inr (.inl fixed)
  have e : Hit a ξ p.β W ∨ HasCoset a ξ ω t W := by
    rcases test with h|h|h|h
    · exact .inl h
    · exact .inr (cos a ξ lo hi cap hk le pos (.inl h))
    · exact (fixed h).elim
    exact .inr (cos a ξ lo hi cap hk le pos (.inr h))
  refine e.imp_right fun c => Or.inr (gain a ξ lo hi ?_ pos ?_ low mix c fixed)
  · exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (beginAt.trans left)).trans_eq eq
  intro u hu
  refine (small u hu).trans ?_
  have z := (sqrt_le_sqrt more).trans_eq (sqrt_sq pos.le)
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z r.pos)
    (by norm_num : (0:ℝ) ≤ 0.00005)) (by
      linarith only [mul_le_mul_of_nonneg_right r.small pos.le,pos])


end Ten.Interval.Row
end

#print axioms Ten.Interval.Row.eitherCoset
#print axioms Ten.Interval.Row.afterCoset
#print axioms Ten.Interval.Row.withGains

/-!
# Pricing the volume supplied by the block argument
-/

open Real Filter Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n d t : ℕ} {x y Y ε : ℝ}
theorem markerSize :
    ∀ᶠ n : ℕ in atTop, ∀ {v : ℝ} {t : ℕ}, (n:ℝ)^v ≤ t →
      6*(n:ℝ)^(v+0.001) ≤ (t:ℝ)*(n:ℝ)^(0.00105:ℝ) := by
  filter_upwards [shiftPower (by norm_num : (0.001:ℝ) < 0.00105) 6,
    eventually_ge_atTop 1] with n a hn
  intro v t h
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [rpow_add pn,mul_left_comm]
  exact mul_le_mul h a (by positivity) (Nat.cast_nonneg _)

theorem markerBudget (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ W v : ℝ,
      (8*(10^12*W)*(n:ℝ)^(0.0011:ℝ))^2*(n:ℝ)^(v+0.001-v+ε/2) ≤
      W^2*(n:ℝ)^(0.0032+ε) := by
  filter_upwards [largePower (half_pos he) ((8*10^12)^2),eventually_ge_atTop 1]
    with n a hn
  intro W v
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [mul_pow,← rpow_mul_natCast pn.le,mul_assoc,← rpow_add pn,
    ← mul_assoc (8:ℝ),mul_pow,mul_comm _ (W^2),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right a (rpow_nonneg pn.le _)).trans_eq ?_
  rw [← rpow_add pn]
  congr 1
  push_cast
  ring

end Ten.Reload
end

/-!
## A gain of 0.001 in height for 0.0016 in the radius exponent

This applies to the volume alternative of the accelerated interval,
using the same test vector and the trace at the point of failure.
-/

open Real Filter Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n d t : ℕ} {x y Y ε : ℝ}
universe u
theorem markerAdvance (hx : 0 < x) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Acting L E) (ξ : E)
      {v W : ℝ} {t : ℕ}, x ≤ v → v ≤ 0.49 → (n:ℝ)^v ≤ t → t ≤ n →
      AtTrace ρ ξ t (W^2) → Markers.Abundant (ρ.gauge ξ) n (10^12*W) t →
      Advance ρ ξ (v+0.001) (W^2*(n:ℝ)^(0.0032+ε)) := by
  filter_upwards [advanceVolume.{u} (by norm_num : (0.491:ℝ) < 1/2) (half_pos he),
    markerBudget he,markerSize,initialLevel hx,eventually_ge_atTop 1] with n go cost size base hn
  intro L E _ _ a ξ v W t lo hi low tn tr ab
  obtain ⟨V,card,near⟩ := ab
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have floor := base.trans ((rpow_le_rpow_of_exponent_le np lo).trans low)
  have pay : W^2 ≤ (8*(10^12*W)*(n:ℝ)^(0.0011:ℝ))^2 := by
    have big := one_le_rpow np (show (0:ℝ) ≤ 0.0011 by norm_num)
    rw [mul_pow,← mul_assoc (8:ℝ),mul_pow]
    exact le_trans (le_mul_of_one_le_left (sq_nonneg W) (by norm_num))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ big))
  refine (go a ξ (by linarith : v ≤ v+0.001) (by linarith) (by linarith)
    floor low tn (tr.weaken pay) le_rfl V near ?_).weaken (cost W v)
  exact (rpow_le_rpow_of_exponent_le np (size low)).trans card

end Ten.Reload
end

#print axioms Ten.Reload.markerSize
#print axioms Ten.Reload.markerBudget
#print axioms Ten.Reload.markerAdvance

/-!
# Charging an intermediate exit to a full interval

All prices in this file refer to squared displacement. A fixed
letter exit retains a law at the original height.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Interval

open Ten.Three Ten.Involution Ten.Centres Ten.Reload
universe u
variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting H E} {ξ : E} {w β W z y ε : ℝ} {p : Plan}
theorem Plan.increasing {v : ℝ} (lo : p.x ≤ v) (hi : v ≤ y) : p.charge v ≤ p.charge y :=
  mul_le_mul_of_nonneg_left (log_le_log (div_pos (p.hx.trans_le lo) p.hx)
    (div_le_div_of_nonneg_right hi p.hx.le)) (div_nonneg (log_nonneg p.lowerF) p.positiveC.le)

def FixedExit (a : Acting H E) (ξ : E) (x β w : ℝ) : Prop :=
  Reached a ξ x w ∧ (Hit a ξ β (√w) ∨ manyFixed a ξ (√w))

theorem raiseExit (h : Hit a ξ β W ∨ manyFixed a ξ W) (le : W ≤ z) :
    Hit a ξ β z ∨ manyFixed a ξ z := by
  have q := mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 10^15)
  rcases h with ⟨g,r,k,f⟩ | ⟨g,r,k,f⟩
  · exact .inl ⟨g,r.trans q,k,f⟩
  exact .inr ⟨g,r.trans q,k,f⟩

theorem chargeExit {v : ℝ} (np : 1 ≤ (n:ℝ)) (hw : 0 < w) (hv : p.x ≤ v)
    (up : v ≤ y) (he : 0 < ε) (cost : W^2 ≤ w*(n:ℝ)^(p.charge v+ε/2)) :
    W^2 ≤ w*(n:ℝ)^(p.charge y+ε) := by
  refine cost.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le np ?_) hw.le)
  linarith only [he,Plan.increasing hv up]

theorem chargeMarker {v : ℝ} (np : 1 ≤ (n:ℝ)) (hw : 0 < w) (hv : p.x ≤ v)
    (up : v ≤ y) (cost : W^2 ≤ w*(n:ℝ)^(p.charge v+ε/2)) :
    W^2*(n:ℝ)^(0.0032+ε/2) ≤ w*(n:ℝ)^(p.charge y+ε+0.0032) := by
  refine (mul_le_mul_of_nonneg_right cost (rpow_nonneg (Nat.cast_nonneg n) _)).trans ?_
  rw [mul_assoc,← rpow_add (zero_lt_one.trans_le np)]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le np ?_) hw.le
  linarith only [Plan.increasing hv up]

end Ten.Interval
end

/-!
## Three possible outputs of a complete accelerated interval
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Interval

open Ten.Three Ten.Involution Ten.Centres Ten.Reload
universe u
variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting H E} {ξ : E} {w β W z y ε : ℝ} {p : Plan}
namespace Row

theorem threeExits (r : Row p) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
      {y z w ω : ℝ} {g : H} {σ : Law H}, p.x ≤ y → y ≤ p.Y → z ≤ p.x+0.001 → 0 < w →
      0.5069 ≤ ω → ω ≤ 0.56 → 2*ω-0.9981 ≤ p.x →
      (∀ i : ℕ, (Periods.count (Fin n) g i:ℝ) ≤ (n:ℝ)^ω) →
      2*r.J*(n:ℝ)^ω*(a.gauge ξ).dist g ≤ r.δ*√w → Reached a ξ p.x w →
      σ.rev = σ → σ.inside (a.gauge ξ) (0.00005*(r.R*√w)) →
      Markers.PairLower σ (Fin n) → Prescribes σ id (Fin n) →
      Reached a ξ y (w*(n:ℝ)^(p.charge y+ε)) ∨
      FixedExit a ξ p.x p.β (w*(n:ℝ)^(p.charge y+ε)) ∨
      Advance a ξ z (w*(n:ℝ)^(p.charge y+ε+0.0032)) := by
  filter_upwards [r.withGains.{u} (half_pos he),markerAdvance.{u} p.hx (half_pos he),
    eventually_ge_atTop 1] with n go useVol hn
  intro H E _ _ a ξ y z w ω g σ lo hi endPt hw low high floor cap near tr sy small pair pr
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rcases go a ξ lo hi hw low high floor cap near tr sy small pair pr with hit|stalled
  · refine .inl (hit.weaken (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le np ?_) hw.le))
    linarith
  obtain ⟨v,t,W,start,stop,eq,pos,_,pay,saved,exit⟩ := stalled
  have fv : v ≤ 0.49 := by linarith only [stop,hi,p.hy]
  have tn : t ≤ n := by
    have e := rpow_le_rpow_of_exponent_le np (show v ≤ 1 by linarith)
    rw [eq,rpow_one] at e
    exact_mod_cast e
  have alt : (Hit a ξ p.β W ∨ manyFixed a ξ W) ∨
      Markers.Abundant (a.gauge ξ) n (10^12*W) t := or_assoc.mpr exit
  refine .inr ?_
  rcases alt with fix|ab
  · have cost := chargeExit np hw start stop.le he pay
    have ht := (rpow_le_rpow_of_exponent_le np start).trans_eq eq
    refine .inl ⟨⟨t,ht,tn,saved.weaken cost⟩,raiseExit fix ?_⟩
    exact (sqrt_sq pos.le).ge.trans (sqrt_le_sqrt cost)
  have more := useVol a ξ start fv eq.le tn saved ab
  exact .inr ((more.shorten np (by linarith only [start,endPt])).weaken
    (chargeMarker np hw start stop.le pay))

end Row

end Ten.Interval
end

#print axioms Ten.Interval.Plan.increasing
#print axioms Ten.Interval.raiseExit
#print axioms Ten.Interval.chargeExit
#print axioms Ten.Interval.chargeMarker
#print axioms Ten.Interval.Row.threeExits
