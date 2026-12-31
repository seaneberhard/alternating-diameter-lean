import Ten.IntervalOutcomes

/-! A version of the block estimate for cyclic centralizers only. -/

/-!
# Rounded powers for the block argument

The common allowance for rounding is n to the power 0.00000005.
All lower thresholds on n are independent of the permutation group.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers.Early
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}

structure Large (n D : ℝ) : Prop where
  base : 1 ≤ n
  margin : 10^15 ≤ n^(0.00000005:ℝ)
  price : 0 ≤ D
  small : 8*D ≤ 1e-14*n^(0.00000005:ℝ)

theorem eventuallyLarge (d : 0 ≤ D) : ∀ᶠ n : ℕ in atTop, Large n D := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(0.00000005:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (0.00000005:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,lim.eventually (eventually_ge_atTop (10^15:ℝ)),
    lim.eventually (eventually_ge_atTop (8*D*10^14))] with n hn h l
  exact ⟨by exact_mod_cast hn,h,d,by linarith only [l]⟩

structure Band (n : ℝ) (k : ℕ) (x y : ℝ) : Prop where
  lo : n^x ≤ k
  hi : (k:ℝ) ≤ n^y

variable {x y a b : ℝ}

theorem Large.pos (h : Large n D) : 0 < n := zero_lt_one.trans_le h.base

theorem Large.absorb (h : Large n D) {c : ℝ} (small : c ≤ (10:ℝ)^15)
    (le : x+0.00000005 ≤ y) : c*n^x ≤ n^y := by
  refine (mul_le_mul_of_nonneg_right (small.trans h.margin)
    (rpow_nonneg h.pos.le x)).trans ?_
  rw [← rpow_add h.pos,add_comm]
  exact rpow_le_rpow_of_exponent_le h.base le

theorem rounded (h : Large n D) (hx : 0 ≤ x) :
    Band n ⌈n^x⌉₊ x (x+0.00000005) := by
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

end Ten.Markers.Early
end

/-!
## Sizes of blocks, probes and classes
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers.Early
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}

structure Sizes (n ω t : ℝ) (B k m r q u : ℕ) : Prop where
  lower : 0.5 ≤ ω
  upper : ω ≤ 0.56
  height : n^(2*ω-0.9999905) ≤ t
  block : Band n B (0.999999-ω) (0.99999905-ω)
  number : Band n k (2*ω-0.999997) (2*ω-0.99999695)
  tries : Band n m 0.00000055 0.0000006
  keep : Band n r 0.0000004 0.00000045
  cutoff : Band n q 0.85 0.85000005
  letters : Band n u (1e-13*t) (2e-13*t)

theorem Large.initial (h : Large n D) (lo : 0.5 ≤ ω)
    (height : n^(2*ω-0.9999905) ≤ t) : 10^15 ≤ t :=
  h.margin.trans ((rpow_le_rpow_of_exponent_le h.base (by linarith only [lo])).trans height)

theorem makeSizes (h : Large n D) (lo : 0.5 ≤ ω) (hi : ω ≤ 0.56)
    (height : n^(2*ω-0.9999905) ≤ t) :
    Sizes n ω t ⌈n^(0.999999-ω)⌉₊ ⌈n^(2*ω-0.999997)⌉₊
      ⌈n^(0.00000055:ℝ)⌉₊ ⌈n^(0.0000004:ℝ)⌉₊ ⌈n^(0.85:ℝ)⌉₊ ⌈n^(1e-13*t)⌉₊ := by
  have big := h.initial lo height
  refine ⟨lo,hi,height,?_,?_,?_,?_,?_,?_⟩
  · exact (rounded h (show 0 ≤ 0.999999-ω by linarith only [hi])).relax h.base le_rfl
      (by linarith)
  · exact (rounded h (show 0 ≤ 2*ω-0.999997 by linarith only [lo])).relax h.base le_rfl
      (by linarith)
  · exact (rounded h (by norm_num : 0 ≤ (0.00000055:ℝ))).relax h.base le_rfl (by norm_num)
  · exact (rounded h (by norm_num : 0 ≤ (0.0000004:ℝ))).relax h.base le_rfl (by norm_num)
  · exact (rounded h (by norm_num : 0 ≤ (0.85:ℝ))).relax h.base le_rfl (by norm_num)
  exact (rounded h (show 0 ≤ 1e-13*t by linarith only [big])).relax h.base le_rfl
    (by linarith only [big])

variable (h : Large n D) (s : Sizes n ω t B k m r q u)
include h s

theorem probeSize : Band n (k*B) (ω+0.000002) (ω+0.0000021) :=
  (s.number.mul h.pos s.block).relax h.base (by linarith) (by linarith)

theorem probeArea : Band n (k*B*B) 1.000001 1.00000115 :=
  ((probeSize h s).mul h.pos s.block).relax h.base (by linarith) (by linarith)

theorem areaSquared : n ≤ ((k*B:ℕ):ℝ)*(k*B:ℕ) := by
  have p := probeSize h s
  have z := ((p.mul h.pos p).relax (b:=ω+ω+1) h.base
    (show 1 ≤ ω+0.000002+(ω+0.000002) by linarith only [s.lower]) (by linarith)).lo
  rwa [rpow_one,Nat.cast_mul] at z

end Ten.Markers.Early
end

/-!
## Growth of the agreement set and losses from repeated blocks
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers.Early
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}
variable (h : Large n D) (s : Sizes n ω t B k m r q u)
include h s

theorem areaGain :
    n^(0.0000005:ℝ) ≤ 1e-14/4*(k*B:ℕ)*B/n := by
  rw [le_div_iff₀ h.pos]
  have a := (probeArea h s).lo
  rw [Nat.cast_mul] at a
  have e : n^(0.0000005:ℝ)*n = n^(1.0000005:ℝ) := by
    rw [show (1.0000005:ℝ)=0.0000005+1 by norm_num,rpow_add h.pos,rpow_one]
  rw [e]
  have b := h.absorb (by norm_num : (4*10^14:ℝ) ≤ 10^15)
    (by norm_num : (1.0000005:ℝ)+0.00000005 ≤ 1.000001)
  linarith only [b,a]

theorem lossOne :
    n^(0.00000005:ℝ)*((((k*B:ℕ):ℝ)*q/n)*B/n) ≤ 1 := by
  have z := (probeArea h s).mul h.pos s.cutoff
  have b := mul_le_mul_of_nonneg_left z.hi (rpow_nonneg h.pos.le (0.00000005:ℝ))
  rw [← rpow_add h.pos,Nat.cast_mul,Nat.cast_mul (k*B)] at b
  have f := b.trans (rpow_le_rpow_of_exponent_le h.base
    (by norm_num : (0.00000005:ℝ)+(1.00000115+0.85000005) ≤ 2))
  rw [rpow_two] at f
  have np := h.pos
  field_simp
  linarith only [f]

theorem lossTwo :
    n^(0.00000005:ℝ)*((q:ℝ)/n) ≤ 1 := by
  rw [← mul_div_assoc,div_le_iff₀ h.pos,one_mul]
  refine (mul_le_mul_of_nonneg_left s.cutoff.hi (rpow_nonneg h.pos.le _)).trans ?_
  rw [← rpow_add h.pos]
  exact (rpow_le_rpow_of_exponent_le h.base
    (by norm_num : (0.00000005:ℝ)+0.85000005 ≤ 1)).trans_eq (rpow_one n)

theorem areaLoss :
    D*((((k*B:ℕ):ℝ)*q/n)*B/n+2*((q:ℝ)/n)) ≤ 1e-14 := by
  have np := h.pos
  let x := (((k*B:ℕ):ℝ)*q/n)*B/n+2*((q:ℝ)/n)
  have dd := mul_le_mul_of_nonneg_right h.small (show 0 ≤ x by unfold x;positivity)
  unfold x at dd
  linarith only [dd,lossOne h s,lossTwo h s]

theorem finishSize :
    (q:ℝ) ≤ (k*B:ℕ)*(n^(0.0000005:ℝ))^(2000000:ℕ) := by
  have z := (probeSize h s).pos h.pos
  have p : (1:ℝ) ≤ (k*B:ℕ) := by exact_mod_cast (show 1 ≤ k*B from z)
  refine s.cutoff.hi.trans ?_
  rw [← rpow_mul_natCast h.pos.le]
  refine le_trans ?_ (le_mul_of_one_le_left (rpow_nonneg h.pos.le _) p)
  exact rpow_le_rpow_of_exponent_le h.base (by norm_num)

end Ten.Markers.Early
end

/-!
# Enough independent positions and enough room in the domain
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers.Early
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}

theorem Large.enough (h : Large n D) : 10^15 ≤ n :=
  h.margin.trans ((rpow_le_rpow_of_exponent_le h.base
    (by norm_num : (0.00000005:ℝ) ≤ 1)).trans_eq (rpow_one n))

variable (h : Large n D) (s : Sizes n ω t B k m r q u)
include h s

theorem rate :
    (r:ℝ) < m*(1e-14/(2*n^(0.00000005:ℝ))) := by
  have np := h.pos
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  have p := mul_le_mul_of_nonneg_right s.keep.hi (rpow_nonneg np.le (0.00000005:ℝ))
  rw [← rpow_add np] at p
  have t := h.absorb (by norm_num : (4*10^14:ℝ) ≤ 10^15)
    (by norm_num : ((0.00000045:ℝ)+0.00000005)+0.00000005 ≤ 0.00000055)
  linarith only [p,t,s.tries.lo,rpow_pos_of_pos np ((0.00000045:ℝ)+0.00000005)]

theorem room {V : ℕ} (v : 1e-13*n ≤ V) : q + k*B ≤ V := by
  have b := (probeSize h s).hi
  have a := h.absorb (by norm_num : (10^14:ℝ) ≤ 10^15)
    (show ω+0.0000021+0.00000005 ≤ 1 by linarith only [s.upper])
  have c := h.absorb (by norm_num : (10^14:ℝ) ≤ 10^15)
    (by norm_num : (0.85000005:ℝ)+0.00000005 ≤ 1)
  rw [rpow_one] at a c
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_add]
  linarith only [a,b,c,v,h.pos,s.cutoff.hi]

theorem pinsCheap : (m:ℝ)*k ≤ 1e-15*t := by
  have v := (s.tries.mul h.pos s.number).hi
  rw [Nat.cast_mul] at v
  have e := h.absorb (by norm_num : (10^15:ℝ) ≤ 10^15)
    (show 0.0000006+(2*ω-0.99999695)+0.00000005 ≤ 2*ω-0.9999905 by linarith)
  linarith only [e,v,s.height]

theorem choices {N W l : ℕ} (limit : (l:ℝ) ≤ 2000000) (eq : n = (N:ℝ)) (size : n^(1e-6*t) < W) :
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

end Ten.Markers.Early
end

/-!
## Reading the resulting number of words

There are at least n^0.0000004 retained positions. The loss of the
constant in the exponent of the number of choices per position
fits in the difference between 0.0000004 and 0.0000003.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers.Early
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}
variable (h : Large n D) (s : Sizes n ω t B k m r q u)
include h s

theorem wordCount : n^(t*n^(0.0000003:ℝ)) ≤ (↑(u^r):ℝ) := by
  have z := (rpow_pos_of_pos h.pos _).trans_le s.height
  have p := h.absorb (by norm_num : (10^13:ℝ) ≤ 10^15)
    (by norm_num : (0.0000003:ℝ)+0.00000005 ≤ 0.0000004)
  have b := mul_le_mul_of_nonneg_left (p.trans s.keep.lo) z.le
  rw [Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (rpow_nonneg h.pos.le _) s.letters.lo r)
  rw [← rpow_mul_natCast h.pos.le]
  apply rpow_le_rpow_of_exponent_le h.base
  linarith only [b]

theorem length {H : ℝ} (hh : 0 ≤ H) :
    (r:ℝ)*(8*H) ≤ 8*H*n^(0.00000055:ℝ) := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (s.keep.hi.trans
    (rpow_le_rpow_of_exponent_le h.base (by norm_num))) (by positivity)

theorem priceAll {N V W : ℕ} (eq : n = (N:ℝ)) (v : 1e-13*n ≤ V)
    (size : n^(1e-6*t) < W) :
    Budget N B k m r u q 2000000 V W 1e-14 D (n^(0.00000005:ℝ)) (n^(0.0000005:ℝ)) := by
  subst n
  have c := choices h s (l:=2000000) (by norm_num) rfl size
  refine ⟨by norm_num,h.price,rpow_pos_of_pos h.pos _,h.small,?_,rate h s,
    s.tries.pos h.pos,s.letters.pos h.pos,room h s v,c.1,c.2,
    one_le_rpow h.base (by norm_num),finishSize h s,areaSquared h s,
    areaGain h s,areaLoss h s⟩
  linarith only [v,h.enough]

theorem fits : 2*(B:ℝ) ≤ n^(1-ω-0.0000005) := by
  refine le_trans (mul_le_mul_of_nonneg_left s.block.hi (by norm_num : (0:ℝ) ≤ 2)) ?_
  exact h.absorb (by norm_num) (by linarith)

end Ten.Markers.Early
end

/-!
## Applying the block lemma at a trace height
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers.Early
open Ten.Three

open Real Filter
variable {n ω t D : ℝ} {B k m r q u : ℕ}
open Ten.Centres Ten.Involution

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {P J : Subgroup G} {S : Finset G} {σ : Law G} {H : ℝ} {d : Law.Gauge G}

def Copies (d : Law.Gauge G) (n H t : ℝ) :=
  ∃ V : Finset G, n^(t*n^(0.0000003:ℝ)) ≤ V.card ∧
    ∀ g ∈ V, d.dist g ≤ 8*H*n^(0.00000055:ℝ)

theorem cosetVolume (eq : n = (Fintype.card X:ℝ)) (h : Large n D)
    (lo : 0.5 ≤ ω) (hi : ω ≤ 0.56) (height : n^(2*ω-0.9999905) ≤ t)
    (thick : Thick S J (n^(1e-6*t))) (cm : Centralizes J P)
    (T : Finset X) (many : 1e-12*n ≤ T.card)
    (big : ∀ x ∈ T, n^(1-ω-0.0000005) ≤ (patch P x).card)
    (off : ∀ a, d.dist a ≤ 2*H → a ≠ 1 → (fixedCount X a:ℝ) < n^(0.85:ℝ))
    (hh : 0 ≤ H) (near : ∀ g ∈ S, d.dist g ≤ H)
    (short : σ.inside d H) (low : PairLower σ X) (mix : Spread σ id X D) :
    Copies d n H t := by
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

end Ten.Markers.Early
end

/-!
## Two applications to cosets

A single estimate handles both the abelian and the centralizer
cases. The latter is stated in terms of the orbits of the power.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers.Early
open Ten.Three

open Real Filter Ten.Involution Ten.Centres

def LongPatches {n : ℕ} {H : Subgroup (Perm (Fin n))} (P : Subgroup H) (ω : ℝ) :=
  1e-12*(n:ℝ) ≤ ((univ.filter fun x : Fin n =>
    (n:ℝ)^(1-ω-0.0000005) ≤ (patch P x).card).card:ℝ)

theorem orbitGain :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {P J : Subgroup H}
    {σ : Law H} {d : Law.Gauge H} {R t ω : ℝ} {S : Finset H},
    0.5 ≤ ω → ω ≤ 0.56 → (n:ℝ)^(2*ω-0.9999905) ≤ t →
    Thick S J ((n:ℝ)^(1e-6*t)) → Centralizes J P → LongPatches P ω →
    (∀ g, d.dist g ≤ 2*R → g ≠ 1 → (fixedCount (Fin n) g:ℝ) < (n:ℝ)^(0.85:ℝ)) →
    0 ≤ R → (∀ g ∈ S, d.dist g ≤ R) → σ.inside d R →
    PairLower σ (Fin n) → Prescribes σ id (Fin n) → Copies d n R t := by
  filter_upwards [eventuallyLarge (D:=mapCost) (by unfold mapCost;positivity)] with n h
  intro H P J σ d R t ω S lo hi height big cm cover off hh near short low mix
  unfold LongPatches at cover
  exact cosetVolume (X:=Fin n) (by rw [Fintype.card_fin]) h lo hi height big cm _ cover
    (fun _ hx => (mem_filter.mp hx).2) off hh near short low mix.spread

end Ten.Markers.Early
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Ten.Periods
open MulAction Ten.Markers Ten.Three Ten.Involution Equiv

open Ten.Markers.Early

variable {n k : ℕ} {H : Subgroup (Perm (Fin n))} {ω : ℝ}

theorem longPatchesFromShort (g : H)
    (small : ((univ.filter fun x : Fin n =>
      period g x ≤ ⌊(n:ℝ)^(1-ω-0.0000005)⌋₊).card:ℝ) ≤ (n:ℝ)/2) :
    LongPatches (Subgroup.zpowers g) ω := by
  let L := (n:ℝ)^(1-ω-0.0000005)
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

theorem earlyPowers :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} (g : H) {ω : ℝ},
      0.5 ≤ ω → (∀ j : ℕ, (count (Fin n) g j:ℝ) ≤ (n:ℝ)^ω) →
      ∀ k : ℕ, 0 < k → k ≤ n → LongPatches (Subgroup.zpowers (g^k)) ω := by
  filter_upwards [uniformFactors (by norm_num : 0 < (0.00000005:ℝ))
    (by norm_num : 0 < (2:ℝ)),Ten.Markers.Early.eventuallyLarge (D:=0) le_rfl] with n divs big
  intro H g ω lo cap k hk kn
  have np := big.pos
  let L := ⌊(n:ℝ)^(1-ω-0.0000005)⌋₊
  have hl : (L:ℝ) ≤ (n:ℝ)^(1-ω-0.0000005) := Nat.floor_le (by positivity)
  have ln : (L:ℝ) ≤ n := hl.trans ((rpow_le_rpow_of_exponent_le big.base
    (show 1-ω-0.0000005 ≤ 1 by linarith only [lo])).trans_eq (rpow_one _))
  have bound (j : ℕ) (hj : j ∈ Icc 1 L) :
      (fixedCount (Fin n) (g^(k*j)):ℝ) ≤ (n:ℝ)^(0.00000005:ℝ)*(n:ℝ)^ω := by
    obtain ⟨jp,jl⟩ := mem_Icc.mp hj
    have top : (↑(k*j):ℝ) ≤ (n:ℝ)^(2:ℝ) := by
      rw [rpow_two,pow_two,Nat.cast_mul]
      exact mul_le_mul (Nat.cast_le.mpr kn) ((Nat.cast_le.mpr jl).trans ln)
        (by positivity) (by positivity)
    exact (fixedByPeriods g (Nat.mul_pos hk jp) cap).trans
      (mul_le_mul_of_nonneg_right (divs _ top) (by positivity))
  apply longPatchesFromShort
  refine (tooShort g k L bound).trans ?_
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
  rw [← rpow_add np,← rpow_add np]
  have z := big.absorb (by norm_num : (2:ℝ) ≤ 10^15)
    (show 1-ω-0.0000005+(0.00000005+ω)+0.00000005 ≤ 1 by linarith)
  rw [rpow_one] at z
  linarith only [z]

end Ten.Periods
end

#print axioms Ten.Markers.Early.orbitGain
#print axioms Ten.Periods.earlyPowers
