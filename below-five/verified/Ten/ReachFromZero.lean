import Ten.PositiveTransfer

section
/-!
# Dropping the distinct-word test when only three-point accuracy is required
-/
open Equiv Finset Ten.Three Ten.Retained Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Passage
namespace Seed
open Ten.Inspection

variable {n m k t T A J N r K j c B : ℕ}
    {H : Subgroup (Perm (Fin n))} {p q : Law H} {h : Perm (Fin n)}
    {V : Finset (Fin n)} {d : ℕ → Bool} {δ : ℝ}

variable {S W : ℕ} {f : ℝ}
variable {η : ℝ}


def firstLoss (n t J T k r : ℕ) := (excess n t T + 2*lost n t J T k r)/(1/16)

theorem drawBare (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (ne : h ≠ 1) (h2 : Single J (h*h))
    (d : ℕ → Bool) (r : ℕ)
    (space : 4*(expanded r k)*t ≤ T)
    (cap : 2*t*(T+1) ≤ n) (pos : 1 ≤ t) (len : t*digits n ≤ k)
    (small : S ≤ T) (windows : 4*(N*expanded r k) ≤ S)
    (size : 12*(3*j+2) ≤ K) (budget : 1+2*(3*j+2) ≤ W)
    (blocks : c*(K+1) ≤ k) (hp : 0 < δ) :
    prob (pair p q) (fun w => ¬GoodDraw N k K W t 0 w h d r δ) ≤
      firstLoss n t J T k r + pairCost n S J N k r j c K δ := by
  have weak := typical a b ht hA ne h2 d r (positive k) space cap pos len (by norm_num : (0:ℝ)<1/16)
  have strong := allPairs (allowLess a small) (allowLess b small) (by omega)
    hA h2 windows size budget blocks hp d
  refine (probUnion _ ?_).trans (add_le_add weak strong)
  intro w bad
  by_cases cap₀ : hs (retainedMatrix colours h d r (positive k) t w) ≤ 1+1/16
  · right
    intro pairs
    refine bad ⟨⟨cap₀,?_⟩,pairs⟩
    intro s u v _
    funext i
    have p := i.isLt
    simp [depth] at p
  exact .inl (lt_of_not_ge cap₀)

def charge (h : Perm (Fin n)) (t T J S N k r j c K : ℕ) (δ η : ℝ) :=
  (firstLoss n t J T k r + pairCost n S J N k r j c K δ) +
    (tinyRate J S r K (exposedCap n S) / η + pinsLoss h S J r K)

theorem control (a : Precise p A T) (b : Precise q A T)
    (ht : T+1 < n) (hA : 2 ≤ A) (ne : h ≠ 1) (h2 : Single J (h*h))
    (d : ℕ → Bool) (r : ℕ)
    (space : 4*(expanded r k)*t ≤ T)
    (cap : 2*t*(T+1) ≤ n) (pos : 1 ≤ t) (len : t*digits n ≤ k)
    (small : S ≤ T) (windows : 4*(N*expanded r k) ≤ S)
    (size : 12*(3*j+2) ≤ K) (budget : 1+2*(3*j+2) ≤ W)
    (blocks : c*(K+1) ≤ k) (hp : 0 < δ) (he : 0 < η)
    (fit : 3+2*pinLengthAt r+2*tourSize r K ≤ S)
    (price : 5+4*pinLengthAt r ≤ S)
    (nn : 0 ≤ lowerFixed h (exposedCap n S))
    (limit : missed J S (pinLengthAt r) (exposedCap n S) ≤ 1)
    (some : 0 < (stalls h).card) :
    prob (pair p q) (fun w => ¬GoodStage N k K W t 0 w h d r δ η) ≤
      charge h t T J S N k r j c K δ η := by
  have reg := drawBare a b ht hA ne h2 d r space cap pos len small windows
    size budget blocks hp
  have al := allowLess a small
  have bl := allowLess b small
  have ts : S+1 < n := by omega
  have cut := minorLoss (r:=r) (K:=K) al bl ts hA h2 (by omega) he d
  have pin := pinLoss al bl ts hA h2 d fit price nn limit some
  let fail (w : H × H) := (n:ℝ)*η < (minors w h d r K).card ∨
    ((newPins (jump colours true h w) (nested colours h d w r)
      (nested colours h d w (r+1)) K).card:ℝ) < guarantee h
  have z : prob (pair p q) fail ≤ tinyRate J S r K (exposedCap n S)/η + pinsLoss h S J r K :=
    (probUnion _ (fun _ e => e)).trans (add_le_add cut pin)
  refine (probUnion _ ?_).trans (add_le_add reg z)
  intro w bad
  by_cases ok : GoodDraw N k K W t 0 w h d r δ
  · right
    by_contra e
    exact bad ⟨ok,le_of_not_gt (fun a => e (.inl a)),le_of_not_gt (fun b => e (.inr b))⟩
  exact .inl ok



end Seed

end Ten.Passage
end

/-!
## From a trace on 300 letters to precision on three, without volume growth
-/
open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

open Filter Real
universe v


def localCost (n k N : ℕ) (R : ℝ) :=
  2*(runs n 2:ℝ)*(4*((digits n*300:ℕ)*(4*k*R+N*(4*k*R)))^2)

theorem direct {k N W : ℕ} [NeZero N] {e : Fin m ↪ Fin n}
    {w : H × H} {z : Perm (Fin n)}
    {d : ℕ → Bool} {r : ℕ} {a b : G} {δ : ℝ} (φ : G →* L)
    (ρ : Acting G E) (ξ : E)
    (ok : GoodDraw N k K W 300 0 w z d r δ) (res : Restricts φ e)
    (wide : ∀ x, K < (patch (generatedPair a.val b.val) (e x)).card)
    (base : 600 ≤ m)
    (av : a.val = jump colours true z w) (bv : b.val = nested colours z d w r)
    (pos : 0 ≤ R) (ha : (ρ.gauge ξ).dist a ≤ R) (hb : (ρ.gauge ξ).dist b ≤ R)
    (fit : (300:ℝ)^2*((W:ℝ)/N+δ) ≤ 1/16) :
    ∃ p : Law G, p.rev = p ∧ Precise (p.map φ) 2 3 ∧ ρ.rmsSq ξ p ≤ localCost m k N R := by
  have wa (x : Fin m) : Wide (four a.val b.val) (e x) K :=
    (wideOn a.val b.val (e x) K).mpr (wide x)
  have fg := @PairControl.few n m k N r K W H z d δ G a b e w ok.pairs av bv wa
  have h := fg.prepare.starts res av bv ok.localTest.cap (by simpa only [Nat.cast_ofNat] using fit)
    le_rfl (by omega) pos ha hb (stoppedCost pos ha hb (positive k))
  exact h.precision (by omega) (by omega) le_rfl base 2

theorem localScale (n k N : ℕ) (R : ℝ) :
    localCost n k N R = localCost n k N 1*R^2 := by
  unfold localCost
  ring

theorem localMono {k N : ℕ} (le : m ≤ n) (R : ℝ) :
    localCost m k N R ≤ localCost n k N R := by
  rw [localScale,localScale n]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have a : digits m ≤ digits n :=
    Nat.add_le_add_right (Nat.log_mono_right le) _
  have b : runs m 2 ≤ runs n 2 := Nat.mul_le_mul_left _ a
  unfold localCost
  gcongr


end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.drawBare
#print axioms Ten.Passage.Seed.control
#print axioms Ten.Passage.Seed.direct
#print axioms Ten.Passage.Seed.localMono
end

section
/-!
# A single-letter leaf obtained from the shorter inspection
-/
open Equiv Finset Ten.Three Ten.Reload Ten.Inspection Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

open Filter Real
universe v


def leafFactor (n k N : ℕ) := 96*√(localCost n k N 1)

theorem leafNN (n k N : ℕ) : 0 ≤ leafFactor n k N := by unfold leafFactor; positivity

theorem leaf (I : Type*) {k N W : ℕ} [NeZero N]
    {w : H × H} {h : Perm (Fin n)} {d : ℕ → Bool} {j : ℕ} {a b : H} {δ η : ℝ}
    (ok : GoodStage N k K W 300 0 w h d j δ η) (frac : η ≤ 1/100)
    (base : 1200 ≤ n) (av : a.val = jump colours true h w) (bv : b.val = nested colours h d w j)
    (pos : 0 ≤ R) (ha : (ρ.gauge ξ).dist a ≤ R) (hb : (ρ.gauge ξ).dist b ≤ R)
    (fit : (300:ℝ)^2*((W:ℝ)/N+δ) ≤ 1/16) (stores : 2*(capacity K+1) ≤ n) :
    Leaf I ρ ξ (places w h d K j) 1 (leafFactor n k N * R) (leafCap K n) := by
  let A := jump colours true h w
  let B := nested colours h d w j
  have led : generatedPair A B ≤ H := pairLe (by unfold A;rw [←av];exact a.prop) (by unfold B;rw [←bv];exact b.prop)
  let ι := Subgroup.inclusion led
  let σ := pullAction ρ ι
  have ca : (σ.gauge ξ).dist (Ten.Transport.first A B) ≤ R := by
    have e : ι (Ten.Transport.first A B) = a := Subtype.ext av.symm
    change (ρ.gauge ξ).dist (ι _) ≤ R
    rwa [e]
  have cb : (σ.gauge ξ).dist (Ten.Transport.second A B) ≤ R := by
    have e : ι (Ten.Transport.second A B) = b := Subtype.ext bv.symm
    change (ρ.gauge ξ).dist (ι _) ≤ R
    rwa [e]
  have large (i) : K < (patch (generatedPair A B) (number (major A B K) i)).card :=
    memMajor.mp (numbered _ _)
  have many := placesSize ok frac
  obtain ⟨p,_,hp,price⟩ := direct (a:=Ten.Transport.first A B) (b:=Ten.Transport.second A B)
    (fullAction (invariantMajor A B K)) σ ξ ok.draw (realizes _) large
      (by change 600 ≤ (places w h d K j).card; omega) rfl rfl pos ca cb fit
  have top : (places w h d K j).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have mm : 2 ≤ (places w h d K j).card := by omega
  have room : (capacity K+1)*1 ≤ (places w h d K j).card := by omega
  have rr : 3*1 ≤ (places w h d K j).card := by omega
  have r0 : 0 ≤ localCost n k N 1 := by unfold localCost; positivity
  have cost := price.trans (localMono top R)
  rw [localScale n] at cost
  have cost' : σ.rmsSq ξ p ≤ (√(localCost n k N 1)*R)^2 := by
    rwa [mul_pow,sq_sqrt r0]
  unfold leafFactor
  rw [mul_assoc]
  exact leafOfSpread I led (ofPrecision hp mm (by decide))
    cost' (by positivity) many room rr (by omega)


end Seed

end Ten.Passage
end

/-!
## The initial ladder needs no volume estimate on its leaf groups
-/
open Ten.Inspection Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R C γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

variable {q : Scale} {ℓ i j : ℕ} {A : ℕ → Finset (Fin n)} {p : Shape}

open Real Filter

variable {δ η ε : ℝ} {N k D W Z : ℕ} {w : H × H}
    {a b : H} {h : Perm (Fin n)} {u : ℕ → Bool}

universe v


structure Room (q : Scale) (N K W : ℕ) (h : Perm (Fin n)) (δ η : ℝ) : Prop where
  frac : η ≤ 1/100
  one : 1 ≤ K
  start : 1200 ≤ n
  fit : (300:ℝ)^2*((W:ℝ)/N+δ) ≤ 1/16
  width : q.width = 1
  stores : 2*(capacity K+1) ≤ n
  cap : leafCap K n ≤ q.cap
  slots : (q.slots q.count:ℝ) ≤ guarantee h
  missing : n*η ≤ q.missing

theorem ladder (room : Room q N K W h δ η) [NeZero N]
    (ok : AllStages N k K W 300 0 w h u ℓ δ η)
    (cost : NestedCost ρ ξ w h u ℓ R q.rate) :
    Ladder ℕ ρ ξ q (places w h u K) ℓ (leafFactor n k N*R) := by
  refine ⟨mul_nonneg (leafNN ..) cost.1,?_,fun j _ => nextPlaces ..,
    fun j hj => available (ok j hj.le) room.one room.slots,
    fun j hj => (shortDifference (ok (j+1) hj)).trans room.missing⟩
  intro j hj
  obtain ⟨a,c,ha,hc,da,dc⟩ := cost.2 j hj
  have r0 := mul_nonneg cost.1 (pow_nonneg q.rate0 j)
  have l := leaf (ρ:=ρ) (ξ:=ξ) ℕ (ok j hj) room.frac room.start ha hc r0 da dc
    room.fit room.stores
  rw [room.width,mul_assoc]
  exact l.more (mul_nonneg (leafNN ..) r0) le_rfl room.cap

theorem ball {X Y : ℝ} (room : Room q N K W h δ η) [NeZero N]
    (supply : Supply q ℓ X Y) (fits : s ≤ q.slots q.count) (half : 2*s ≤ n)
    (err : 4*q.steps*q.loss*q.count*Y ≤ m) (many : Z*(2^s*n^m) ≤ (n/3)^s)
    (ok : AllStages N k K W 300 0 w h u ℓ δ η)
    (cost : NestedCost ρ ξ w h u ℓ R q.rate) :
    ∃ L : Finset H, Z ≤ L.card ∧ ∀ g ∈ L,
      (ρ.gauge ξ).dist g ^ 2 ≤ 8*(leafFactor n k N*R*q.count*X)^2 := by
  have all := ladder room ok cost
  have hn : 0 < n := lt_of_lt_of_le (by decide) room.start
  have z := placesSize (ok 0 (Nat.zero_le _)) room.frac
  refine (all.finiteNames hn s).book supply hn fits (by omega) err le_rfl (many.trans ?_)
  exact Nat.pow_le_pow_left (by omega) _


end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.leaf
#print axioms Ten.Passage.Seed.ladder
#print axioms Ten.Passage.Seed.ball
end

section
/-!
# A fixed alphabet for the first increases of height
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}
def base (ℓ : ℕ) : ℕ := 2^ℓ

theorem basePos (ℓ) : 0 < base ℓ := pow_pos (by decide) _

theorem pathBound {z : ℕ → ℝ} {g : ℝ}
    (lo : ∀ j, 0 ≤ z j*g) (up : ∀ j < 256, z j*g ≤ (2:ℝ)^k)
    (x : Fin ℓ → Fin (255+1)) :
    weight z g (Sample.code x) ≤ (base ℓ:ℝ)^k := by
  unfold base
  push_cast
  rw [← pow_mul,mul_comm, pow_mul]
  induction ℓ with
  | zero => simp [Sample.code,weight]
  | succ ℓ ih =>
    rw [Sample.codeStep,weight,pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih _) (lo _)).trans
      (mul_le_mul_of_nonneg_right (up _ (x 0).isLt) (by positivity))

theorem simplePrice (j : ℕ) (h : j < 256) : f j * √3 ≤ (2:ℝ)^260 := by
  have d₀ : d ≤ 2 := by nlinarith [d2,d_pos]
  have v : √(3:ℝ) ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have w : d^j ≤ (2:ℝ)^256 := (pow_le_pow_left₀ d_pos.le d₀ _).trans
    (pow_le_pow_right₀ (by norm_num) h.le)
  have p : f j ≤ 3*(2:ℝ)^256 := by
    unfold f
    exact (sub_le_self _ d_pos.le).trans
      (mul_le_mul (by linarith) w (pow_nonneg d_pos.le _) (by norm_num))
  exact (mul_le_mul p v (by positivity) (by positivity)).trans (by
    rw [show 260=256+4 by decide,pow_add]
    linarith only [show 0 ≤ (2:ℝ)^256 by positivity])

theorem alphabet {q : Scale} (rate : q.rate = √3) (count : q.count = base ℓ ^ 8)
    (steps : q.steps = 256*ℓ) :
    Supply q ℓ ((base ℓ:ℝ)^260) ((base ℓ:ℝ)^8) := by
  let X := Fin ℓ → Fin (255+1)
  refine ⟨by rw [rate];exact rateOne,by rw [count];exact pow_pos (basePos _) _,
    (univ : Finset X).image Sample.code,Sample.collection _ steps.ge,?_,?_,?_⟩
  · rw [card_image_of_injective _ Sample.injective,card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,count,base,← pow_mul,mul_comm,pow_mul]
    exact le_rfl
  · intro j a
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    rw [rate]
    exact pathBound (fun i => mul_nonneg (zero_le_one.trans (f_ge i)) (by positivity))
      simplePrice x
  · intro j a
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    apply pathBound (fun j => by unfold bErr; positivity) _ x
    intro j h
    rw [bErr,mul_one]
    norm_num
    exact_mod_cast h


end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.simplePrice
#print axioms Ten.Passage.Seed.alphabet
end

section
/-!
# Fixed constants in the short test
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}
structure Settings where
  K : ℕ
  W : ℕ
  N : ℕ
  C : ℕ
  B : ℕ
  F : ℕ
  δ : ℝ
  memories : 12*(3*100+2) ≤ K
  budget : 1+2*(3*100+2) ≤ W
  positive : 0 < N
  tolerance : 0 < δ
  accuracy : (300:ℝ)^2*((W:ℝ)/N+δ) ≤ 1/16
  decay : Reader.rate K ^ C ≤ 1/(2:ℝ)^8
  blocks : C*(K+1) ≤ B
  length : 300 ≤ B
  space : 4*(B*2)*300 ≤ F
  windows : 4*(N*(B*2)) ≤ F
  size : 5+4*2+2*(2*(K.factorial*2)) ≤ F

theorem settings : Nonempty Settings := by
  have supply (K W : ℕ) (hk : 12*(3*100+2) ≤ K) (hw : 1+2*(3*100+2) ≤ W) :
      Nonempty Settings := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (Reader.rateNN K) (Reader.rateLT K)
    obtain ⟨C,hc⟩ := (t.eventually_le_const (by norm_num : (0:ℝ) < 1/2^8)).exists
    let B := C*(K+1)+300
    let N := (32*300^2)*W
    have wp : 0 < W := by omega
    have acc : (300:ℝ)^2*((W:ℝ)/N+1/(32*300^2)) ≤ 1/16 := by
      unfold N
      push_cast
      have nn : (W:ℝ) ≠ 0 := by positivity
      field_simp
      norm_num
    let F := 4*(B*2)*300 + 4*(N*(B*2)) + (5+4*2+2*(2*(K.factorial*2)))
    exact ⟨⟨K,W,N,C,B,F,1/(32*300^2),hk,hw,by unfold N; positivity,by norm_num,
      acc,hc,Nat.le_add_right _ _,Nat.le_add_left _ _,
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
      (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),Nat.le_add_left _ _⟩⟩
  exact supply _ _ le_rfl le_rfl

namespace Settings
variable (s : Settings)

def width (n : ℕ) := s.B*digits n
def blocksN (n : ℕ) := s.C*digits n
def tests (n ℓ : ℕ) := s.F*base ℓ*digits n

theorem rateSmall (h : 0 < n) : Reader.rate s.K ^ s.blocksN n ≤ (n:ℝ)^(-(8:ℝ)) := by
  unfold blocksN
  rw [pow_mul,rpow_neg (by positivity),rpow_ofNat]
  have v := pow_le_pow_left₀ (pow_nonneg (Reader.rateNN s.K) s.C) s.decay (digits n)
  rw [one_div,inv_pow,← pow_mul (2:ℝ),mul_comm 8,pow_mul (2:ℝ)] at v
  have b : (n:ℝ) ≤ (2:ℝ)^digits n := by exact_mod_cast covers n
  exact v.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) b _))

end Settings


end Seed

end Ten.Passage
end

/-!
## Fitting every script and every window into one inspection budget
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

namespace Settings
variable (s : Settings)
theorem fitWidth (n) : 300*digits n ≤ s.width n := Nat.mul_le_mul_right _ s.length

theorem fitBlocks (n) : s.blocksN n*(s.K+1) ≤ s.width n := by
  unfold blocksN
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ s.blocks

theorem fitSpace (n) (le : i ≤ ℓ) :
    4*expanded i (s.width n)*300 ≤ s.tests n ℓ := by
  have a : 2^i ≤ base ℓ := Nat.pow_le_pow_right (by decide) le
  calc
    _ ≤ 4*(s.B*digits n*(2*base ℓ))*300 := by unfold expanded width;gcongr
    _ = 4*(s.B*2)*300*base ℓ*digits n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.space)

theorem fitWindows (n) (le : i ≤ ℓ) :
    4*(s.N*expanded i (s.width n)) ≤ s.tests n ℓ := by
  have a : 2^i ≤ base ℓ := Nat.pow_le_pow_right (by decide) le
  calc
    _ ≤ 4*(s.N*(s.B*digits n*(2*base ℓ))) := by unfold expanded width;gcongr
    _ = 4*(s.N*(s.B*2))*base ℓ*digits n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.windows)

theorem fitPins (n) (le : i ≤ ℓ) :
    3+2*pinLengthAt i+2*tourSize i s.K ≤ s.tests n ℓ ∧
    5+4*pinLengthAt i ≤ s.tests n ℓ := by
  have a : 2^i ≤ base ℓ := Nat.pow_le_pow_right (by decide) le
  have b : 1 ≤ base ℓ := basePos _
  have t : 1 ≤ digits n := Nat.succ_pos _
  have p : pinLengthAt i ≤ 2*base ℓ := (Nat.sub_le ..).trans (Nat.mul_le_mul_left 2 a)
  have q : tourSize i s.K ≤ 2*(s.K.factorial*2)*base ℓ := by
    rw [tourSize,← mul_assoc s.K.factorial,← mul_assoc]
    exact Nat.mul_le_mul_left _ a
  have z := (Nat.mul_le_mul_right (base ℓ) s.size).trans
    (Nat.le_mul_of_pos_right (s.F*base ℓ) t)
  change _ ≤ s.tests n ℓ at z
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 _ (base ℓ)] at z
  constructor <;> omega

theorem Kpositive : 1 ≤ s.K := (by decide : 1 ≤ 12*(3*100+2)).trans s.memories


end Settings

end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.settings
#print axioms Ten.Passage.Seed.Settings.rateSmall
#print axioms Ten.Passage.Seed.Settings.fitSpace
#print axioms Ten.Passage.Seed.Settings.fitWindows
#print axioms Ten.Passage.Seed.Settings.fitPins
end

section
/-!
# Uniform bounds throughout the initial range of levels
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}
def cutoff (n : ℕ) := ⌈(n:ℝ)^(0.9:ℝ)⌉₊
def missedScale (n : ℕ) := (n:ℝ)^(-0.1:ℝ)
def errorScale (n : ℕ) := (n:ℝ)^(-0.05:ℝ)

structure Window (r : Regime I) (u β : ℝ) (g : ∀ i, Perm (Fin (r.n i))) (l : I → ℕ) : Prop where
  pos : 0 < u
  top : u < 0.001
  many : 1+8*u < 2*β
  perms : ∀ i, Template (g i) β 0.1
  levels : ∀ i, (base (l i):ℝ) ≤ pw r u i

theorem baseGe (i : ℕ) : i+1 ≤ base i := by
  unfold base
  induction i with
  | zero => simp
  | succ i h =>
    rw [pow_succ]
    omega

theorem upCutoff (r : Regime I) : Up r (fun i => cutoff (r.n i)) 0.9 :=
  (up_pw r _).ceil (by norm_num)

theorem Settings.shrink (s : Settings) (r : Regime I) :
    Up r (fun i => Reader.rate s.K ^ s.blocksN (r.n i)) (-8) := by
  refine (up_pw r _).mono (Eventually.of_forall fun _ => pow_nonneg (Reader.rateNN _) _) ?_
  exact (r.large.eventually_gt_atTop 0).mono fun _ h => s.rateSmall h

namespace Window
variable (w : Window r u β g l) (s : Settings)
include w

theorem root : Up r (fun i => base (l i)) u :=
  (up_pw r _).mono (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall w.levels)

theorem ell : Up r (fun i => l i) 0 := by
  have q := (up_log r).cmul (c:=u/log 2)
    (div_nonneg w.pos.le (log_pos (by norm_num : (1:ℝ)<2)).le)
  refine q.mono (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
  filter_upwards [r.big] with i hi
  have p := log_le_log (Nat.cast_pos.mpr (basePos _)) (w.levels i)
  unfold pw base at p
  push_cast at p
  rw [log_pow,log_rpow (zero_lt_one.trans hi)] at p
  rw [div_mul_eq_mul_div,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  exact p

theorem budget : Down r (fun i => Passage.risk (l i)) 0 := by
  have a := (w.ell.plus (Up.const r zero_le_one)).cmul (c:=4) (by norm_num)
  have h : ∀ᶠ i in r.L, 0 < factor (l i) :=
    Eventually.of_forall fun _ => zero_lt_one.trans_le (factorLarge _)
  simpa only [Passage.risk,sub_zero,factor] using (Down.const r zero_lt_one).div a h

theorem width : Up r (fun i => s.tests (r.n i) (l i)) u := by
  simpa only [Settings.tests,add_zero] using (w.root.nscale s.F).nmul (up_digits r)

theorem room : ∀ᶠ i in r.L, s.tests (r.n i) (l i) + 1 < r.n i ∧
    2*300*(s.tests (r.n i) (l i)+1) ≤ r.n i ∧ 200*s.tests (r.n i) (l i) ≤ r.n i := by
  have p := (w.width s).nadd (up_nat r 1) le_rfl w.pos.le
  have q : u < 1 := by linarith only [w.top]
  exact (p.nlt (down_n r) q).and (((p.nscale (2*300)).nle (down_n r) q).and
    (((w.width s).nscale 200).nle (down_n r) q))

theorem rate : Up r (fun i => exposedCap (r.n i) (s.tests (r.n i) (l i))) (-1) :=
  (w.width s).recips (by linarith only [w.top])

theorem penalty : Up r (fun i => Inspection.fee (cutoff (r.n i)) (s.tests (r.n i) (l i))
      (exposedCap (r.n i) (s.tests (r.n i) (l i)))) (-0.1) := by
  have a := ((upCutoff r).cmul (c:=2) (by norm_num)).plus
    (((w.width s).cmul (c:=13) (by norm_num)).weaken (by linarith only [w.top]))
  exact ((a.cmul (c:=2) (by norm_num)).mul (w.rate s)).weaken (by norm_num)

theorem fixed : Down r (fun i => (stalls (g i)).card) β :=
  (down_pw r β).mono (Eventually.of_forall fun i => (w.perms i).many)

theorem target : Down r (fun i => guarantee (g i)) (2*β-1) := by
  have a := (w.fixed.pow 2).div ((up_n r).cmul (c:=2) (by norm_num)) (by
    filter_upwards [r.big] with i hi
    exact mul_pos (by norm_num) (zero_lt_one.trans hi))
  apply a.weaken
  push_cast
  linarith

end Window


end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.Settings.shrink
#print axioms Ten.Passage.Seed.Window.ell
#print axioms Ten.Passage.Seed.Window.budget
#print axioms Ten.Passage.Seed.Window.room
#print axioms Ten.Passage.Seed.Window.penalty
#print axioms Ten.Passage.Seed.Window.target
end

section
/-!
# Decay of the local errors for the initial range
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

namespace Window
variable (w : Window r u β g l) (s : Settings)
include w
variable (h : ∀ i, m i ≤ l i)
include h
theorem powers : Up r (fun i => ((2^m i:ℕ):ℝ)) u :=
  w.root.mono (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun i => Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (h i)))

theorem sublevels : Up r (fun i => m i) 0 :=
  w.ell.mono (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun i => Nat.cast_le.mpr (h i))

theorem pin : Up r (fun i => pinLengthAt (m i)) u :=
  ((w.powers h).nscale 2).mono (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun _ => Nat.cast_le.mpr (Nat.sub_le ..))

theorem tour : Up r (fun i => tourSize (m i) s.K) u :=
  (((w.powers h).nscale 2).nscale s.K.factorial).nscale 2

theorem expansion : Up r (fun i => expanded (m i) (s.width (r.n i))) u := by
  simpa only [expanded,Settings.width,zero_add] using
    ((up_digits r).nscale s.B).nmul ((w.powers h).nscale 2)

theorem retained : Small r (fun i =>
    firstLoss (r.n i) 300 (cutoff (r.n i)) (s.tests (r.n i) (l i)) (s.width (r.n i)) (m i)) := by
  have one := Up.const r zero_le_one
  have t := ((up_nat r 300).cmul (c:=2) (by norm_num)).mul ((w.width s).plus (one.weaken w.pos.le))
  have ec := (t.plus (one.weaken (by linarith only [w.pos]))).div (down_n r)
  have j := (upCutoff r).plus ((w.width s).weaken (by linarith only [w.top]))
  have ll := (((w.expansion s h).cmul (c:=3) (by norm_num)).mul (up_nat r 300)).mul
    (j.mul (w.rate s))
  apply (((ec.add (ll.cmul (c:=2) (by norm_num))).div
    (Down.const r (c:=1/16) (by norm_num))).small)
  rw [sub_zero]
  exact max_lt (by linarith only [w.top]) (by linarith only [w.top])

theorem shortPairs : Small r (fun i =>
    pairCost (r.n i) (s.tests (r.n i) (l i)) (cutoff (r.n i))
      s.N (s.width (r.n i)) (m i) 100 (s.blocksN (r.n i)) s.K s.δ) := by
  have step := ((w.expansion s h).nscale s.N).mul (w.penalty s)
  have crit := (step.pow 100).add ((up_nat r s.N).mul ((s.shrink r).cmul (c:=2) (by norm_num)))
  apply (((up_n r).pow 2).mul (crit.div (Down.const r s.tolerance))).small
  push_cast
  have t : (u+ -0.1)*100 ≤ 0 + -8 := by linarith only [w.top]
  rw [max_eq_right t]
  norm_num

theorem misses : Small r (fun i =>
    let S := s.tests (r.n i) (l i)
    missed (cutoff (r.n i)) S (pinLengthAt (m i)) (exposedCap (r.n i) S)) := by
  have t := (w.pin h).mul (((w.width s).cmul (c:=10) (by norm_num)).mul (w.rate s))
  exact (t.small (by linarith only [w.top])).add
    (((w.pin h).mul (w.penalty s)).small (by linarith only [w.top]))

theorem extension : Small r (fun i =>
    let S := s.tests (r.n i) (l i)
    extensionRate (cutoff (r.n i)) S (m i) s.K (exposedCap (r.n i) S)) := by
  have t := (w.tour s h).mul (((w.width s).cmul (c:=10) (by norm_num)).mul (w.rate s))
  exact (t.small (by linarith only [w.top])).add
    (((w.tour s h).mul (w.penalty s)).small (by linarith only [w.top]))

theorem minors : Small r (fun i =>
    let S := s.tests (r.n i) (l i)
    tinyRate (cutoff (r.n i)) S (m i) s.K (exposedCap (r.n i) S) / missedScale (r.n i)) := by
  have first := (w.tour s h).mul (((w.width s).cmul (c:=10) (by norm_num)).mul (w.rate s))
  have second := ((w.tour s h).mul (w.penalty s)).pow 3
  have third := ((w.sublevels h).plus (Up.const r zero_le_one)).mul (((upCutoff r).mul (w.rate s)).pow 2)
  apply (((first.add second).add third).div (down_pw r (-0.1))).small
  apply sub_neg.mpr
  push_cast
  exact max_lt (max_lt (by linarith only [w.top]) (by linarith only [w.top])) (by norm_num)


end Window

end Seed

end Ten.Passage
end

/-!
## A simultaneous short inspection bound for the initial range
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}
structure Tested (s : Settings) (ℓ : ℕ) (h : Perm (Fin n)) : Prop where
  top : s.tests n ℓ + 1 < n
  cap : 2*300*(s.tests n ℓ+1) ≤ n
  small : 200*s.tests n ℓ ≤ n
  ne : h ≠ 1
  square : Single (cutoff n) (h*h)
  pos : 0 < missedScale n
  nn : 0 ≤ lowerFixed h (exposedCap n (s.tests n ℓ))
  fixed : 0 < (stalls h).card
  limit : ∀ i ≤ ℓ, missed (cutoff n) (s.tests n ℓ) (pinLengthAt i)
    (exposedCap n (s.tests n ℓ)) ≤ 1
  cheap : ∀ i ≤ ℓ, charge h 300 (s.tests n ℓ) (cutoff n) (s.tests n ℓ) s.N
    (s.width n) i 100 (s.blocksN n) s.K s.δ (missedScale n) ≤ Passage.risk ℓ

theorem everyLevel {P : I → ℕ → Prop}
    (a : ∀ m : I → ℕ, (∀ i, m i ≤ l i) → ∀ᶠ i in r.L, P i (m i)) :
    ∀ᶠ i in r.L, ∀ j ≤ l i, P i j := by
  let Bad (i : I) := ∃ j ≤ l i, ¬ P i j
  let b (i : I) := if h : Bad i then h.choose else 0
  have le (i : I) : b i ≤ l i := by
    unfold b
    split
    · next h => exact h.choose_spec.1
    · exact Nat.zero_le _
  filter_upwards [a b le] with i hi
  intro j hj
  by_contra hn
  have u : Bad i := ⟨j,hj,hn⟩
  unfold b at hi
  split at hi
  · next h => exact h.choose_spec.2 hi
  · next h => exact h u

namespace Window
variable (w : Window r u β g l) (s : Settings)
include w

theorem rare : Asym.Small r (fun i => defect (g i) (s.tests (r.n i) (l i))) := by
  apply (((w.width s).plus ((Up.const r zero_le_one).weaken w.pos.le)).div w.fixed).small
  linarith only [w.pos,w.many]

theorem pins (h : ∀ i, m i ≤ l i) : Asym.Small r (fun i =>
    pinsLoss (g i) (s.tests (r.n i) (l i)) (cutoff (r.n i)) (m i) s.K) := by
  have t := ((Up.const r zero_le_one).div w.target).small (by linarith only [w.many,w.pos])
  have b := (((w.pin h).mul ((w.width s).cmul (c:=10) (by norm_num))).div w.fixed).small
    (by linarith only [w.pos,w.many])
  have v := ((((w.rare s).cmul (c:=2) (by norm_num)).add b).add
    (w.misses s h)).add (w.extension s h)
  refine ((t.add v).cmul (c:=8) (by norm_num)).mono ?_
  filter_upwards [w.room s,w.fixed.npos,(w.misses s h).one] with i a f c
  exact pinEstimate a.1 f c _ _

theorem tested : ∀ᶠ i in r.L, Tested s (l i) (g i) := by
  have l₁ : ∀ᶠ i in r.L, ∀ j ≤ l i, missed (cutoff (r.n i)) (s.tests (r.n i) (l i))
      (pinLengthAt j) (exposedCap (r.n i) (s.tests (r.n i) (l i))) ≤ 1 :=
    everyLevel (fun _ h => (w.misses s h).one)
  have l₂ : ∀ᶠ i in r.L, ∀ j ≤ l i,
      charge (g i) 300 (s.tests (r.n i) (l i)) (cutoff (r.n i)) (s.tests (r.n i) (l i)) s.N
        (s.width (r.n i)) j 100 (s.blocksN (r.n i)) s.K s.δ (missedScale (r.n i)) ≤
          Passage.risk (l i) :=
    everyLevel (fun _ h => (((w.retained s h).add (w.shortPairs s h)).add
      ((w.minors s h).add (w.pins s h))).le w.budget)
  filter_upwards [l₁,l₂,w.room s,r.scale (-0.1),w.fixed.npos,(w.rare s).one]
    with i a b c e f t
  have sq := (w.perms i).square
  rw [show (1:ℝ)-0.1=0.9 by norm_num] at sq
  refine ⟨c.1,c.2.1,c.2.2,(w.perms i).nontrivial,
    Nat.cast_le.mp (sq.trans (Nat.le_ceil _)),e,?_,f,a,b⟩
  rw [lowerIdentity c.1 f]
  exact mul_nonneg (sub_nonneg.mpr t) (mul_nonneg (Nat.cast_nonneg _) (capPos c.1).le)

end Window


end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.Window.retained
#print axioms Ten.Passage.Seed.Window.shortPairs
#print axioms Ten.Passage.Seed.Window.misses
#print axioms Ten.Passage.Seed.Window.extension
#print axioms Ten.Passage.Seed.Window.minors
#print axioms Ten.Passage.Seed.Window.pins
#print axioms Ten.Passage.Seed.Window.tested
end

section
/-!
# A single-letter scale with at most one expected mistake in the counting bound
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}
def leaves (ℓ : ℕ) := base ℓ ^ 8
def steps (ℓ : ℕ) := 256*ℓ

structure Built (s : Settings) (h : Perm (Fin n)) (ℓ : ℕ) (q : Scale) : Prop where
  room : Room q s.N s.K s.W h s.δ (missedScale n)
  rate : q.rate = √3
  count : q.count = leaves ℓ
  depth : q.steps = steps ℓ
  small : 2*leaves ℓ ≤ n
  err : 4*q.steps*q.loss*q.count*(base ℓ:ℝ)^8 ≤ 1

namespace Window
variable (w : Window r u β g l) (s : Settings)
include w

theorem stepUp : Up r (fun i => steps (l i)) 0 := w.ell.nscale _

theorem leafUp : Up r (fun i => leaves (l i)) (8*u) := by
  apply (w.root.npow 8).weaken
  push_cast
  linarith

theorem rareScale : ∀ᶠ i in r.L, 2*leafCap s.K (r.n i)*
    ((r.n i:ℝ)*missedScale (r.n i)*(1+(steps (l i):ℝ)^2)+
     (steps (l i):ℝ)*(1:ℕ)*(leaves (l i):ℝ)) ≤ errorScale (r.n i) := by
  have b := w.stepUp
  have e := (Up.const r zero_le_one).plus ((b.pow 2).weaken (by simp))
  have a := ((up_n r).mul (up_pw r (-0.1))).mul e
  have u := (b.mul (up_nat r 1)).mul w.leafUp
  have c := ((up_nat r (capacity s.K)).cmul (c:=8) (by norm_num)).div (down_n r)
  apply (((c.cmul (c:=2) (by norm_num)).mul (a.add u))).le (down_pw r (-0.05))
  rw [← lt_sub_iff_add_lt']
  apply max_lt <;> linarith only [w.top]

theorem mistakes : ∀ᶠ i in r.L,
    4*(steps (l i):ℝ)*(2*(1:ℕ)*errorScale (r.n i))*leaves (l i)*(base (l i):ℝ)^8 ≤ 1 := by
  have a := ((up_nat r 1).cmul (c:=2) (by norm_num)).mul (up_pw r (-0.05))
  have b := (w.stepUp.cmul (c:=4) (by norm_num)).mul a
  apply (((b.mul w.leafUp).mul (w.root.pow 8)).small _).one
  push_cast
  linarith only [w.top]

theorem built : ∀ᶠ i in r.L, ∃ q : Scale, Built s (g i) (l i) q := by
  have a := (up_pw r (-0.1)).le (Down.const r (by norm_num : (0:ℝ) < 1/100))
    (by norm_num)
  have b := (((w.stepUp.cmul (c:=2) (by norm_num)).mul
    (up_pw r (-0.05))).small (by norm_num)).one
  have sl := w.leafUp.le w.target (by linarith only [w.many])
  have sm := (w.leafUp.nscale 2).nle (down_n r) (by linarith only [w.top])
  filter_upwards [a,b,w.rareScale s,w.mistakes,sl,sm,r.large.eventually_ge_atTop 1200,
    r.large.eventually_ge_atTop (2*(capacity s.K+1))] with i A B C D F G H J
  let q := regularScale 1 (leaves (l i)) (steps (l i)) (leafCap s.K (r.n i))
    ((r.n i:ℝ)*missedScale (r.n i)) (errorScale (r.n i)) (√3)
    (by unfold leafCap; positivity) (by unfold missedScale; positivity)
    (by unfold errorScale; positivity) (by positivity) B C
  refine ⟨q,⟨A,s.Kpositive,H,s.accuracy,rfl,J,le_rfl,?_,le_rfl⟩,rfl,rfl,rfl,G,D⟩
  change ((1 * leaves (l i):ℕ):ℝ) ≤ _
  rwa [one_mul]

end Window


end Seed

end Ten.Passage
end

/-!
## The initial volume bound from a law of sufficient precision
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}
theorem Tested.stages (a : Tested s ℓ h.val) (e : Precise p 2 (s.tests n ℓ))
    (near : (ρ.gauge ξ).dist h ≤ R) (pay : ρ.rmsSq ξ p ≤ S^2) (pos : 0 ≤ S) :
    ∃ u w, AllStages s.N (s.width n) s.K s.W 300 0 w h.val u ℓ s.δ (missedScale n) ∧
      NestedCost ρ ξ w h.val u ℓ (adjusted ℓ S R) (√3) := by
  apply chooseStages near pay pay pos
  intro u j hj
  have z := s.fitPins n hj
  exact (control e e a.top le_rfl a.ne a.square u j (s.fitSpace n hj) a.cap
    (by decide) (s.fitWidth n) le_rfl (s.fitWindows n hj) s.memories s.budget
    (s.fitBlocks n) s.tolerance a.pos z.1 z.2 a.nn (a.limit j hj) a.fixed).trans (a.cheap j hj)

def depthOut (ℓ : ℕ) := base ℓ ^ 7

theorem volumeCount (hn : 2 ≤ (n:ℝ)) (room : 2*(n:ℝ)^(1/2:ℝ) ≤ ((n/3:ℕ):ℝ))
    (big : 40 ≤ base ℓ) :
    (n^(3*depthOut ℓ))*(2^leaves ℓ*n^1) ≤ (n/3)^leaves ℓ := by
  have p := basePos ℓ
  have u : 1 ≤ (depthOut ℓ:ℝ) := Nat.one_le_cast.mpr (pow_pos p _)
  have many : 40*(depthOut ℓ:ℝ) ≤ leaves ℓ := by
    have a : 40*depthOut ℓ ≤ leaves ℓ := by
      unfold depthOut leaves
      rw [show 8=7+1 by decide,pow_succ' _ 7]
      exact Nat.mul_le_mul_right _ big
    exact_mod_cast a
  have c := countMistakes (m:=1) hn room u many (by push_cast;linarith)
  refine le_trans (Nat.mul_le_mul_right _ ?_) c
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,← rpow_natCast]
  refine le_trans (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n:ℝ)) ?_)
    (Nat.le_ceil _)
  push_cast
  linarith

def radius (s : Settings) (n ℓ : ℕ) (S R : ℝ) :=
  leafFactor n (s.width n) s.N * adjusted ℓ S R * leaves ℓ * (base ℓ:ℝ)^260

theorem Built.volume (a : Built s h.val ℓ q) (b : Tested s ℓ h.val)
    (e : Precise p 2 (s.tests n ℓ)) (near : (ρ.gauge ξ).dist h ≤ R)
    (pay : ρ.rmsSq ξ p ≤ S^2) (pos : 0 ≤ S)
    (room : 2*(n:ℝ)^(1/2:ℝ) ≤ ((n/3:ℕ):ℝ)) (big : 40 ≤ base ℓ) :
    ∃ L : Finset H, n^(3*depthOut ℓ) ≤ L.card ∧ ∀ g ∈ L,
      (ρ.gauge ξ).dist g^2 ≤ 8*(radius s n ℓ S R)^2 := by
  let _ : NeZero s.N := ⟨s.positive.ne'⟩
  obtain ⟨u,w,ok,c⟩ := b.stages e near pay pos
  rw [← a.rate] at c
  have sz : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n from le_trans (by decide) a.room.start)
  have fit : leaves ℓ ≤ q.slots q.count := by rw [Scale.slots,a.room.width,a.count,one_mul]
  have er : 4*q.steps*q.loss*q.count*(base ℓ:ℝ)^8 ≤ (↑(1:ℕ):ℝ) := by
    simpa using a.err
  have z := ball a.room (alphabet a.rate a.count a.depth) fit a.small er
    (volumeCount sz room big) ok c
  rwa [a.count] at z


end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.Window.rareScale
#print axioms Ten.Passage.Seed.Window.mistakes
#print axioms Ten.Passage.Seed.Window.built
#print axioms Ten.Passage.Seed.Tested.stages
#print axioms Ten.Passage.Seed.volumeCount
#print axioms Ten.Passage.Seed.Built.volume
end

section
/-!
# Accounting relative to the current tree scale, even at logarithmic heights
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}
theorem digitsLarge : Tendsto digits atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_gt_atTop (2^b)] with n e
  exact le_of_not_gt fun a => e.not_ge ((covers n).trans (Nat.pow_le_pow_right (by decide) a.le))

def Across (r : Regime I) (l : I → ℕ) := ∀ i, digits (r.n i) ≤ base (l i)^3

namespace Across
variable (a : Across r l)

def scale (a : Across r l) : Regime I where
  n := fun i => base (l i)
  L := r.L
  large := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(digitsLarge.comp r.large).eventually_gt_atTop (b^3)] with i h
    exact le_of_not_gt fun k => h.not_ge ((a i).trans (Nat.pow_le_pow_left k.le _))

include a in
theorem high : Tendsto (fun i => base (l i)) r.L atTop := a.scale.large

theorem root : Up a.scale (fun i => base (l i)) 1 := up_n _

theorem cube : Up a.scale (fun i => digits (r.n i)) 3 := by
  have u := (a.root.npow 3).weaken (y:=3) (by norm_num)
  exact u.mono (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun i => Nat.cast_le.mpr (a i))

theorem levels : Up a.scale (fun i => l i) 1 :=
  a.root.mono (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun i => Nat.cast_le.mpr ((Nat.le_succ _).trans (baseGe (l i))))

theorem logarithm : Up a.scale (fun i => log (r.n i)) 3 := by
  refine (a.cube.cmul (log_pos (by norm_num : (1:ℝ)<2)).le).mono (up_log r).nn ?_
  filter_upwards [r.big] with i h
  have e : (r.n i:ℝ) ≤ (2:ℝ)^digits (r.n i) := by exact_mod_cast covers (r.n i)
  have t := log_le_log (zero_lt_one.trans h) e
  rwa [log_pow,mul_comm] at t

theorem rep : Up a.scale (fun i => runs (r.n i) 2) 3 := a.cube.nscale _

theorem localUp (s : Settings) :
    Up a.scale (fun i => localCost (r.n i) (s.width (r.n i)) s.N 1) 15 := by
  have k := ((a.cube.nscale s.B).cmul (c:=4) (by norm_num)).mul (Up.const a.scale zero_le_one)
  have q := k.plus (((up_nat a.scale s.N).mul k).weaken (by simp))
  have u := ((a.cube.nmul (up_nat a.scale 300)).mul q).pow 2
  apply ((a.rep.cmul (c:=2) (by norm_num)).mul (u.cmul (c:=4) (by norm_num))).weaken
  norm_num

end Across


end Seed

end Ten.Passage
end

/-!
## Polynomial costs relative to the current scale
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}

namespace Across
variable (a : Across r l)
def rms (n : ℕ) : ℝ := 2*(runs n 2:ℝ)+1

theorem rmsBound (n) : 2*(runs n 2:ℝ) ≤ (rms n)^2 := by
  unfold rms
  nlinarith only [Nat.cast_nonneg (α:=ℝ) (runs n 2),sq_nonneg (runs n 2:ℝ)]

theorem widthPower (k : ℕ) :
    Down a.scale (fun i => ((base (l i)^k:ℕ):ℝ)) (k:ℝ) := by
  have b : Down a.scale (fun i => base (l i)) 1 := down_n _
  simpa only [Nat.cast_pow,one_mul] using b.pow k

theorem aux : Up a.scale (fun i => adjusted (l i) (rms (r.n i)) 1) 4 := by
  have b := (a.levels.sum (Up.const a.scale zero_le_one) le_rfl zero_le_one).cmul
    (c:=4) (by norm_num)
  have h := (Up.const a.scale zero_le_one).weaken (by norm_num : (0:ℝ) ≤ 3)
  have v := (a.rep.cmul (c:=2) (by norm_num)).plus h
  have c := ((v.cmul (c:=2) (by norm_num)).plus h).cmul (c:=8) (by norm_num)
  exact (b.mul c).weaken (by norm_num)

theorem radiusUpper (s : Settings) :
    Up a.scale (fun i => radius s (r.n i) (l i) (rms (r.n i)) 1) 280 := by
  have x := (a.localUp s).sqrt.cmul (c:=96) (by norm_num)
  apply (((x.mul a.aux).mul (a.root.npow 8)).mul (a.root.pow 260)).weaken
  norm_num

include a in
theorem pay (s : Settings) :
    ∀ᶠ i in r.L, 8*(radius s (r.n i) (l i) (rms (r.n i)) 1)^2 ≤ (base (l i):ℝ)^600 := by
  have b : Down a.scale (fun i => (base (l i):ℝ)^600) (1*(600:ℕ)) :=
    (down_n a.scale).pow 600
  exact (((a.radiusUpper s).pow 2).cmul (c:=8) (by norm_num)).le b (by norm_num)

include a in
theorem overheadBound :
    ∀ᶠ i in r.L, overhead (r.n i) (Start.first (r.n i)) (depthOut (l i)) ≤
      (base (l i):ℝ)^100 := by
  have t : Down a.scale (fun i => Start.first (r.n i)) 0 := by
    refine (Down.const a.scale zero_lt_one).mono ?_
    filter_upwards [r.large.eventually firstSize] with i hi
    exact Nat.one_le_cast.mpr ((by decide : 1 ≤ 4096).trans hi.1)
  have c := ((a.logarithm.pow 5).cmul (c:=10^13) (by norm_num)).mul (a.root.npow 7)
  exact (c.div t).le ((down_n a.scale).pow 100) (by norm_num)

include a in
theorem enough : ∀ᶠ i in r.L, Start.first (r.n i) ≤ depthOut (l i) := by
  have e := (((a.logarithm.cmul (c:=1000) (by norm_num)).pow 2).ceil (by norm_num))
  exact e.nle (a.widthPower 7) (by norm_num)

end Across


end Seed

end Ten.Passage
end

/-!
## All bounds hold simultaneously throughout the entire initial range
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}
structure Feasible (s : Settings) (h : Perm (Fin n)) (ℓ : ℕ) : Prop where
  tested : Tested s ℓ h
  tree : ∃ q, Built s h ℓ q
  big : 40 ≤ base ℓ
  large : 4 ≤ n
  room : 2*(n:ℝ)^(1/2:ℝ) ≤ ((n/3:ℕ):ℝ)
  start : Start.first n ≤ depthOut ℓ
  small : 1000*depthOut ℓ ≤ n
  few : 2*depthOut ℓ^2 ≤ n
  cost : 8*(radius s n ℓ (Across.rms n) 1)^2 ≤ (base ℓ:ℝ)^600
  overhead : Reload.overhead n (Start.first n) (depthOut ℓ) ≤ (base ℓ:ℝ)^100

theorem Window.feasible (w : Window r u β g l) (a : Across r l) (s : Settings) :
    ∀ᶠ i in r.L, Feasible s (g i) (l i) := by
  have b := w.root.npow 7
  have sm := (b.nscale 1000).nle (down_n r) (by push_cast; linarith only [w.top])
  have few := ((b.npow 2).nscale 2).nle (down_n r) (by push_cast; linarith only [w.top])
  filter_upwards [w.tested s,w.built s,a.high.eventually_ge_atTop 40,
    r.large.eventually_ge_atTop 4,roundingRoom r,a.enough,sm,few,a.pay s,a.overheadBound]
    with i A B C D F G H J M W
  exact ⟨A,B,C,D,F,G,H,J,M,W⟩

structure Entry (n : ℕ) (u β : ℝ) where
  g : Perm (Fin n)
  l : ℕ
  template : Template g β 0.1
  low : digits n ≤ base l ^ 3
  high : (base l:ℝ) ≤ (n:ℝ)^u

theorem allSteps (s : Settings) (pos : 0 < u) (cap : u < 0.001) (big : 1+8*u < 2*β) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Perm (Fin n), Template g β 0.1 →
      ∀ ℓ, digits n ≤ base ℓ ^ 3 → (base ℓ:ℝ) ≤ (n:ℝ)^u → Feasible s g ℓ := by
  let A := Σ n, Entry n u β
  let f : A → ℕ := fun i => i.1
  let r : Regime A := ⟨f,comap f atTop,tendsto_comap⟩
  have w : Window r u β (fun i => i.2.g) (fun i => i.2.l) :=
    ⟨pos,cap,big,fun i => i.2.template,fun i => i.2.high⟩
  have a : Across r (fun i => i.2.l) := fun i => i.2.low
  have h := (eventually_comap (f:=f) (l:=atTop)
    (p:=fun i => Feasible s i.2.g i.2.l)).mp (w.feasible a s)
  filter_upwards [h] with n q
  intro g t ℓ low high
  exact q ⟨n,g,ℓ,t,low,high⟩ rfl


end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.digitsLarge
#print axioms Ten.Passage.Seed.Across.high
#print axioms Ten.Passage.Seed.Across.logarithm
#print axioms Ten.Passage.Seed.Across.localUp
#print axioms Ten.Passage.Seed.Across.pay
#print axioms Ten.Passage.Seed.Across.overheadBound
#print axioms Ten.Passage.Seed.Across.enough
#print axioms Ten.Passage.Seed.Window.feasible
#print axioms Ten.Passage.Seed.allSteps
end

section
/-!
# One initial jump with an explicit bound relative to its own scale
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}
variable {W : ℝ} {t : ℕ}
def Result (ρ : Acting H E) (ξ : E) (ℓ : ℕ) (W : ℝ) :=
  SmallAt (ρ.gauge ξ) (√W) ∨ AtTrace ρ ξ (depthOut ℓ) W

theorem Result.weaken (a : Result ρ ξ ℓ W) (le : W ≤ V) : Result ρ ξ ℓ V :=
  a.imp (fun h => h.raise (sqrt_le_sqrt le)) (fun h => h.weaken le)

theorem radiusScale (s : Settings) (n ℓ : ℕ) (v R : ℝ) :
    radius s n ℓ (v*R) R = radius s n ℓ v 1 * R := by
  unfold radius
  rw [adjustedScale]
  ring

theorem Feasible.volume (f : Feasible s h.val ℓ)
    (near : (ρ.gauge ξ).dist h ≤ R) (budget : 4*R^2 ≤ W)
    (tr : AtTrace ρ ξ t W) (size : 100*s.tests n ℓ ≤ t) (tn : t ≤ n) :
    ∃ L : Finset H, n^(3*depthOut ℓ) ≤ L.card ∧ ∀ g ∈ L,
      (ρ.gauge ξ).dist g^2 ≤ W*(base ℓ:ℝ)^600 := by
  have wn : 0 ≤ W := by linarith only [budget,sq_nonneg R]
  have dist : (ρ.gauge ξ).dist h ≤ √W := by
    refine near.trans ((le_abs_self _).trans ((sqrt_sq_eq_abs _).ge.trans (sqrt_le_sqrt ?_)))
    linarith only [budget,sq_nonneg R]
  have hn := f.large
  obtain ⟨p,_,hp,price⟩ := fromTrace tr (by omega) tn size f.tested.small 2
  have pay : ρ.rmsSq ξ p ≤ (Across.rms n * √W)^2 := by
    rw [mul_pow,sq_sqrt wn]
    exact price.trans (mul_le_mul_of_nonneg_right (Across.rmsBound _) wn)
  have pos : 0 ≤ Across.rms n * √W := by unfold Across.rms; positivity
  obtain ⟨q,hq⟩ := f.tree
  obtain ⟨L,l,u⟩ := hq.volume f.tested hp dist pay pos f.room f.big
  refine ⟨L,l,fun g a => (u g a).trans ?_⟩
  rw [radiusScale,mul_pow,sq_sqrt wn,← mul_assoc,mul_comm _ W]
  exact mul_le_mul_of_nonneg_left f.cost wn

theorem Feasible.jump (f : Feasible s h.val ℓ) (start : Ready p (ρ.gauge ξ) R)
    (near : (ρ.gauge ξ).dist h ≤ R) (budget : 4*R^2 ≤ W)
    (tr : AtTrace ρ ξ t W) (size : 100*s.tests n ℓ ≤ t) (tn : t ≤ n) :
    Result ρ ξ ℓ (W*(base ℓ:ℝ)^700) := by
  obtain ⟨L,l,c⟩ := f.volume near budget tr size tn
  have wn : 0 ≤ W := by linarith only [budget,sq_nonneg R]
  have bn : 40 ≤ (base ℓ:ℝ) := by exact_mod_cast f.big
  have v : W ≤ W*(base ℓ:ℝ)^600 := le_mul_of_one_le_right wn (one_le_pow₀ (by linarith))
  have w := wn.trans v
  have e := fromVolume ρ ξ f.large (Nat.le_ceil _) f.start f.small f.few
    (start.trace.weaken (budget.trans v)) (sq_sqrt w).le L
    (fun g k => (le_abs_self _).trans ((sqrt_sq_eq_abs _).ge.trans (sqrt_le_sqrt (c g k))))
    (by exact_mod_cast l)
  have eq : W*(base ℓ:ℝ)^700 = (base ℓ:ℝ)^100*(W*(base ℓ:ℝ)^600) := by
    rw [show 700 = 100+600 by decide,pow_add,mul_left_comm]
  rw [eq]
  rcases e with u|u
  · left
    apply u.raise
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt w]
    have b : 4 ≤ (base ℓ:ℝ)^100 :=
      le_trans (by linarith only [bn] : 4 ≤ (base ℓ:ℝ)) (le_self_pow₀ (by linarith) (by decide))
    exact mul_le_mul_of_nonneg_right (by norm_num; exact b) w
  exact .inr (u.weaken (mul_le_mul_of_nonneg_right f.overhead w))


end Seed

end Ten.Passage
end

/-!
## Halving the number of right turns supplies exactly the preceding trace
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}
variable {W : ℝ} {t : ℕ}
theorem halfLow (ℓ) : base (ℓ/2)^2 ≤ base ℓ := by
  unfold base
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem halfHigh (ℓ) : base ℓ ≤ 2*base (ℓ/2)^2 := by
  unfold base
  rw [← pow_mul,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem firstSquare (hn : 4 ≤ n) : digits n^2 ≤ Start.first n := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) ((digitsLe hn).trans
    (by linarith only [highLog hn] : 3*log n ≤ 1000*log n)) 2).trans (Nat.le_ceil _)

def threshold (s : Settings) := (2*(2*(100*s.F))^2)^3+1

theorem shorter (s : Settings) (hn : 4 ≤ n) (huge : threshold s ≤ digits n)
    (d : digits n ≤ base ℓ^3) (test : ¬ 100*s.tests n ℓ ≤ Start.first n) :
    digits n ≤ base (ℓ/2)^3 ∧ 100*s.tests n ℓ ≤ depthOut (ℓ/2) := by
  let c := 100*s.F
  let X := base (ℓ/2)
  have xp : 0 < X := basePos _
  have cx : 2*c ≤ X := by
    by_contra! h
    have b : base ℓ ≤ 2*(2*c)^2 :=
      (halfHigh ℓ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _))
    have e := huge.trans (d.trans (Nat.pow_le_pow_left b 3))
    exact Nat.not_succ_le_self _ e
  have eq : 100*s.tests n ℓ = (c*base ℓ)*digits n := by unfold Settings.tests c; ring
  have a : digits n < c*base ℓ := by
    have h := (firstSquare hn).trans_lt (lt_of_not_ge test)
    rw [eq,pow_two] at h
    exact lt_of_not_ge fun q => h.not_ge (Nat.mul_le_mul_right _ q)
  have b : c*base ℓ ≤ X^3 := by
    refine (Nat.mul_le_mul_left c (halfHigh ℓ)).trans ?_
    change c*(2*X^2) ≤ X^3
    rw [← mul_assoc,mul_comm c,pow_succ' X 2]
    exact Nat.mul_le_mul_right _ cx
  rw [eq]
  exact ⟨a.le.trans b,(Nat.mul_le_mul b (a.le.trans b)).trans
    ((pow_add X 3 3).ge.trans (Nat.pow_le_pow_right xp (by decide)))⟩

theorem halfPay (W : ℝ) (ℓ) (p : 0 ≤ W) :
    W*(base (ℓ/2):ℝ)^1400 ≤ W*(base ℓ:ℝ)^700 := by
  apply mul_le_mul_of_nonneg_left _ p
  rw [show 1400=2*700 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast halfLow ℓ : (base (ℓ/2):ℝ)^2 ≤ (base ℓ:ℝ)) _


end Seed

end Ten.Passage
end

/-!
## Strong induction from the initial squared-logarithmic trace
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}
variable {W : ℝ} {t : ℕ}
theorem traceOrSmall (s : Settings) (large : threshold s ≤ digits n)
    (all : ∀ ℓ, digits n ≤ base ℓ^3 → (base ℓ:ℝ) ≤ (n:ℝ)^u → Feasible s h.val ℓ)
    (start : Ready p (ρ.gauge ξ) R) (near : (ρ.gauge ξ).dist h ≤ R)
    (low : digits n ≤ base ℓ^3) (hi : (base ℓ:ℝ) ≤ (n:ℝ)^u) :
    Result ρ ξ ℓ (R^2*(base ℓ:ℝ)^1400) := by
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    have f := all ℓ low hi
    have high : 40 ≤ (base ℓ:ℝ) := by exact_mod_cast f.big
    have price : 4*R^2 ≤ R^2*(base ℓ:ℝ)^700 := by
      rw [mul_comm 4]
      exact mul_le_mul_of_nonneg_left
        ((by linarith only [high] : 4 ≤ (base ℓ:ℝ)).trans
          (le_self_pow₀ (by linarith only [high]) (by decide))) (sq_nonneg _)
    rw [show 1400=700+700 by decide,pow_add,← mul_assoc]
    by_cases test : 100*s.tests n ℓ ≤ Start.first n
    · exact f.jump start near price (start.trace.weaken price) test
        (f.start.trans (by have := f.small;omega))
    obtain ⟨prev,hit⟩ := shorter s f.large large low test
    have lt : ℓ/2 < ℓ := by
      have z := f.big
      have ne : ℓ ≠ 0 := fun h => by simp [h,base] at z
      omega
    have bound : (base (ℓ/2):ℝ) ≤ (n:ℝ)^u :=
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) lt.le)).trans hi
    have before := all _ prev bound
    rcases (ih _ lt prev bound).weaken (halfPay _ _ (sq_nonneg _)) with stop|tr
    · left
      exact stop.raise (sqrt_le_sqrt (le_mul_of_one_le_right
        (by positivity) (one_le_pow₀ (by linarith only [high]))))
    exact f.jump start near price tr hit (by have := before.small; omega)


end Seed

end Ten.Passage
end

/-!
## Reaching an arbitrarily small fixed positive height
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}
variable {W : ℝ} {t : ℕ}
theorem lastLevel (pos : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∃ ℓ,
      digits n ≤ base ℓ^3 ∧ (base ℓ:ℝ) ≤ (n:ℝ)^u ∧ (n:ℝ)^u ≤ depthOut ℓ := by
  let r : Regime ℕ := ⟨id,atTop,tendsto_id⟩
  have d : ∀ᶠ n : ℕ in atTop, (digits n:ℝ) ≤ (n:ℝ)^u := (up_digits r).bound _ pos
  filter_upwards [d,largePower pos 4] with n a b
  let m := ⌊(n:ℝ)^u⌋₊
  let ℓ := Nat.log 2 m
  have hi : (base ℓ:ℝ) ≤ (n:ℝ)^u := by
    have p : (0:ℕ) < m := Nat.floor_pos.mpr (by linarith only [b])
    exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 p.ne')).trans
      (Nat.floor_le (by positivity))
  have lo : (n:ℝ)^u ≤ 2*(base ℓ:ℝ) := by
    have t : m+1 ≤ 2*base ℓ := by
      unfold base ℓ
      rw [← pow_succ']
      exact Nat.lt_pow_succ_log_self (by decide) _
    have e : (m:ℝ)+1 ≤ 2*(base ℓ:ℝ) := by exact_mod_cast t
    exact (Nat.lt_floor_add_one _).le.trans e
  have p : 2 ≤ (base ℓ:ℝ) := by linarith only [b,lo]
  have q : (n:ℝ)^u ≤ (base ℓ:ℝ)^3 := by
    refine lo.trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (p.trans (le_self_pow₀ (by linarith only [p]) (by decide))) (by positivity)
  refine ⟨ℓ,by exact_mod_cast (a.trans q),hi,?_⟩
  rw [depthOut,Nat.cast_pow]
  exact q.trans (pow_le_pow_right₀ (by linarith only [p]) (by decide))

theorem seed (pos : 0 < u) (cap : u < 0.001) (big : 1+8*u < 2*β) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type v}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
      {h : H} {p : Law H} {R : ℝ}, Ready p (ρ.gauge ξ) R →
      Template h.val β 0.1 → (ρ.gauge ξ).dist h ≤ R →
        Advance ρ ξ u (R^2*(n:ℝ)^(1400*u)) := by
  obtain ⟨s⟩ := settings
  filter_upwards [lastLevel pos,allSteps s pos cap big,digitsLarge.eventually_ge_atTop (threshold s)]
    with n m a b
  intro H E _ _ ρ ξ h p R st tmp near
  obtain ⟨ℓ,d,up,v⟩ := m
  have small := (a _ tmp ℓ d up).small
  have bound : R^2*(base ℓ:ℝ)^1400 ≤ R^2*(n:ℝ)^(1400*u) := by
    rw [mul_comm (1400:ℝ),show (1400:ℝ)=((1400:ℕ):ℝ) by norm_num,
      rpow_mul_natCast (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) up _) (sq_nonneg _)
  rcases (traceOrSmall s b (a _ tmp) st near d up).weaken bound with l|l
  · exact .inl l
  exact .inr ⟨_,v,by omega,l⟩


end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.Feasible.volume
#print axioms Ten.Passage.Seed.Feasible.jump
#print axioms Ten.Passage.Seed.halfLow
#print axioms Ten.Passage.Seed.halfHigh
#print axioms Ten.Passage.Seed.shorter
#print axioms Ten.Passage.Seed.halfPay
#print axioms Ten.Passage.Seed.traceOrSmall
#print axioms Ten.Passage.Seed.lastLevel
#print axioms Ten.Passage.Seed.seed
end

section
/-!
# Reusing a single template after the initial trace
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}
variable {W : ℝ} {t : ℕ}
variable {y z B M Q : ℝ}
structure StartData (ρ : Acting H E) (ξ : E) (p : Law H) (h : H) (R β P : ℝ) : Prop where
  even : H ≤ alternatingGroup (Fin n)
  ready : Ready p (ρ.gauge ξ) R
  positive : 0 ≤ R
  template : Template h.val β P
  short : (ρ.gauge ξ).dist h ≤ R

def Gain (β P y M : ℝ) := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {R : ℝ},
      StartData ρ ξ p h R β P → Outcome ρ ξ y (purse n R (M+ε))

theorem Gain.weak (e : Gain.{v} β P y M) (h : M ≤ Q) : Gain.{v} β P y Q := by
  intro ε he
  filter_upwards [e ε he,eventually_ge_atTop 1] with n a b
  intro H E _ _ ρ ξ p h' R s
  exact (a s).weaken (purseMono (by exact_mod_cast b) _ (add_le_add h le_rfl))

theorem Gain.limit (e : ∀ ε : ℝ, 0 < ε → Gain.{v} β P y (M+ε)) : Gain.{v} β P y M := by
  intro ε he
  have a := e _ (half_pos he) _ (half_pos he)
  rwa [show M+ε/2+ε/2 = M+ε by ring] at a

theorem purseCompose (hn : 0 < (n:ℝ)) (R M Q : ℝ) :
    purse n (√(purse n R M)) Q = purse n R (M+Q) := by
  unfold purse
  rw [sq_sqrt (by positivity),mul_assoc,← rpow_add hn,mul_add 2 M Q]

theorem Gain.next (e : Gain.{v} β P u M) (a : Future.{v} u β P y Q)
    (lo : 0 ≤ M) (hi : 0 ≤ Q) : Gain.{v} β P y (M+Q) := by
  intro ε he
  filter_upwards [e _ (half_pos he),a _ (half_pos he),eventually_ge_atTop 1] with n h t hn
  intro H E _ _ ρ ξ p g R s
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have k := purseBase np R (show 0 ≤ M+ε/2 by linarith)
  have l : R ≤ √(purse n R (M+ε/2)) := le_sqrt_of_sq_le k
  rcases h s with stop|tr
  · exact .inl (fun x hx => (stop x hx).trans (purseMono np R (by linarith)))
  have z : Source ρ ξ p g (√(purse n R (M+ε/2))) u β P :=
    ⟨s.even,s.ready.enlarge l,sqrt_nonneg _,tr.weaken
      (sq_sqrt ((sq_nonneg _).trans k)).ge,s.template,s.short.trans l⟩
  have out := t z
  rwa [purseCompose (zero_lt_one.trans_le np),
    show M+ε/2+(Q+ε/2)=M+Q+ε by ring] at out

theorem gain (pos : 0 < u) (cap : u < 0.001) (big : 1+8*u < 2*β) (sp : 0.1 ≤ P) :
    Gain.{v} β P u (700*u) := by
  intro ε he
  filter_upwards [seed.{v} pos cap big,Start.finish.{v} he,eventually_ge_atTop 1]
    with n a b hn
  intro H E _ _ ρ ξ p h R s
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le np
  have small : Template h.val β 0.1 := ⟨s.template.nontrivial,s.template.many,
    s.template.square.trans (rpow_le_rpow_of_exponent_le np (by linarith only [sp]))⟩
  have bound : R^2 ≤ R^2*(n:ℝ)^(1400*u) :=
    le_mul_of_one_le_right (sq_nonneg _) (one_le_rpow np (by positivity))
  apply (b ρ ξ s.even s.ready bound (a s.ready small s.short)).weaken
  unfold purse
  rw [mul_assoc,← rpow_add hp]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le np (by linarith)) (sq_nonneg _)


end Seed

end Ten.Passage
end

/-!
## Charging the initial height only once

At each positive height use an alphabet with the same bounds on
its probability, entropy and two average costs. Only the smallest
height uses the elementary 256-symbol construction.
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Retained Ten.TreeWeights Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Seed
open Asym

variable {I : Type*} {n m k i j ℓ T S K J N : ℕ} {u β P ε : ℝ}

variable {r : Regime I} {g : ∀ i, Perm (Fin (r.n i))} {l m : I → ℕ}
    {s : Settings}

open Ten.Three Ten.Interval Ten.Start
universe v
variable {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting H E} {ξ : E} {p : Law H} {h : H} {q : Scale} {R S U V : ℝ}
variable {W : ℝ} {t : ℕ}
variable {y z B M Q : ℝ}
theorem geometric {c C W : ℝ} (pos : 0 < y) (f : 1+y < 2*β) (sp : 0.1 ≤ P)
    (pc : 0 < c) (hc : c < 1) (pw : 0 ≤ W) (pp : 0 ≤ C) (price : C*c + W ≤ C)
    (m : ∀ z, 0 < z → z ≤ y → Future.{v} (c*z) β P z (W*z)) :
    Gain.{v} β P y (C*y) := by
  apply Gain.limit
  intro ε he
  have gap := sub_pos.mpr (show (1:ℝ) < 2*β by linarith only [pos,f])
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one pc.le hc).mul_const y
  rw [zero_mul] at t
  have las := t.eventually_lt_const
    (lt_min (by norm_num : (0:ℝ)<0.001) (lt_min (div_pos gap (by norm_num : (0:ℝ)<8))
      (div_pos he (by norm_num : (0:ℝ)<700))))
  obtain ⟨k,h⟩ := las.exists
  have a (k : ℕ) : ∀ z, 0 < z → z ≤ y →
      c^k*z < min 0.001 (min ((2*β-1)/8) (ε/700)) → Gain.{v} β P z (C*z+ε) := by
    induction k with
    | zero =>
      intro z p _ small
      rw [pow_zero,one_mul] at small
      obtain ⟨e,q,w⟩ := (and_congr_right fun _ => lt_min_iff).mp (lt_min_iff.mp small)
      exact (gain p e (by linarith only [q]) sp).weak
        (by linarith only [w,mul_nonneg pp p.le])
    | succ k ih =>
      intro z p le small
      rw [pow_succ,mul_assoc] at small
      have v := ih (c*z) (mul_pos pc p)
        ((mul_le_of_le_one_left p.le hc.le).trans le) small
      have g := v.next (m z p le) (by positivity) (by positivity)
      exact g.weak (by linarith only [mul_le_mul_of_nonneg_right price p.le])
  exact a k y pos le_rfl h

def Pilot :=
  ∃ (J : ℕ) (p : Law (Fin (J+1))), Alphabet p 0.28127 1.9653628 0.49

theorem fromZero (pilot : Pilot) (pos : 0 < y) (hy : y ≤ 0.28) (f : 1+y < 2*β)
    (sp : 0.159 ≤ P) (up : P ≤ 1/3) : Gain.{v} β P y (2.734494*y) := by
  obtain ⟨J,p,e⟩ := pilot
  apply geometric (c:=0.28127001) (W:=1.9653628) pos f (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro z pz le
  have h : Move (0.28127001*z) β P 0 0.28127 z 0.49 := by
    constructor <;> linarith only [pz,le,hy,f,sp,up]
  simpa only [zero_div,zero_add,sub_zero] using e.transfer h


end Seed

end Ten.Passage
end

#print axioms Ten.Passage.Seed.Gain.next
#print axioms Ten.Passage.Seed.gain
#print axioms Ten.Passage.Seed.geometric
#print axioms Ten.Passage.Seed.fromZero
end
