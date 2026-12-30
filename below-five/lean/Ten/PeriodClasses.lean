import Ten.SavedVolume
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# A power with many fixed letters

Take the largest period class, counted in letters. Every period is
at most the size of its class. There are therefore at most as many
possible periods as there are letters in the largest class. Squaring
its size bounds the number of letters, with no logarithmic loss.
-/

open Real Filter Equiv Finset MulAction
open scoped Classical
noncomputable section
namespace Ten.Periods
open Ten.Involution

variable {X G : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X] (g : G)

def count (X : Type*) [Fintype X] [MulAction G X] (g : G) (k : ℕ) :=
  (univ.filter fun x : X => period g x = k).card

omit [Fintype X] in
theorem positive (x : X) : 0 < period g x := by
  have d : period g x ∣ orderOf g := pow_smul_eq_iff_period_dvd.mp
    (by rw [pow_orderOf_eq_one,one_smul])
  exact Nat.pos_of_dvd_of_pos d (orderOf_pos g)

theorem lengthLe (x : X) : period g x ≤ count X g (period g x) := by
  let f := fun y : X => g • y
  have hx : x ∈ Function.periodicPts f :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mp (positive g x)
  have e : (range (period g x)).card ≤ count X g (period g x) := by
    refine card_le_card_of_injOn (fun i => f^[i] x) ?_ ?_
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,Function.minimalPeriod_apply_iterate hx i⟩
    · apply Function.iterate_injOn_Iio_minimalPeriod.mono
      exact fun i hi => mem_range.mp hi
  rwa [card_range] at e

omit [Fintype G] in
theorem fixed (X : Type*) [Fintype X] [MulAction G X] (g : G) (k : ℕ) :
    count X g k ≤ fixedCount X (g^k) := by
  refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,?_⟩
  exact pow_smul_eq_iff_period_dvd.mpr (dvd_of_eq (mem_filter.mp hx).2)

theorem largest (X : Type*) [Fintype X] [Nonempty X] [MulAction G X] (g : G) :
    ∃ k : ℕ, 0 < k ∧ k ≤ count X g k ∧ Fintype.card X ≤ count X g k ^ 2 ∧
      ∀ j, count X g j ≤ count X g k := by
  obtain ⟨x,_,mx⟩ := univ.exists_max_image (fun x : X => count X g (period g x))
    univ_nonempty
  let k := period g x
  have big (j : ℕ) : count X g j ≤ count X g k := by
    by_cases p : ∃ y : X, period g y = j
    · obtain ⟨y,rfl⟩ := p
      exact mx y (mem_univ _)
    · have e : (univ.filter fun y : X => period g y = j) = ∅ := by
        exact filter_eq_empty_iff.mpr fun y _ eq => p ⟨y,eq⟩
      rw [count,e,card_empty]
      exact Nat.zero_le _
  refine ⟨k,positive g x,lengthLe g x,?_,big⟩
  have n := card_le_mul_card_image_of_maps_to
    (s:=univ) (t:=Icc 1 (count X g k)) (f:=period g)
    (fun y _ => mem_Icc.mpr ⟨positive g y,(lengthLe g y).trans (big _)⟩)
    (count X g k) (fun i _ => big i)
  simpa [pow_two,Nat.card_Icc] using n

end Ten.Periods
end

/-!
## Large fibres are cosets

The size threshold and all displacement tests are explicit. The
coset convention is a translate on the left of a subset U of J.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Centres

variable {G : Type*} [Group G] {T S : Finset G} {L : ℝ} {J : Subgroup G} {h : G}

def Thick (S : Finset G) (J : Subgroup G) (L : ℝ) :=
  ∃ x : G, ∃ U : Finset G, L < U.card ∧ ∀ u ∈ U, u ∈ J ∧ x*u ∈ S

theorem Thick.expand (a : Thick T J L) (sub : T ⊆ S) : Thick S J L := by
  obtain ⟨x,U,big,e⟩ := a
  exact ⟨x,U,big,fun u hu => ⟨(e u hu).1,sub (e u hu).2⟩⟩

theorem translate (x : G) (big : L < T.card) (cos : ∀ a ∈ T, x⁻¹*a ∈ J) :
    Thick T J L := by
  refine ⟨x,T.image fun a => x⁻¹*a,?_,?_⟩
  · rwa [card_image_of_injective _ (mul_right_injective _)]
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact ⟨cos a ha,by rwa [mul_inv_cancel_left]⟩

def central (h : G) := Subgroup.centralizer ({h} : Set G)

theorem largeFibre (hl : 0 ≤ L) (fail : ¬Thin T h L) : Thick T (central h) L := by
  unfold Thin at fail
  push Not at fail
  obtain ⟨b,big⟩ := fail
  have hp : 0 < (fibre T h b).card := by exact_mod_cast hl.trans_lt big
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have hx' := (mem_filter.mp hx).2
  refine (translate x big ?_).expand (filter_subset _ _)
  intro a ha
  have e := (mem_filter.mp ha).2
  apply Subgroup.mem_centralizer_iff.mpr
  intro g hg
  obtain rfl := Set.mem_singleton_iff.mp hg
  calc
    _ = x⁻¹*(x*g*x⁻¹)*a := by group
    _ = _ := by rw [hx',← e];group

theorem Thin.inv (u : Thin T h L) : Thin T h⁻¹ L := by
  intro b
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (u b⁻¹)
  intro a ha
  obtain ⟨e,w⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨e,by rw [← w]; group⟩

end Ten.Centres
end

/-!
## Differences of a list of powers

Only positive powers need be tested for a large centralizer coset.
All bounds use the same base permutation.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Centres
open Ten.Involution

variable {G : Type*} [Group G] {h : G} {J : ℕ} {T : Finset G} {L : ℝ}

theorem powGauge (r : Law.Gauge G) (g : G) (i : ℕ) : r.dist (g^i) ≤ i*r.dist g := by
  induction i with
  | zero => simp [r.unit]
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (r.triangle _ _).trans (add_le_add_left ih _)

theorem powDiff (g : G) {i j : Fin J} (lt : i < j) :
    (g^i.val)⁻¹*g^j.val = g^(j.val-i.val) := by
  apply inv_mul_eq_iff_eq_mul.mpr
  rw [← pow_add,Nat.add_sub_of_le lt.le]

theorem diffThin (u : ∀ k : ℕ, 0 < k → k ≤ J → Thin T (h^k) L)
    (i j : Fin J) (ne : i ≠ j) :
    Thin T ((h^i.val)⁻¹*h^j.val) L := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [powDiff h lt]
    exact u _ (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans j.isLt.le)
  · rw [show (h^i.val)⁻¹*h^j.val = ((h^j.val)⁻¹*h^i.val)⁻¹ by group,powDiff h gt]
    exact (u _ (Nat.sub_pos_of_lt gt) ((Nat.sub_le _ _).trans i.isLt.le)).inv

theorem fixedDiff {X : Type*} [Fintype X] [MulAction G X] (g : G) (i j : ℕ) :
    fixedCount X g ≤ fixedCount X ((g^i)⁻¹*g^j) := by
  apply card_le_card
  intro x hx
  have e := (mem_filter.mp hx).2
  have p (k : ℕ) : g^k • x = x := by
    induction k with
    | zero => rw [pow_zero,one_smul]
    | succ k ih => rw [pow_succ,mul_smul,e,ih]
  exact mem_filter.mpr ⟨mem_univ _,by rw [mul_smul,p j,inv_smul_eq_iff,p i]⟩

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {W δ R : ℝ} {g : H}

theorem markPowers [NeZero J] (few : 1/(J:ℝ) ≤ δ)
    (near : 2*J*(a.gauge ξ).dist g ≤ δ*W)
    (thin : ∀ k : ℕ, 0 < k → k ≤ J → Thin (zone a ξ ((R+4)*W)) (g^k) L) :
    Marks a ξ (fun i : Fin J => g^i.val) R W L δ (fixedCount (Fin n) g) := by
  refine ⟨by simpa using few,?_,fun i j _ => fixedDiff g i.val j.val,diffThin thin⟩
  intro i j
  have hp : 0 ≤ (a.gauge ξ).dist g := norm_nonneg _
  have b (i : Fin J) : (a.gauge ξ).dist (g^i.val) ≤ J*(a.gauge ξ).dist g :=
    (powGauge _ g _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hp)
  refine ((a.gauge ξ).triangle _ _).trans ?_
  rw [(a.gauge ξ).rev]
  linarith only [b i,b j,near]

end Ten.Centres
end

/-!
## Choosing the power once for all heights

For g arbitrary, force at least the square root of the degree in
fixed letters. If every period class of g has size at most U, then
the required exponent is at most U. Neither a divisor estimate nor
any assumption on the order of g is needed here.
-/

open Real Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Centres
open Ten.Involution Ten.Periods

variable {n J k : ℕ} {H : Subgroup (Perm (Fin n))} {g : H}
    {U L W R δ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem choosePower (g : H) (hn : 1 ≤ (n:ℝ))
    (bound : ∀ q : ℕ, (Periods.count (Fin n) g q:ℝ) ≤ U) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ U ∧ (n:ℝ)^(0.49992:ℝ) ≤ fixedCount (Fin n) (g^k) := by
  have h : 0 < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  let : Nonempty (Fin n) := ⟨⟨0,h⟩⟩
  obtain ⟨k,hk,le,large,_⟩ := largest (Fin n) g
  rw [Fintype.card_fin] at large
  refine ⟨k,hk,(Nat.cast_le.mpr le).trans (bound k),?_⟩
  have r : √(n:ℝ) ≤ (Periods.count (Fin n) g k:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast large⟩
  rw [Real.sqrt_eq_rpow] at r
  exact le_trans (rpow_le_rpow_of_exponent_le hn (by norm_num : (0.49992:ℝ) ≤ 1/2))
    (r.trans (Nat.cast_le.mpr (fixed (Fin n) g k)))

def HeavyPower (S : Finset H) (g : H) (J : ℕ) (L : ℝ) :=
  ∃ k : ℕ, 0 < k ∧ k ≤ J ∧ Thick S (central (g^k)) L

theorem powerOrMarks (a : Acting H E) (ξ : E) [NeZero J] (hd : 1/(J:ℝ) ≤ δ)
    (hl : 0 ≤ L) (hk : (k:ℝ) ≤ U)
    (near : 2*J*U*(a.gauge ξ).dist g ≤ δ*W) :
    HeavyPower (zone a ξ ((R+4)*W)) (g^k) J L ∨
      Marks a ξ (fun i : Fin J => (g^k)^i.val) R W L δ (fixedCount (Fin n) (g^k)) := by
  by_cases big : HeavyPower (zone a ξ ((R+4)*W)) (g^k) J L
  · exact .inl big
  refine .inr (markPowers a ξ hd ?_ ?_)
  · have h := (powGauge (a.gauge ξ) g k).trans (mul_le_mul_of_nonneg_right hk
      (show 0 ≤ (a.gauge ξ).dist g from norm_nonneg _))
    rw [mul_assoc (2*(J:ℝ))] at near
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans near
  · intro j pos high
    by_contra fail
    exact big ⟨j,pos,high,largeFibre hl fail⟩

end Ten.Centres
end

#print axioms Ten.Periods.largest
#print axioms Ten.Centres.largeFibre
#print axioms Ten.Centres.markPowers
#print axioms Ten.Centres.choosePower
#print axioms Ten.Centres.powerOrMarks
