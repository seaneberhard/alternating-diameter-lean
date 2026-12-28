import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Choose
import Mathlib.Data.List.Nodup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Routing with nested fixed sets

Paper lines 1006–1033. For the existence of a route, a deterministic invariant
suffices. Keep a list of extra letters whose final images must miss a single
small set. The first left route sends both the tail and these extra letters
into the next domain. The right route avoids the target-side image of the
forbidden set. Thus a union bound is needed only at a leaf.
-/

namespace Six.NestTree

open Finset Equiv

/-- A full binary tree of depth at most d, with at most e right turns per
branch and exactly k leaves. A leaf may stop early. -/
inductive Tree : ℕ → ℕ → ℕ → Prop
  | leaf (d e : ℕ) : Tree d e 1
  | join {d e b m : ℕ} : Tree d (e+1) b → Tree d e m → Tree (d+1) (e+1) (b+m)

def capacity (d e : ℕ) := ∑ j ∈ range (e+1), d.choose j

theorem choose_le_capacity {d e j : ℕ} (hj : j ≤ e) : d.choose j ≤ capacity d e :=
  single_le_sum (f := fun i => d.choose i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega))

theorem capacity_pos (d e : ℕ) : 1 ≤ capacity d e := by
  simpa only [Nat.choose_zero_right] using
    (choose_le_capacity (d := d) (e := e) (Nat.zero_le _))

@[simp] theorem capacity_zero_turns (d : ℕ) : capacity d 0 = 1 := by
  simp [capacity]

@[simp] theorem capacity_zero_depth (e : ℕ) : capacity 0 e = 1 := by
  unfold capacity
  rw [sum_range_succ']
  simp

theorem capacity_step (d e : ℕ) :
    capacity (d+1) (e+1) = capacity d (e+1) + capacity d e := by
  unfold capacity
  rw [sum_range_succ', sum_range_succ' (fun j => d.choose j) (e+1)]
  simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]
  omega

/-- The exact pruning criterion, including early stopping at any node. -/
theorem tree_iff {d e a : ℕ} : Tree d e a ↔ 1 ≤ a ∧ a ≤ capacity d e := by
  constructor
  · intro t
    induction t with
    | leaf d e => exact ⟨le_rfl, capacity_pos d e⟩
    | @join d e b m _ _ hl hr =>
      rw [capacity_step]
      omega
  · rintro ⟨ha,hu⟩
    induction d generalizing e a with
    | zero =>
      rw [capacity_zero_depth] at hu
      obtain rfl : a = 1 := by omega
      exact .leaf _ _
    | succ d ih =>
      cases e with
      | zero =>
        rw [capacity_zero_turns] at hu
        obtain rfl : a = 1 := by omega
        exact .leaf _ _
      | succ e =>
        by_cases h : a = 1
        · subst a
          exact .leaf _ _
        rw [capacity_step] at hu
        have h₁ := capacity_pos d e
        have h₂ := capacity_pos d (e+1)
        let b := min (a-1) (capacity d (e+1))
        have hb : 1 ≤ b ∧ b ≤ capacity d (e+1) := by unfold b; omega
        have hm : 1 ≤ a-b ∧ a-b ≤ capacity d e := by unfold b; omega
        have t := Tree.join (ih hb.1 hb.2) (ih hm.1 hm.2)
        rwa [Nat.add_sub_of_le (show b ≤ a by omega)] at t

/-- A finite block bound replaces the entropy asymptotic at line 1011. -/
private theorem block_bound (q : ℕ) : 2^(66*q) ≤ (128*q).choose (16*q) := by
  have h₀ : 2^66 ≤ Nat.choose 128 16 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, pow_add, Nat.add_choose_eq]
    exact (Nat.mul_le_mul ih h₀).trans <|
      single_le_sum
        (f := fun p : ℕ × ℕ => (128*q).choose p.1 * (128 : ℕ).choose p.2)
        (a := (16*q,16)) (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr rfl)

/-- Integer versions of ⌈2 log₂ k⌉ and ⌊(log₂ k)/4⌋. -/
def depth (k : ℕ) := Nat.clog 2 (k^2)
def turns (k : ℕ) := Nat.log 16 k

set_option exponentiation.threshold 1024 in
theorem tree_large {k : ℕ} (hk : 16^512 ≤ k) : Tree (depth k) (turns k) k := by
  have hp : 1 ≤ k := (Nat.one_le_pow 512 16 (by decide)).trans hk
  have he : 512 ≤ turns k := Nat.le_log_of_pow_le (by decide : 1 < 16) hk
  have hd : 8 * turns k ≤ depth k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2^(8*turns k) = (16^turns k)^2 := by
        rw [show 8*turns k = 4*turns k*2 by omega, pow_mul, pow_mul]; rfl
      _ ≤ k^2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 16 (by omega)) _
      _ ≤ 2^depth k := Nat.le_pow_clog (by decide) _
  let q := turns k / 16
  have hq : 4*(turns k+1) ≤ 66*q := by unfold q; omega
  refine tree_iff.mpr ⟨hp, ?_⟩
  calc
    k ≤ 16^(turns k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 16) k).le
    _ = 2^(4*(turns k+1)) := by rw [pow_mul]; rfl
    _ ≤ 2^(66*q) := Nat.pow_le_pow_right (by decide) hq
    _ ≤ (128*q).choose (16*q) := block_bound q
    _ ≤ (depth k).choose (16*q) := Nat.choose_le_choose _ (by unfold q; omega)
    _ ≤ capacity (depth k) (turns k) := choose_le_capacity (by unfold q; omega)

theorem depth_cost {k : ℕ} (hk : 1 ≤ k) : 2^depth k ≤ 2*k^2 := by
  cases h : depth k with
  | zero =>
    have hs : 1 ≤ k^2 := Nat.one_le_pow _ _ hk
    simp only [pow_zero]
    omega
  | succ d =>
    have hlt : d < Nat.clog 2 (k^2) := by change d < depth k; omega
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_lt_of_lt_clog hlt).le


section Routing

variable {α : Type*}

/-- Only the triangle inequality, reversal and inclusion of balls are used. -/
structure Budget (B : ℕ → Set (Perm α)) : Prop where
  mono : Monotone B
  inv : ∀ {r : ℕ} {g : Perm α}, g ∈ B r → g⁻¹ ∈ B r
  mul : ∀ {r s : ℕ} {g h : Perm α}, g ∈ B r → h ∈ B s → g*h ∈ B (r+s)

def Inside (X : List α) (U : Finset α) : Prop := ∀ x ∈ X, x ∈ U

/-- The source list is X, the target is Y, and each extra entry in E
must miss J. The limit k counts both the source and extra entries. -/
def Routes (B : ℕ → Set (Perm α)) (U : Finset α) (F : Set α)
    (k q a r : ℕ) : Prop :=
  ∀ (X Y E : List α) (J : Finset α),
    X.length = a → Y.length = a → a + E.length ≤ k → J.card ≤ q →
    (X ++ E).Nodup → Y.Nodup → Inside (X ++ E) U → Inside Y U →
    ∃ g ∈ B r, (∀ x ∈ F, g x = x) ∧ X.map g = Y ∧ ∀ x ∈ E, g x ∉ J

variable {B : ℕ → Set (Perm α)} {U V : Finset α} {F G : Set α} {k q a r s : ℕ}

theorem Routes.mono (h : Routes B U F k q a r) (ball : Budget B) (hrs : r ≤ s) :
    Routes B U F k q a s := by
  intro X Y E J hl hl' he hj hx hy xu yu
  obtain ⟨g,hg,good⟩ := h X Y E J hl hl' he hj hx hy xu yu
  exact ⟨g,ball.mono hrs hg,good⟩

private theorem split_list {X : List α} {b m : ℕ} (hx : X.length = b+m) :
    ∃ L T, L.length = b ∧ T.length = m ∧ X = L ++ T := by
  refine ⟨X.take b, X.drop b, ?_, ?_, (List.take_append_drop ..).symm⟩
  · simp [List.length_take, hx]
  · simp [List.length_drop, hx]

variable [Fintype α] [DecidableEq α]

private theorem images_inside {T : List α} {g : Perm α}
    (h : ∀ x ∈ T, g x ∉ Vᶜ) : Inside (T.map g) V := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simpa using h y hy

omit [Fintype α] [DecidableEq α] in
private theorem glue_image {L L' T T' Z : List α} {u v w : Perm α}
    (hu : L.map u = Z) (hv : L'.map v = Z) (hw : (T.map u).map w = T'.map v)
    (hfix : ∀ x ∈ Z, w x = x) :
    (L ++ T).map (v⁻¹ * w * u) = L' ++ T' := by
  have hz : Z.map w = Z := (List.map_congr_left hfix).trans (List.map_id Z)
  have h : ((L ++ T).map u).map w = (L' ++ T').map v := by
    rw [List.map_append, List.map_append, hu, hz, hw, List.map_append, hv]
  have h' := congrArg (List.map (v⁻¹ : Perm α)) h
  simpa [List.map_map, Function.comp_def, Perm.mul_apply] using h'

/-- Lines 1013–1028. The forbidden set passed to the middle route is v(J).
The two left routes need only avoid the complement of the next domain. -/
theorem join_routes {b m : ℕ} (ball : Budget B) (fg : F ⊆ G)
    (hv : (Vᶜ).card ≤ q)
    (hz : ∃ Z : Finset α, k ≤ Z.card ∧ ∀ x ∈ Z, x ∈ U ∧ x ∈ G)
    (left : Routes B U F k q b r) (right : Routes B V G k q m s) :
    Routes B U F k q (b+m) (r+s+r) := by
  intro X Y E J hx hy he hj xn yn xu yu
  obtain ⟨L,T,hl,ht,rfl⟩ := split_list hx
  obtain ⟨L',T',hl',ht',rfl⟩ := split_list hy
  obtain ⟨Z₀,hc,hz₀⟩ := hz
  let Z := Z₀.toList.take b
  have zs : ∀ x ∈ Z, x ∈ U ∧ x ∈ G := by
    intro x hx'
    exact hz₀ x (mem_toList.mp (List.mem_of_mem_take hx'))
  have zl : Z.length = b := by
    simp only [Z, List.length_take, length_toList]
    omega
  have zn : Z.Nodup := Z₀.nodup_toList.take
  have zu : Inside Z U := fun x hx' => (zs x hx').1
  rw [List.append_assoc] at xn xu
  obtain ⟨u,ubr,uf,ul,ut⟩ := left L Z (T ++ E) Vᶜ hl zl
    (by rw [List.length_append, ht]; omega) hv xn zn xu zu
  obtain ⟨v,vbr,vf,vl,vt⟩ := left L' Z T' Vᶜ hl' zl
    (by omega) hv yn zn yu zu
  have tn : (T.map u ++ E.map u).Nodup := by
    rw [← List.map_append]
    exact xn.of_append_right.map u.injective
  have tv : Inside (T.map u ++ E.map u) V := by
    rw [← List.map_append]
    exact images_inside ut
  obtain ⟨w,wbs,wg,wt,we⟩ :=
    right (T.map u) (T'.map v) (E.map u) (J.image v)
      (by simpa using ht) (by simpa using ht') (by rw [List.length_map]; omega)
      (card_image_le.trans hj) tn (yn.of_append_right.map v.injective) tv (images_inside vt)
  refine ⟨v⁻¹ * w * u, ball.mul (ball.mul (ball.inv vbr) wbs) ubr, ?_,
    glue_image ul vl wt (fun x h => wg x (zs x h).2), ?_⟩
  · intro x h
    simp only [Perm.mul_apply, uf x h, wg x (fg h)]
    exact v.injective (by simp [vf x h])
  · intro x h bad
    apply we (u x) (List.mem_map.mpr ⟨x,h,rfl⟩)
    exact mem_image.mpr ⟨(v⁻¹ * w * u) x,bad,by simp [Perm.mul_apply]⟩


/-- Each descent doubles either the number of uses of a leaf (left)
or its price (right). Both are covered by the single factor 2^d. -/
theorem routes_of_tree {U : ℕ → Finset α} {F : ℕ → Set α} {c d e i t : ℕ}
    (ball : Budget B) (chain : Monotone F)
    (size : ∀ j ≤ t, (U j)ᶜ.card ≤ q)
    (fresh : ∀ j < t, ∃ Z : Finset α, k ≤ Z.card ∧ ∀ x ∈ Z, x ∈ U j ∧ x ∈ F (j+1))
    (leaf : ∀ j ≤ t, Routes B (U j) (F j) k q 1 (2^j*c))
    (tree : Tree d e a) (hi : i+e ≤ t) :
    Routes B (U i) (F i) k q a (a*2^d*(2^i*c)) := by
  induction tree generalizing i with
  | leaf d e =>
    apply (leaf i (by omega)).mono ball
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  | @join d e b m _ _ l r =>
    have h := join_routes ball (chain (Nat.le_succ i)) (size (i+1) (by omega))
      (fresh i (by omega)) (l (i := i) (by omega)) (r (i := i+1) (by omega))
    apply h.mono ball
    exact le_of_eq (by ring)

/-- The one-letter law needed from lines 893–902. The error δ bounds
the probability of a second letter entering a set of at most q letters.
For the paper one may take δ = 200η + 4q/n. -/
def LeafLaw (B : ℕ → Set (Perm α)) (U : Finset α) (F : Set α)
    (q r : ℕ) (δ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ z ∈ U, ∃ p : Perm α → ℝ,
    (∀ g, 0 ≤ p g) ∧ (∑ g, p g) = 1 ∧
    (∀ g, 0 < p g → g ∈ B r ∧ (∀ y ∈ F, g y = y) ∧ g x = z) ∧
    ∀ y ∈ U, y ≠ x → ∀ J : Finset α, J.card ≤ q →
      (∑ g, if g y ∈ J then p g else 0) ≤ δ

private theorem union_bound (p : Perm α → ℝ) (hp : ∀ g, 0 ≤ p g)
    (E : List α) (J : Finset α) (δ : ℝ)
    (h : ∀ y ∈ E, (∑ g, if g y ∈ J then p g else 0) ≤ δ) :
    (∑ g, if ∃ y ∈ E, g y ∈ J then p g else 0) ≤ E.length * δ := by
  classical
  induction E with
  | nil => simp
  | cons y T ih =>
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hy := h y (by simp)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine le_trans ?_ (add_le_add hy ht)
    rw [← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    by_cases hy' : g y ∈ J <;> by_cases ht' : ∃ z ∈ T, g z ∈ J
    all_goals simp [hy',ht',hp g]

theorem LeafLaw.routes {δ : ℝ} (law : LeafLaw B U F q r δ)
    (hd : 0 ≤ δ) (small : k*δ < 1) : Routes B U F k q 1 r := by
  intro X Y E J hx hy he hj xn _ xu yu
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hy
  obtain ⟨p,hp,h1,good,w⟩ := law x (xu x (by simp)) z (yu z (by simp))
  have ub := union_bound p hp E J δ (fun y h => w y (xu y (by simp [h]))
    (by rintro rfl; exact (List.nodup_cons.mp xn).1 h) J hj)
  have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show (E.length : ℝ) ≤ k from Nat.cast_le.mpr (by omega)) hd) small
  by_contra hn
  have ge : ∑ g, p g ≤ ∑ g, if ∃ y ∈ E, g y ∈ J then p g else 0 := by
    apply sum_le_sum
    intro g _
    split
    · exact le_rfl
    · rename_i no
      by_contra! pos
      obtain ⟨hg,hf,hz⟩ := good g pos
      exact hn ⟨g,hg,hf,by simp [hz],fun y h hy' => no ⟨y,h,hy'⟩⟩
  exact (lt_of_le_of_lt (ge.trans ub) lt).ne h1


omit [Fintype α] [DecidableEq α] in
/-- A different short word for every ordered tuple of distinct targets. -/
theorem Routes.realize (routes : Routes B U F k q k r) (X : Fin k ↪ ↥U) :
    ∃ g : (Fin k ↪ ↥U) ↪ ↥(B r), ∀ Y, (∀ y ∈ F, (g Y).val y = y) ∧
      ∀ i, (g Y).val (X i) = Y i := by
  let tup (Z : Fin k ↪ ↥U) := List.ofFn (fun i => (Z i).val)
  have nd (Z : Fin k ↪ ↥U) : (tup Z).Nodup :=
    List.nodup_ofFn.mpr (fun i j h => Z.injective (Subtype.ext h))
  have ins (Z : Fin k ↪ ↥U) : Inside (tup Z) U := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (Z i).property
  have each (Y : Fin k ↪ ↥U) :
      ∃ g : ↥(B r), (∀ y ∈ F, g.val y = y) ∧ ∀ i, g.val (X i) = Y i := by
    obtain ⟨g,hb,hf,ht,-⟩ := routes (tup X) (tup Y) [] ∅
      (by simp [tup]) (by simp [tup]) (by simp) (by simp)
      (by simpa using nd X) (nd Y) (by simpa using ins X) (ins Y)
    refine ⟨⟨g,hb⟩,hf,?_⟩
    unfold tup at ht
    rw [List.map_ofFn] at ht
    exact fun i => congrFun (List.ofFn_injective ht) i
  choose g hg using each
  have inj : Function.Injective g := by
    intro Y Z e
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    rw [← (hg Y).2 i, ← (hg Z).2 i, e]
  exact ⟨⟨g,inj⟩,hg⟩

theorem Routes.volume (routes : Routes B U F k q k r) :
    U.card.descFactorial k ≤ Nat.card ↥(B r) := by
  classical
  by_cases hu : k ≤ U.card
  · have pos : 0 < Fintype.card (Fin k ↪ ↥U) := by
      simpa [Fintype.card_embedding_eq] using Nat.descFactorial_pos.mpr hu
    obtain ⟨X⟩ := Fintype.card_pos_iff.mp pos
    obtain ⟨g,-⟩ := routes.realize X
    simpa [Nat.card_eq_fintype_card,Fintype.card_embedding_eq] using
      Nat.card_le_card_of_injective g g.injective
  · rw [Nat.eq_zero_of_not_pos (mt Nat.descFactorial_pos.mp hu)]
    exact Nat.zero_le _

set_option exponentiation.threshold 1024 in
/-- Lines 1030–1033, with a concrete absolute factor and no accumulated
conditioning losses. -/
theorem cubic_routes {U : ℕ → Finset α} {F : ℕ → Set α} {c : ℕ} {δ : ℝ}
    (hk : 16^512 ≤ k)
    (ball : Budget B) (chain : Monotone F)
    (size : ∀ j ≤ turns k, (U j)ᶜ.card ≤ q)
    (fresh : ∀ j < turns k, ∃ Z : Finset α, k ≤ Z.card ∧ ∀ x ∈ Z, x ∈ U j ∧ x ∈ F (j+1))
    (law : ∀ j ≤ turns k, LeafLaw B (U j) (F j) q (2^j*c) δ)
    (hd : 0 ≤ δ) (small : k*δ < 1) :
    Routes B (U 0) (F 0) k q k (2*k^3*c) := by
  have hp : 1 ≤ k := (Nat.one_le_pow 512 16 (by decide)).trans hk
  have h := routes_of_tree ball chain size fresh
    (fun j hj => (law j hj).routes hd small) (tree_large hk) (i := 0) (by simp)
  apply h.mono ball
  calc
    k*2^depth k*(2^0*c) ≤ k*(2*k^2)*(2^0*c) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (depth_cost hp))
    _ = 2*k^3*c := by ring

theorem turns_cost {k : ℕ} (hk : 0 < k) : (2^turns k)^4 ≤ k := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact Nat.pow_log_le_self 16 (by omega)

end Routing


section Words

variable {α : Type*}

/-- The word ball in a permutation generating set and its inverses. -/
def words (S : Set (Perm α)) (r : ℕ) : Set (Perm α) :=
  { g | ∃ L : List (Perm α), L.length ≤ r ∧ (∀ x ∈ L, x ∈ S ∨ x⁻¹ ∈ S) ∧ L.prod = g }

theorem words_budget (S : Set (Perm α)) : Budget (words S) where
  mono := by
    rintro r s h g ⟨L,hl,m,e⟩
    exact ⟨L,hl.trans h,m,e⟩
  inv := by
    rintro r g ⟨L,hl,m,rfl⟩
    refine ⟨(L.map fun x => x⁻¹).reverse,by simpa using hl,?_,(List.prod_inv_reverse L).symm⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    simpa only [inv_inv] using (m y hy).symm
  mul := by
    rintro r s g h ⟨L,hl,u,rfl⟩ ⟨T,ht,v,rfl⟩
    refine ⟨L ++ T,by rw [List.length_append]; omega,?_,List.prod_append⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (u x) (v x)

end Words

end Six.NestTree
