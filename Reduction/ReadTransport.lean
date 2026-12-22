import Reduction.Fixing

/-! A single target with good prefixes gives linear-cost transport. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Nest Cube

variable {n k t u : ℕ} {S : Finset (A n)} {W r ε : ℝ}

/-- Letters before position i of an injective tuple. -/
def prefixLetters (x : Tuples n t) (i : Fin t) : Finset (Fin n) :=
  (univ.filter (fun j : Fin t => j.val < i.val)).map x

private lemma prefix_short (x : Tuples n t) (i : Fin t) :
    (prefixLetters x i).card < t := by
  have hs : (univ.filter (fun j : Fin t => j.val < i.val)) ⊆ univ.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro h
    subst j
    exact (lt_irrefl _) (mem_filter.mp hj).2
  have b := card_le_card hs
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
  rw [prefixLetters,card_map]
  exact lt_of_le_of_lt b (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) (by decide))

/-- Choose the target before routing either endpoint. -/
lemma good_prefix_target (x : Tuples n t)
    (h : ∀ i < t, Ordinary S W i ε) (small : (t:ℝ)*ε < 1) :
    ∃ z : Tuples n t, ∀ i, Changes S W (prefixLetters z i) := by
  let bad (i : Fin t) (v : Sym n) := ¬Changes S W (rename v (prefixLetters x i))
  have bound (i : Fin t) (_ : i ∈ univ) : (randomPerm n).prob (bad i) ≤ ε := by
    have c := h _ (prefix_short x i)
    rw [Ordinary,← rename_mean] at c
    exact c
  have p := (randomPerm n).union_bound univ bad (P:=fun v => ∃ i, bad i v)
    (fun _ _ e => e.elim (fun i hi => ⟨i,mem_univ _,hi⟩)) bound
  rw [card_univ,Fintype.card_fin] at p
  obtain ⟨v,_,e⟩ := (randomPerm n).avoid (p.trans_lt small)
  refine ⟨v • x,fun i => ?_⟩
  have a : prefixLetters (v • x) i = rename v (prefixLetters x i) := by
    rw [prefixLetters,prefixLetters,rename,map_map]
    rfl
  rw [a]
  exact by_contra (fun c => e ⟨i,c⟩)

/-- Once the first i letters match, move the next one without disturbing them. -/
lemma route_prefixes (x z : Tuples n t)
    (good : ∀ i, Changes S W (prefixLetters z i)) (hw : 0 ≤ W) :
    Joins S (t*W) x z := by
  have build (a : ℕ) (ha : a ≤ t) :
      ∃ w ∈ ball S ((a:ℝ)*W), ∀ j : Fin t, j.val < a → w.val (x j) = z j := by
    induction a with
    | zero => exact ⟨1,one_ball _ _,fun j hj => False.elim ((Nat.not_lt_zero _) hj)⟩
    | succ a ih =>
      obtain ⟨w,hw',old⟩ := ih (by omega)
      let i : Fin t := ⟨a,ha⟩
      have out : w.val (x i) ∉ prefixLetters z i := by
        intro hm
        obtain ⟨j,hj,hj'⟩ := mem_map.mp hm
        have lt : j.val < i.val := (mem_filter.mp hj).2
        have eq : j = i := x.injective (w.val.injective ((old j lt).trans hj'))
        exact (ne_of_lt lt) (congrArg Fin.val eq)
      have fresh : z i ∉ prefixLetters z i := by
        intro hm
        obtain ⟨j,hj,hj'⟩ := mem_map.mp hm
        exact (ne_of_lt (mem_filter.mp hj).2) (congrArg Fin.val (z.injective hj'))
      obtain ⟨g,hg,move,fix⟩ := good i _ out _ fresh
      refine ⟨g*w,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul,add_comm]
        exact mem_ball_mul hw (by positivity) hg hw'
      intro j hj
      change g.val (w.val (x j)) = z j
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
      · rw [old j lt]
        exact fix _ (mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩)
      have q : j = i := Fin.ext eq
      rw [q]
      exact move
  obtain ⟨w,hw',endpoints⟩ := build t le_rfl
  exact ⟨w,hw',Function.Embedding.ext fun j => endpoints j j.isLt⟩

theorem linear_transport (h : ∀ i < t, Ordinary S W i ε) (hw : 0 ≤ W)
    (small : (t:ℝ)*ε < 1) (x y : Tuples n t) :
    Joins S (2*t*W) x y := by
  obtain ⟨z,hz⟩ := good_prefix_target x h small
  rw [show 2*t*W = t*W+t*W by ring]
  exact (route_prefixes x z hz hw).trans (route_prefixes y z hz hw).symm
    (by positivity) (by positivity)

/-- The smoothing estimate in Fixing assumes positive set size.
At size zero the level-one marginal gives every arrow directly. -/
private lemma ordinary_zero (l : Level S r k) (hk : 1 ≤ k) (hr : r ≤ W)
    (he : 0 ≤ ε) : Ordinary S W 0 ε := by
  let oneTuple (x : Fin n) : Tuples n 1 :=
    ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
  have c : Changes S W ∅ := by
    intro x _ y _
    obtain ⟨g,hg,eq⟩ := (l.restrict hk).transport le_rfl (oneTuple x) (oneTuple y)
    exact ⟨g,ball_mono hr hg,DFunLike.congr_fun eq 0,by simp⟩
  rw [Ordinary,as_law (layer_ready (Nat.zero_le n))]
  apply Law.cap
  intro P hP
  have eq : P = ∅ := card_eq_zero.mp (layer_mem.mp hP)
  rw [eq,bit_no (not_not.mpr c)]
  exact he

/-- The volume step at one radius, with the improved 8tr cost.
The numerical hypothesis on n matches the existing fixer theorem. -/
theorem linear_volume_transport (hn : 10000 ≤ n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (l : Level S r k) (hk : 4 ≤ k)
    (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S r) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^32*(2*r) ∨ ∀ x y : Tuples n t, Joins S (8*t*r) x y := by
  by_cases c : diam S ≤ (n:ℝ)^32*(2*r)
  · exact .inl c
  obtain ⟨h,e⟩ := fixers hn hr hS he c
  let err := (n:ℝ)^2*(4*n*(2*((n:ℝ)^20)⁻¹))
  have nonneg : 0 ≤ err := by unfold err; positivity
  have all (i : ℕ) (hi : i < t) : Ordinary S (2*r+2*r) i err := by
    by_cases zero : i = 0
    · subst i
      exact ordinary_zero l (by omega) (by linarith) nonneg
    have a : Range n k i u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
    have b := Arrows.usual (by linarith : 0 ≤ r) (by linarith) e l a le_rfl
    refine le_trans b ?_
    unfold err
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
    gcongr
  have tiny : (t:ℝ)*err < 1 := by
    have a : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
    calc
      _ ≤ 2*t*err := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) t]) nonneg
      _ ≤ (n:ℝ)*(2*t*err) := le_mul_of_one_le_left (by positivity) a
      _ < 1 := average_tiny hn (by omega : t ≤ n) le_rfl
  right
  intro x y
  rw [show 8*t*r = 2*t*(2*r+2*r) by ring]
  exact linear_transport all (by linarith) tiny x y

/-- The same bound in the interface used for the conversion to a law. -/
theorem linear_volume_step (hn : 10000 ≤ n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (l : Level S r k) (hk : 4 ≤ k) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S r) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^32*(2*r) ∨ Reaches (ball S (8*t*r)) (Tuples n t) := by
  exact (linear_volume_transport hn hS hr l hk htu hu he ratio).imp_right
    (fun h x g => h x (g • x))

end Babai.Alt.Reading
end

