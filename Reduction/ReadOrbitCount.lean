import Reduction.ReadForget

/-! Section 7. Mark one letter per large orbit. The partial record
has already fixed every letter of P outside D. -/

noncomputable section
namespace Babai.Alt.Reading
open Finset Real Classical Vtlean.NonVN Nest Finish Paths Blocks

variable {n a b L : ℕ} {S W : Finset (A n)} {P D : Finset (Fin n)} {r δ : ℝ}

theorem orbit_few (hn : 25 ≤ n) (hd : D.card = ⌈(P.card:ℝ)/5⌉₊)
    (bad : Finset (Fin n)) (few : (bad.card:ℝ) ≤ (n:ℝ)/100) :
    4 * (D.card + bad.card) ≤ n := by
  have hP : (P.card:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using card_le_univ P)
  have cap : (D.card:ℝ) < (P.card:ℝ)/5 + 1 := by
    rw [hd]
    exact Nat.ceil_lt_add_one (by positivity)
  have nr : (25:ℝ) ≤ n := by exact_mod_cast hn
  have h : (4:ℝ) * ((D.card:ℝ) + bad.card) ≤ n := by linarith only [cap,hP,nr,few]
  exact_mod_cast h

/-- Keep a representative of each orbit meeting the set of good starts. -/
theorem orbit_markers (hn : 1 ≤ n) (H : Subgroup (A n)) (good : Finset (Fin n))
    (large : ∀ x ∈ good, (n:ℝ)^(1-δ/2) ≤ ((orb H x).card:ℝ)) :
    ∃ M : Finset (Fin n), (M.card:ℝ) ≤ (n:ℝ)^(δ/2) ∧
      ∀ x ∈ good, ∃ y ∈ M, x ∈ orb H y := by
  let U := good.image (orb H)
  have disj : (U : Set (Finset (Fin n))).PairwiseDisjoint (fun O => O) := by
    intro O hO T hT ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hO
    obtain ⟨y,_,rfl⟩ := mem_image.mp hT
    exact disjoint_left.mpr fun _ hx hy => ne (same_orb hx hy)
  have total : ∑ O ∈ U, O.card ≤ n := by
    rw [← card_biUnion disj]
    simpa using card_le_univ (U.biUnion fun O => O)
  have cost : (U.card:ℝ) * (n:ℝ)^(1-δ/2) ≤ n := by
    rw [← nsmul_eq_mul, ← sum_const]
    have t : (∑ O ∈ U, (O.card:ℝ)) ≤ n := by exact_mod_cast total
    refine le_trans ?_ t
    apply sum_le_sum
    intro O hO
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hO
    exact large x hx
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have price : (U.card:ℝ) ≤ (n:ℝ)^(δ/2) := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos np (1-δ/2))
    rw [← rpow_add np, show δ/2+(1-δ/2) = 1 by ring, rpow_one]
    exact cost
  have pick (O : Finset (Fin n)) : ∃ y : Fin n, O ∈ U → orb H y = O := by
    by_cases hO : O ∈ U
    · obtain ⟨x,_,e⟩ := mem_image.mp hO
      exact ⟨x,fun _ => e⟩
    exact ⟨⟨0,hn⟩,fun h => (hO h).elim⟩
  choose y hy using pick
  refine ⟨U.image y,(Nat.cast_le.mpr card_image_le).trans price,?_⟩
  intro x hx
  have e : orb H x ∈ U := mem_image_of_mem _ hx
  refine ⟨y (orb H x),mem_image_of_mem _ e,?_⟩
  rw [hy _ e]
  exact orb_self H x

/-- Equality of the conjugate lists propagates agreement throughout an orbit. -/
theorem orbit_agree {v w : A n} (Y : Fin b → A n)
    (c : ∀ i, v * Y i * v⁻¹ = w * Y i * w⁻¹)
    {x y : Fin n} (mark : v.val y = w.val y)
    (hx : x ∈ orb (Subgroup.closure (Set.range Y)) y) :
    v.val x = w.val x := by
  have central (g : A n) (hg : g ∈ Subgroup.closure (Set.range Y)) :
      Commute (v⁻¹*w) g := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      have h := commute_of_same_conjugate (w:=v⁻¹) (v:=w⁻¹) (c:=Y i)
        (by simpa only [inv_inv] using c i)
      rw [inv_inv] at h
      exact h
    | one => exact Commute.one_right _
    | mul _ _ _ _ a b => exact a.mul_right b
    | inv _ _ a => exact a.inv_right
  have fixed : (v⁻¹*w).val y = y := by
    change v.val.symm (w.val y) = y
    rw [← mark,Equiv.symm_apply_apply]
  obtain ⟨g,rfl⟩ := mem_orb.mp hx
  have eq : ((v⁻¹*w)*g.val).val y = g.val.val y := by
    rw [(central g.val g.property).eq]
    change g.val.val ((v⁻¹*w).val y) = g.val.val y
    rw [fixed]
  change v.val.symm (w.val (g.val.val y)) = g.val.val y at eq
  rw [Equiv.symm_apply_eq] at eq
  exact eq.symm

/-- The only unrecovered letters are the forgotten ones and the exceptional starts. -/
theorem orbit_count (hr : 0 ≤ r) (far : Far S r) (hD : D ⊆ P)
    (sub : W ⊆ ball S (2*r))
    (keep : ∀ w ∈ W, rename w.val D = D ∧ Fixes (P \ D) w.val)
    (Y : Fin b → A n) (ok : ∀ i, Y i ∈ ball S (4*r) ∧ Fixes P (Y i).val)
    (M bad : Finset (Fin n)) (few : 4 * (D.card + bad.card) ≤ n)
    (cover : ∀ x : Fin n, x ∉ P → x ∉ bad → ∃ y ∈ M,
      x ∈ orb (Subgroup.closure (Set.range Y)) y) :
    W.card ≤ (pointwise S r P).card ^ b * n ^ M.card := by
  let code (w : A n) := (fun i => w * Y i * w⁻¹, viewAt M w)
  let R := pool (pointwise S r P) b ×ˢ (univ : Finset (↥M → Fin n))
  have card : R.card = (pointwise S r P).card ^ b * n ^ M.card := by
    simp only [R,card_product,pool_card,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
  rw [← card]
  apply card_le_card_of_injOn code
  · intro w hw
    have sw := partialRecord_setwise hD (sub hw) (keep w hw).1 (keep w hw).2
    have inv : w⁻¹ ∈ setwise S r P := by
      refine mem_filter.mpr ⟨mem_ball_inv (sub hw),?_⟩
      have e : rename w.val P = P := (mem_filter.mp sw).2
      change rename w.val⁻¹ P = P
      simpa only [e] using rename_inv w.val P
    refine mem_product.mpr ⟨pool_mem.mpr ?_,mem_univ _⟩
    intro i
    change w * Y i * w⁻¹ ∈ pointwise S r P
    simpa only [Blocks.back, inv_inv] using Finish.back_mem hr inv (ok i).1 (ok i).2
  intro v hv w hw e
  obtain ⟨c,mark⟩ := Prod.mk.inj e
  have eq (x : Fin n) (hd : x ∉ D) (hb : x ∉ bad) : v.val x = w.val x := by
    by_cases h : x ∈ P
    · have hx := mem_sdiff.mpr ⟨h,hd⟩
      exact ((keep v hv).2 x hx).trans ((keep w hw).2 x hx).symm
    obtain ⟨y,hy,hx⟩ := cover x h hb
    exact orbit_agree Y (fun i => congrFun c i) (Law.seen_eq.mp mark y hy) hx
  have small : moved (v⁻¹*w) ⊆ D ∪ bad := by
    intro x hx
    by_contra h
    have hD' : x ∉ D := fun a => h (mem_union.mpr (.inl a))
    have hb : x ∉ bad := fun a => h (mem_union.mpr (.inr a))
    apply (Equiv.Perm.mem_support.mp hx)
    change v.val.symm (w.val x) = x
    rw [← eq x hD' hb,Equiv.symm_apply_apply]
  have len : v⁻¹*w ∈ ball S (4*r) := by
    rw [show 4*r = 2*r+2*r by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (sub hv)) (sub hw)
  by_contra ne
  have lt := far _ len (mt inv_mul_eq_one.mp ne)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left 4
    ((card_le_card small).trans (card_union_le D bad))).trans few)) lt

theorem orbit_count_large (hn : 1 ≤ n) (hr : 0 ≤ r) (far : Far S r)
    (hD : D ⊆ P) (sub : W ⊆ ball S (2*r))
    (keep : ∀ w ∈ W, rename w.val D = D ∧ Fixes (P \ D) w.val)
    (Y : Fin b → A n) (ok : ∀ i, Y i ∈ ball S (4*r) ∧ Fixes P (Y i).val)
    (bad : Finset (Fin n)) (few : 4 * (D.card + bad.card) ≤ n)
    (large : ∀ x : Fin n, x ∉ P → x ∉ bad →
      (n:ℝ)^(1-δ/2) ≤ ((orb (Subgroup.closure (Set.range Y)) x).card:ℝ)) :
    ∃ s : ℕ, (s:ℝ) ≤ (n:ℝ)^(δ/2) ∧ W.card ≤ (pointwise S r P).card ^ b * n ^ s := by
  let good := (univ : Finset (Fin n)).filter fun x => x ∉ P ∧ x ∉ bad
  obtain ⟨M,price,all⟩ := orbit_markers (δ:=δ) hn (Subgroup.closure (Set.range Y)) good
    (fun x hx => large x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2)
  exact ⟨M.card,price,orbit_count hr far hD sub keep Y ok M bad few
    (fun x hx hb => all x (mem_filter.mpr ⟨mem_univ _,hx,hb⟩))⟩

/-- The one-letter endpoints all lie in the generated orbit. -/
theorem path_orbit_card (Y : Fin (a+a) → A n) (x : Fin n) (L : ℕ) :
    (endpoints (Babai.Alt.singleton x) L (produce Subtype.val Y)).card ≤
      (orb (Subgroup.closure (Set.range Y)) x).card := by
  let H := Subgroup.closure (Set.range Y)
  let X := Babai.Alt.singleton x
  have step (l : List (Fin (a+a))) :
      dest X (produce Subtype.val Y) l 0 ∈ orb H x := by
    induction l with
    | nil => rw [Paths.start]; exact orb_self H x
    | cons i l ih =>
      rw [← orb_shift ih]
      exact mem_orb.mpr ⟨⟨Y i,Subgroup.subset_closure (Set.mem_range_self i)⟩,rfl⟩
  refine card_le_card_of_injOn (fun z : Tuples n 1 => z 0) ?_ ?_
  · intro z hz
    obtain ⟨l,_,rfl⟩ := mem_image.mp hz
    exact step l
  intro u _ v _ h
  exact Function.Embedding.ext fun i => by rw [Subsingleton.elim i 0]; exact h

theorem orbit_count_endpoints (hn : 1 ≤ n) (hr : 0 ≤ r) (far : Far S r)
    (hD : D ⊆ P) (sub : W ⊆ ball S (2*r))
    (keep : ∀ w ∈ W, rename w.val D = D ∧ Fixes (P \ D) w.val)
    (Y : Fin (a+a) → A n) (ok : ∀ i, Y i ∈ ball S (4*r) ∧ Fixes P (Y i).val)
    (bad : Finset (Fin n)) (few : 4 * (D.card + bad.card) ≤ n)
    (large : ∀ x : Fin n, x ∉ P → x ∉ bad → (n:ℝ)^(1-δ/2) ≤
      ((endpoints (Babai.Alt.singleton x) L (produce Subtype.val Y)).card:ℝ)) :
    ∃ s : ℕ, (s:ℝ) ≤ (n:ℝ)^(δ/2) ∧ W.card ≤ (pointwise S r P).card ^ (a+a) * n ^ s := by
  exact orbit_count_large hn hr far hD sub keep Y ok bad few
    (fun x hp hb => (large x hp hb).trans (Nat.cast_le.mpr (path_orbit_card Y x L)))

end Babai.Alt.Reading
end
