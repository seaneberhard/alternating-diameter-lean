import Reduction.ReadArrowUniform
import Six.MomentPlacement

/-!
The common fixed letters in paper.tex, lines 401–406 and 423–434.
The event prescribing two disjoint tuples is one ordinary tuple event.
For a function of the second image set each ordering has equal weight,
so the conditional average is over subsets of the complementary alphabet.
-/

noncomputable section
open Finset Babai Babai.Alt
open scoped Classical
namespace Six.MomentDisintegrate

variable {n k p m : ℕ} {C : Finset (A n)} {ν : Law C}

/-- Read a finite set of letters in a fixed order. -/
def listed (D : Finset (Fin n)) : Tuples n D.card :=
  D.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem listed_image (D : Finset (Fin n)) : univ.image (listed D) = D := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (D.equivFin.symm i).property
  · intro hx
    exact mem_image.mpr ⟨D.equivFin ⟨x,hx⟩, mem_univ _,
      congrArg Subtype.val (D.equivFin.symm_apply_apply ⟨x,hx⟩)⟩

theorem apart_listed {R : Tuples n p} {D : Finset (Fin n)} (dis : ∀ i, R i ∉ D) :
    Apart R (listed D) := by
  intro i j e
  apply dis i
  rw [e]
  exact (D.equivFin.symm j).property

/-- A simultaneous prescription on two disjoint tuples. -/
def join (P : Tuples n p) (Y : Tuples n m) (h : Apart P Y) : Tuples n (p+m) :=
  h.join.choose

@[simp] theorem cut_join (P : Tuples n p) (Y : Tuples n m) (h : Apart P Y) :
    cut p m (join P Y h) = (P,Y) := h.join.choose_spec

@[simp] theorem join_left (P : Tuples n p) (Y : Tuples n m) (h : Apart P Y) (i : Fin p) :
    join P Y h (Fin.castAddEmb m i) = P i :=
  DFunLike.congr_fun (congrArg Prod.fst (cut_join P Y h)) i

@[simp] theorem join_right (P : Tuples n p) (Y : Tuples n m) (h : Apart P Y) (i : Fin m) :
    join P Y h (Fin.natAddEmb p i) = Y i :=
  DFunLike.congr_fun (congrArg Prod.snd (cut_join P Y h)) i

theorem joint_eq {P R : Tuples n p} {X Y : Tuples n m}
    (hr : Apart R X) (hp : Apart P Y) (v : A n) :
    (v • R = P ∧ v • X = Y) ↔ v • join R X hr = join P Y hp := by
  rw [← (cut_inj p m).eq_iff (a := v • join R X hr), cut_action, cut_join, cut_join,
    Prod.smul_mk, Prod.mk.injEq]

theorem joint_prob {P R : Tuples n p} {X Y : Tuples n m}
    (hr : Apart R X) (hp : Apart P Y) :
    ν.prob (fun v => v • R = P ∧ v • X = Y) =
      ν.prob (fun v => v • join R X hr = join P Y hp) :=
  ν.prob_congr fun v _ => joint_eq hr hp v

theorem apart_subset (P : Tuples n p) (Y : Tuples n m) :
    Apart P Y ↔ univ.image Y ⊆ univ \ univ.image P := by
  constructor
  · intro h x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro bad
    obtain ⟨i,_,eq⟩ := mem_image.mp bad
    exact h i j eq
  · intro h i j e
    exact (mem_sdiff.mp (h (mem_image_of_mem Y (mem_univ j)))).2
      (mem_image.mpr ⟨i, mem_univ _, e⟩)

theorem image_card (Y : Tuples n m) : (univ.image Y).card = m := by
  rw [card_image_of_injective _ Y.injective, card_univ, Fintype.card_fin]

theorem complement_card (P : Tuples n p) : (univ \ univ.image P).card = n-p := by
  rw [card_sdiff_of_subset (subset_univ _), image_card, card_univ, Fintype.card_fin]

/-- Fibres of the image map are exactly the orderings of the subset. -/
theorem sum_apart (P : Tuples n p) (m : ℕ) (g : Finset (Fin n) → ℝ) :
    (∑ Y : Tuples n m with Apart P Y, g (univ.image Y)) =
      (m.factorial:ℝ) * ∑ U ∈ (univ \ univ.image P).powersetCard m, g U := by
  let A := univ \ univ.image P
  let S := univ.filter (fun Y : Tuples n m => Apart P Y)
  let label (Y : Tuples n m) := univ.image Y
  have maps : ∀ Y ∈ S, label Y ∈ A.powersetCard m := fun Y hY =>
    mem_powersetCard.mpr ⟨(apart_subset P Y).mp (mem_filter.mp hY).2, image_card Y⟩
  rw [← sum_fiberwise_of_maps_to maps (fun Y => g (label Y)), mul_sum]
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hU
  have fibre : (S.filter fun Y => label Y = U) = trays m U := by
    ext Y
    simp only [S, mem_filter, mem_univ, true_and, mem_trays]
    constructor
    · intro h i
      rw [← h.2]
      exact mem_image_of_mem Y (mem_univ i)
    · intro h
      have eq : label Y = U := by
        refine eq_of_subset_of_card_le ?_ (by rw [card]; exact (image_card Y).ge)
        intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        exact h i
      exact ⟨(apart_subset P Y).mpr (eq.le.trans sub), eq⟩
  calc
    _ = ∑ _Y ∈ S.filter (fun Y => label Y = U), g U :=
      sum_congr rfl fun _ hY => congrArg g (mem_filter.mp hY).2
    _ = _ := by
      rw [fibre, sum_const, nsmul_eq_mul, trays_card, slots, card, Nat.descFactorial_self]

/-- Exact disintegration with an arbitrary ordered second tuple. -/
theorem ordered (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (P R : Tuples n p) (X : Tuples n m) (g : Finset (Fin n) → ℝ)
    (room : p+m ≤ 2*k) (dis : Apart R X) :
    (∑ Y : Tuples n m with Apart P Y,
      ν.prob (fun v => v • R = P ∧ v • X = Y) * g (univ.image Y)) =
      ν.prob (fun v => v • R = P) *
        (∑ U ∈ (univ \ univ.image P).powersetCard m, g U) /
        ((univ \ univ.image P).card.choose m:ℝ) := by
  let f (Y : Tuples n m) := if Apart P Y then g (univ.image Y) else 0
  have off : Avoids P f := fun Y hy => by
    by_contra bad
    exact hy (ite_eq_right bad)
  have h := Reading.Arrow.uniform_apart exacts P R X f off room dis
  rw [joint_test] at h
  simp only [f, ite_mul, zero_mul, ← sum_filter] at h
  rw [sum_apart, slots, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
  refine Eq.trans (sum_congr rfl fun Y _ => mul_comm _ _) (h.trans ?_)
  rw [complement_card, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    mul_div_assoc]

theorem disintegrate (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (P R : Tuples n p) (D : Finset (Fin n)) (g : Finset (Fin n) → ℝ)
    (room : p+D.card ≤ 2*k) (dis : ∀ i, R i ∉ D) :
    (∑ Y : Tuples n D.card with Apart P Y,
      ν.prob (fun v => v • R = P ∧ v • listed D = Y) * g (univ.image Y)) =
      ν.prob (fun v => v • R = P) *
        (∑ U ∈ (univ \ univ.image P).powersetCard D.card, g U) /
        ((univ \ univ.image P).card.choose D.card:ℝ) :=
  ordered exacts P R (listed D) g room (apart_listed dis)

open Six.MomentPlacement

/-- Apply the ordering-free estimate to the pair of squared section masses. -/
theorem placement_bound {q : ℕ} (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (P R : Tuples n p) (D : Finset (Fin n)) (f : Tuples n q → ℝ)
    (room : p+D.card ≤ 2*k) (dis : ∀ i, R i ∉ D) (norm : energy f ≤ 1) :
    (∑ Y : Tuples n D.card with Apart P Y,
      ν.prob (fun v => v • R = P ∧ v • listed D = Y) *
        (∑ φ : ↥(univ.image Y) ↪ Fin q, ∑ ψ : ↥(univ.image Y) ↪ Fin q,
          a f (univ.image Y) φ * a f (univ.image Y) ψ)) ≤
      ν.prob (fun v => v • R = P) *
        ((q.choose D.card : ℝ) / ((n-p).choose D.card:ℝ)) := by
  let A := univ \ univ.image P
  let g (U : Finset (Fin n)) := ∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q, a f U φ * a f U ψ
  refine (disintegrate exacts P R D g room dis).trans_le ?_
  rw [mul_div_assoc, ← complement_card P]
  exact mul_le_mul_of_nonneg_left (mean_placement_pair f A D.card norm) (ν.prob_nonneg _)

end Six.MomentDisintegrate
end
