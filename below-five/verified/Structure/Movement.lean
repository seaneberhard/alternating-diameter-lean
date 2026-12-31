import Ten.HalfSupport

/-!
# Closing the short conjugates

If each new layer of conjugates adds one element outside the previously
generated subgroup, we can double a short subset of that subgroup. Failure
of doubling at any level gives invariance at every subsequent level.
This argument works for arbitrary sets of seeds in any group.
-/

open Finset
open scoped Classical
noncomputable section
namespace ShortNormal

variable {G : Type*} [Group G] {W Y : Set G} {i h : ℕ}

def layer (W Y : Set G) : ℕ → Set G
  | 0 => Y
  | i+1 => layer W Y i ∪ {z | ∃ w ∈ W, ∃ a ∈ layer W Y i, w*a*w⁻¹=z}

def stage (W Y : Set G) (i : ℕ) := Subgroup.closure (layer W Y i)

theorem up : layer W Y i ⊆ layer W Y (i+1) := by
  rw [layer]
  exact Set.subset_union_left

theorem increasing : Monotone (layer W Y) := monotone_nat_of_le_succ (fun _ => up)

theorem push {w a : G} (hw : w ∈ W) (ha : a ∈ layer W Y i) :
    w*a*w⁻¹ ∈ layer W Y (i+1) := by
  rw [layer]
  exact Or.inr ⟨w,hw,a,ha,rfl⟩

def Invariant (W : Set G) (H : Subgroup G) :=
  ∀ w ∈ W, ∀ a ∈ H, w*a*w⁻¹ ∈ H

theorem stay {H : Subgroup G} (start : Y ⊆ (H:Set G)) (stable : Invariant W H)
    (j : ℕ) : layer W Y j ⊆ (H:Set G) := by
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [layer]
    rintro z (hz | ⟨w,hw,a,ha,rfl⟩)
    · exact ih hz
    · exact stable w hw a (ih ha)

theorem blocked (hold : layer W Y (i+1) ⊆ (stage W Y i : Set G)) :
    Invariant W (stage W Y i) := by
  intro w hw
  have le : stage W Y i ≤ (stage W Y i).comap (MulAut.conj w).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    exact hold (push hw ha)
  exact fun _ ha => le ha

theorem escape (bad : ¬Invariant W (stage W Y h)) (lt : i < h) :
    ∃ g ∈ layer W Y (i+1), g ∉ stage W Y i := by
  by_contra! here
  have stable := blocked (show layer W Y (i+1) ⊆ (stage W Y i : Set G) from here)
  have start : Y ⊆ (stage W Y i : Set G) := by
    intro a ha
    exact Subgroup.subset_closure (increasing (Nat.zero_le i) (show a ∈ layer W Y 0 from ha))
  have e : stage W Y h = stage W Y i :=
    le_antisymm ((Subgroup.closure_le _).mpr (stay start stable h))
      (Subgroup.closure_mono (increasing lt.le))
  exact bad (e.symm ▸ stable)

variable {d : Ten.Law.Gauge G} {A R : ℝ}

theorem cost (seed : ∀ a ∈ Y, d.dist a ≤ A) (move : ∀ w ∈ W, d.dist w ≤ R)
    (rp : 0 ≤ R) (j : ℕ) : ∀ a ∈ layer W Y j, d.dist a ≤ A+2*j*R := by
  induction j with
  | zero => simpa [layer] using seed
  | succ j ih =>
    rw [layer]
    rintro z (hz | ⟨w,hw,a,ha,rfl⟩)
    · push_cast
      linarith only [ih z hz,rp]
    · push_cast
      have t := d.triangle (w*a) w⁻¹
      rw [d.rev] at t
      linarith only [t,d.triangle w a,move w hw,ih a ha]

theorem double (seed : ∀ a ∈ Y, d.dist a ≤ A) (move : ∀ w ∈ W, d.dist w ≤ R)
    (rp : 0 ≤ R) (bad : ¬Invariant W (stage W Y h)) (j : ℕ) (le : j ≤ h) :
    ∃ F : Finset G, F.card = 2^j ∧
      ∀ x ∈ F, x ∈ stage W Y j ∧ d.dist x ≤ j*(A+2*h*R) := by
  induction j with
  | zero =>
    refine ⟨{1},by simp,?_⟩
    intro x hx
    rw [mem_singleton.mp hx,d.unit]
    exact ⟨Subgroup.one_mem _,by simp⟩
  | succ j ih =>
    obtain ⟨F,card,f⟩ := ih (by omega)
    obtain ⟨g,mem,out⟩ := escape bad le
    have gc := cost seed move rp h g (increasing le mem)
    have gp := (Subgroup.subset_closure mem : g ∈ stage W Y (j+1))
    have inc : stage W Y j ≤ stage W Y (j+1) := Subgroup.closure_mono up
    have dis : Disjoint F (F.image (fun x => g*x)) := by
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
      have z := (stage W Y j).mul_mem ((f _ hy).1) ((stage W Y j).inv_mem (f x hx).1)
      rw [mul_inv_cancel_right] at z
      exact out z
    refine ⟨F ∪ F.image (fun x => g*x),?_,?_⟩
    · rw [card_union_of_disjoint dis,card_image_of_injective F (mul_right_injective g),
        card,pow_succ,mul_two]
    · intro y hy
      push_cast
      rcases mem_union.mp hy with hy|hy
      · refine ⟨inc (f _ hy).1,?_⟩
        have e := d.triangle g g⁻¹
        rw [mul_inv_cancel,d.unit,d.rev] at e
        linarith only [e,gc,(f _ hy).2]
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact ⟨Subgroup.mul_mem _ gp (inc (f _ hx).1),
          by linarith only [gc,(f _ hx).2,d.triangle g x]⟩

theorem small (seed : ∀ a ∈ Y, d.dist a ≤ A) (move : ∀ w ∈ W, d.dist w ≤ R)
    (rp : 0 ≤ R)
    (cap : ∀ F : Finset G, (∀ x ∈ F, d.dist x ≤ h*(A+2*h*R)) → F.card < 2^h) :
    Invariant W (stage W Y h) := by
  by_contra bad
  obtain ⟨F,card,f⟩ := double seed move rp bad h le_rfl
  exact (cap F fun x hx => (f x hx).2).ne card

theorem normal {H : Subgroup G} (symm : ∀ w ∈ W, w⁻¹ ∈ W)
    (stable : Invariant W H) : Subgroup.closure W ≤ Subgroup.normalizer (H:Set G) := by
  apply (Subgroup.closure_le _).mpr
  intro w hw
  rw [SetLike.mem_coe,Subgroup.mem_normalizer_iff]
  intro a
  refine ⟨stable w hw a,fun ha => ?_⟩
  have e := stable _ (symm w hw) _ ha
  simpa [mul_assoc] using e

def orbit (W Y : Set G) := {z | ∃ w ∈ Subgroup.closure W, ∃ y ∈ Y, w*y*w⁻¹=z}

theorem generated (symm : ∀ w ∈ W, w⁻¹ ∈ W) (stable : Invariant W (stage W Y h)) :
    Subgroup.closure (orbit W Y) = stage W Y h := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨w,hw,y,hy,rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp (normal symm stable hw) y).mp
      (Subgroup.subset_closure (increasing (Nat.zero_le h) (show y ∈ layer W Y 0 from hy)))
  · apply Subgroup.closure_mono
    clear stable
    induction h with
    | zero =>
      intro y hy
      exact ⟨1,Subgroup.one_mem _,y,hy,by simp⟩
    | succ h ih =>
      rw [layer]
      rintro _ (hy | ⟨w,hw,a,ha,rfl⟩)
      · exact ih hy
      · obtain ⟨v,hv,y,hy,rfl⟩ := ih ha
        exact ⟨w*v,Subgroup.mul_mem _ (Subgroup.subset_closure hw) hv,y,hy,
          by simp [mul_assoc]⟩

#print axioms small
#print axioms generated

end ShortNormal
end

