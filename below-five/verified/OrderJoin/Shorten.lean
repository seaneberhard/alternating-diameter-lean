import OrderJoin.Spin

/-!
# Shortening a word on three prescribed letters

A ball in the directed graph on ordered triples must stop growing by
step N^3. One step of equality makes its endpoint set invariant under
every generator.
-/
open Finset Equiv ShortNormal
open scoped Classical
noncomputable section
namespace TwoReadings

theorem stabilize {β : Type*} [Fintype β] (B : ℕ → Finset β)
    (inc : ∀ m, B m ⊆ B (m+1)) : ∃ m ≤ Fintype.card β, B (m+1) ⊆ B m := by
  by_contra! h
  have gain : ∀ m ≤ Fintype.card β+1, m ≤ (B m).card := by
    intro m
    induction m with
    | zero => exact fun _ => Nat.zero_le _
    | succ m ih =>
      intro le
      exact (Nat.succ_le_succ (ih (by omega))).trans
        (card_lt_card (show B m ⊂ B (m+1) from ⟨inc m,h _ (by omega)⟩))
  have t := (gain _ le_rfl).trans (card_le_univ _)
  omega

variable {Ω : Type*} [Fintype Ω] (S : Set (Perm Ω)) (i a b : Ω)
local notation "N" => Fintype.card Ω

def endpoints (m : ℕ) : Finset (Ω × Ω × Ω) :=
  univ.filter fun z => ∃ g, Path S m g ∧ (g i,g a,g b) = z

theorem endpoint {m : ℕ} {z : Ω × Ω × Ω} :
    z ∈ endpoints S i a b m ↔ ∃ g, Path S m g ∧ (g i,g a,g b) = z :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem compact {k : ℕ} {g : Perm Ω} (p : Path S k g) :
    ∃ h, Path S (N^3) h ∧ h i = g i ∧ h a = g a ∧ h b = g b := by
  have inc : ∀ m, endpoints S i a b m ⊆ endpoints S i a b (m+1) := by
    intro m z hz
    obtain ⟨f,q,rfl⟩ := (endpoint _ _ _ _).mp hz
    exact (endpoint _ _ _ _).mpr ⟨_,q.mono (by omega),rfl⟩
  obtain ⟨m,hm,stay⟩ := stabilize _ inc
  have suff : ∀ w : List (Perm Ω), (∀ x ∈ w, x ∈ S) →
      (w.prod i,w.prod a,w.prod b) ∈ endpoints S i a b m := by
    intro w
    induction w with
    | nil =>
      intro _
      exact (endpoint _ _ _ _).mpr ⟨1,Path.zero.mono (Nat.zero_le _),rfl⟩
    | cons x w ih =>
      intro ok
      obtain ⟨u,q,eq⟩ := (endpoint _ _ _ _).mp (ih (fun y hy => ok y (List.mem_cons_of_mem x hy)))
      simp only [Prod.mk.injEq] at eq
      apply stay
      refine (endpoint _ _ _ _).mpr ⟨x*u,
        ((Path.atom (ok x (by simp))).append q).mono (by omega),?_⟩
      rw [List.prod_cons]
      simp only [Perm.mul_apply,eq.1,eq.2.1,eq.2.2]
  obtain ⟨w,ok,_,rfl⟩ := p
  obtain ⟨h,q,eq⟩ := (endpoint _ _ _ _).mp (suff w ok)
  simp only [Prod.mk.injEq] at eq
  have sm : m ≤ N^3 := by
    rw [Fintype.card_prod,Fintype.card_prod,← mul_assoc] at hm
    simpa only [pow_succ,pow_zero,one_mul] using hm
  exact ⟨h,q.mono sm,eq⟩

#print axioms compact
end TwoReadings
end
