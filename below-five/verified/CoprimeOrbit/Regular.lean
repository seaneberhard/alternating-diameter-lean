import CoprimeOrbit.Join

/-!
# A regular vector and a logarithmic test list

Split until each automorphism either acts trivially or has no
nonidentity fixed point. No hypothesis of elementary abelianness
is needed on the group of vectors.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}

open Finset
variable [Finite B]

theorem strictly {Z Y : Subgroup B} (sub : Z ≤ Y) (ne : Z ≠ Y) : Nat.card Z < Nat.card Y :=
  lt_of_not_ge (fun h => ne (eq_of_le_of_card_ge sub h))

omit [Finite B] in
theorem trivial_branch (f : G →* MulAut B) (U : Subgroup G) :
    Certificate f U ⊥ 1 ∅ := by
  refine ⟨one_mem _,by simp,by simp,?_,?_⟩
  · intro a ha _ y hy
    rw [mem_bot.mp hy,map_one]
  intro a ha _ y hy
  rw [mem_bot.mp hy,map_one]

theorem leaf (s : Invariant f U W) (ne : W ≠ ⊥)
    (stop : ∀ a ∈ U, still W f a = ⊥ ∨ still W f a = W) :
    ∃ x P, Certificate f U W x P := by
  have nv : ¬ W ≤ ⊥ := fun h => ne (eq_bot_iff.mpr h)
  obtain ⟨x,hx,non⟩ := Set.not_subset.mp (show ¬ (W:Set B) ⊆ ((⊥:Subgroup B):Set B) from nv)
  have ex : x ≠ 1 := fun e => non (mem_bot.mpr e)
  have b : 1 < Nat.card W := by simpa using strictly bot_le ne.symm
  have good (a : G) (h : still W f a = W) : ∀ y ∈ W, f a y = y :=
    fun _ m => (mem_still.mp (show _ ∈ still W f a from h.ge m)).2
  refine ⟨x,{x},hx,by simpa using (show 2 ≤ Nat.card W from b),by simpa using ex,?_,?_⟩
  · intro a ha fix
    refine good _ ((stop _ ha).resolve_left (fun e => non ?_))
    exact e ▸ mem_still.mpr ⟨hx,fix⟩
  intro a ha no
  refine good _ ((stop _ ha).resolve_left ?_)
  intro e
  have h := orders W f a
  rw [e,card_bot,one_mul] at h
  apply no x (mem_singleton_self _)
  rwa [eq_of_le_of_card_ge (moved_le s ha) h.ge]

theorem build {W : Subgroup B} (s : Invariant f U W) (c : Compatible f U)
    (cp : Nat.Coprime (Nat.card U) (Nat.card B)) :
    ∃ x P, Certificate f U W x P := by
  by_cases e : W = ⊥
  · subst W
    exact ⟨_,_,trivial_branch f U⟩
  by_cases finish : ∀ a ∈ U, still W f a = ⊥ ∨ still W f a = W
  · exact leaf s e finish
  push Not at finish
  obtain ⟨a,ha,m,r⟩ := finish
  have l := still_le W f a
  have t := moved_le s ha
  have p := keep_still s c ha
  have q := keep_moved s c ha
  have s₁ : Nat.card (still W f a) < Nat.card W := strictly l r
  have s₂ : Nat.card (moved W f a) < Nat.card W := by
    have large : 1 < Nat.card (still W f a) := by simpa using strictly bot_le m.symm
    have t := Nat.mul_lt_mul_of_pos_right large (show 0 < Nat.card (moved W f a) from Nat.card_pos)
    rwa [one_mul,orders] at t
  obtain ⟨x,P,h⟩ := build p c cp
  obtain ⟨y,Q,k⟩ := build q c cp
  exact ⟨_,_,combine l t p q (fun _ => apart cp ha) (orders W f a) h k⟩
termination_by Nat.card W
decreasing_by all_goals assumption

theorem certificate (c : Compatible f U) (cp : Nat.Coprime (Nat.card U) (Nat.card B)) :
    ∃ x P, Certificate f U ⊤ x P := build (fun _ _ _ _ => mem_top _) c cp

#print axioms build
#print axioms certificate
end CoprimeOrbit
end
