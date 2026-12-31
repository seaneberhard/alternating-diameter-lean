import Turn.Score

/-!
# Retaining a nontrivial part of the abelian group

We follow one orbit of letter stabilizers. Upon passage to a smaller
group choose a minimal invariant subgroup inside the current one.
Some member of the old orbit misses part of it. Its new orbit
continues to detect every nonidentity element of the smaller subgroup.
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
    {X Y : Set Ω} {U J H V R : Subgroup G} {x y z : Ω} {b q n k d : ℕ}
variable {B : Type*} [CommGroup B] {f : G →* MulAut B} {W T L : Subgroup B}
    {obs : Ω → Subgroup B}


def Obeys (f : G →* MulAut B) (obs : Ω → Subgroup B) :=
  ∀ g : G, ∀ x : Ω, ∀ b ∈ obs x, f g b ∈ obs (g • x)

structure Window (f : G →* MulAut B) (obs : Ω → Subgroup B) (H : Subgroup G)
    (x : Ω) (W : Subgroup B) : Prop where
  ne : W ≠ ⊥
  inv : Invariant f H W
  see : ∀ b ∈ W, (∀ y ∈ orbit H x, b ∈ obs y) → b = 1

structure Atom (f : G →* MulAut B) (H : Subgroup G) (W : Subgroup B) : Prop where
  ne : W ≠ ⊥
  inv : Invariant f H W
  least : ∀ T ≤ W, T ≠ ⊥ → Invariant f H T → W ≤ T

theorem atom [Finite B] (f : G →* MulAut B) (H : Subgroup G)
    (ne : W ≠ ⊥) (inv : Invariant f H W) : ∃ T ≤ W, Atom f H T := by
  let _ := Fintype.ofFinite (Subgroup B)
  let S := univ.filter (fun T : Subgroup B => T ≤ W ∧ T ≠ ⊥ ∧ Invariant f H T)
  have non : S.Nonempty := ⟨W,mem_filter.mpr ⟨mem_univ _,le_rfl,ne,inv⟩⟩
  obtain ⟨T,m,small⟩ := exists_min_image S (fun T => Nat.card T) non
  obtain ⟨sub,a,b⟩ := (mem_filter.mp m).2
  refine ⟨T,sub,a,b,?_⟩
  intro Y hy c d
  exact (eq_of_le_of_card_ge hy
    (small _ (mem_filter.mpr ⟨mem_univ _,hy.trans sub,c,d⟩))).ge

theorem Atom.view (a : Atom f H W) (r : Obeys f obs) (reject : ¬ W ≤ obs x) :
    Window f obs H x W := by
  let T := W ⊓ ⨅ y ∈ orbit H x, obs y
  have h (b : B) : b ∈ T ↔ b ∈ W ∧ ∀ y ∈ orbit H x, b ∈ obs y := by
    simp only [T,Subgroup.mem_inf,mem_iInf]
  have inv : Invariant f H T := by
    intro g hg b hb
    obtain ⟨w,s⟩ := (h b).mp hb
    refine (h _).mpr ⟨a.inv _ hg _ w,?_⟩
    intro y hy
    have m := orbital_stable H x _ (H.inv_mem hg) _ hy
    simpa only [smul_inv_smul] using r g _ _ (s _ m)
  have eq : T = ⊥ := by
    by_contra ne
    have p := a.least T inf_le_left ne inv
    exact reject (fun b hb => ((h _).mp (p hb)).2 _ (mem_orbit_self _))
  refine ⟨a.ne,a.inv,?_⟩
  intro b hb fixed
  have m := (h b).mpr ⟨hb,fixed⟩
  rwa [eq,mem_bot] at m

theorem Window.child [Finite B] (w : Window f obs H x W)
    (r : Obeys f obs) (sub : V ≤ H) :
    ∃ y ∈ orbit H x, ∃ T : Subgroup B, Window f obs V y T := by
  obtain ⟨T,t,a⟩ := atom f V w.ne (fun g hg => w.inv g (sub hg))
  have missing : ∃ y ∈ orbit H x, ¬ T ≤ obs y := by
    by_contra! no
    apply a.ne
    exact (eq_bot_iff_forall _).mpr (fun b hb => w.see b (t hb)
      (fun y hy => no _ hy hb))
  obtain ⟨y,m,p⟩ := missing
  exact ⟨y,m,T,a.view r p⟩

#print axioms Atom.view
#print axioms Window.child
end Turn
end
