import Improved.UnionBound

/-!
# Pins needed to preserve a lower and an upper set
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


/-- The permutations on which the pins impose a constraint. -/
def Allowed (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (g : A n) : Prop :=
  g ∈ ball S r ∧ Pins g T

lemma Allowed.mono (h : Allowed S r T g) (a : r ≤ s) (b : P ⊆ T) :
    Allowed S s P g := ⟨ball_mono a h.1,fun x p => h.2 x (b p)⟩

lemma Allowed.turn (h : Allowed S s (pull σ T) g) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : σ ∈ ball S r) (a : s+2*r ≤ t) :
    Allowed S t T (σ*g*σ⁻¹) := by
  refine ⟨ball_mono a (conjugate_length hs hr h.1 hw),?_⟩
  intro x hx
  change σ.val (g.val (σ.val.symm x)) = x
  rw [h.2 _ (by rw [pull_eq]; exact mem_image_of_mem _ hx),σ.val.apply_symm_apply]

lemma turn_letter (σ g : A n) (x : Fin n) :
    (σ*g*σ⁻¹).val (σ.val x) = σ.val (g.val x) := by
  change σ.val (g.val (σ.val.symm (σ.val x))) = _
  rw [σ.val.symm_apply_apply]

lemma pin_union (P Q : Finset (Fin n)) (a : (P.card:ℝ) ≤ r)
    (b : (Q.card:ℝ) ≤ s) : ((P ∪ Q).card:ℝ) ≤ r+s :=
  (Nat.cast_le.mpr (card_union_le _ _)).trans (by rw [Nat.cast_add]; exact add_le_add a b)

structure Guard (S : Finset (A n)) (r : ℝ) (P U V : Finset (Fin n)) : Prop where
  sub : U ⊆ V
  act : ∀ {g}, Allowed S r P g → ∀ {x}, x ∈ U → g.val x ∈ V

structure Guarded (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) (F J : Rows n) : Prop where
  sub : F ≤ J
  act : ∀ {g}, Allowed S r P g → ∀ {x y}, y ∈ F x → g.val y ∈ J (g.val x)

lemma guard_all : Guard S r ∅ univ univ := ⟨le_rfl,fun {_} _ {_} _ => mem_univ _⟩

lemma guard_start (x : Fin n) : Guard S r {x} {x} {x} := by
  refine ⟨le_rfl,?_⟩
  intro g hg y hy
  rw [mem_singleton.mp hy,hg.2 x (mem_singleton_self _)]
  exact mem_singleton_self _

lemma Guard.down (h : Guard S r P U V) (l : s ≤ r) : Guard S s P U V :=
  ⟨h.sub,fun b => h.act (b.mono l Subset.rfl)⟩

lemma Guarded.down (h : Guarded S r P F J) (l : s ≤ r) : Guarded S s P F J :=
  ⟨h.sub,fun b => h.act (b.mono l Subset.rfl)⟩

lemma Guard.move (h : Guard S t P U V) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : σ ∈ ball S r) (a : s+2*r ≤ t) :
    Guard S s (pull σ P) (pull σ U) (pull σ V) := by
  refine ⟨pull_subset σ h.sub,?_⟩
  intro g hg x hx
  have f := h.act (hg.turn hr hs hw a) (in_pull.mp hx)
  rwa [turn_letter,←in_pull] at f

lemma Guarded.move (h : Guarded S t P F J) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : σ ∈ ball S r) (a : s+2*r ≤ t) :
    Guarded S s (pull σ P) (label σ F) (label σ J) := by
  refine ⟨label_sub σ h.sub,?_⟩
  intro g hg x y hx
  have f := h.act (hg.turn hr hs hw a) (in_label.mp hx)
  rwa [turn_letter,turn_letter,←in_label] at f

lemma Guard.meet (h : Guard S r P U V) (e : Guard S r Q W Y) :
    Guard S r (P ∪ Q) (U ∩ W) (V ∩ Y) := by
  refine ⟨inter_subset_inter h.sub e.sub,?_⟩
  intro g hg x hx
  obtain ⟨a,b⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨h.act (hg.mono le_rfl subset_union_left) a,
    e.act (hg.mono le_rfl subset_union_right) b⟩

lemma Guard.step (h : Guard S r P U V) (e : Guarded S r Q F J) :
    Guard S r (P ∪ Q) (cover F U) (cover J V) := by
  refine ⟨cover_sub e.sub h.sub,?_⟩
  intro g hg x hx
  obtain ⟨z,hz,hx⟩ := in_cover.mp hx
  exact in_cover.mpr ⟨_,h.act (hg.mono le_rfl subset_union_left) hz,
    e.act (hg.mono le_rfl subset_union_right) hx⟩

lemma Guarded.row (h : Guarded S r P F J) (x : Fin n) :
    Guard S r (insert x P) (F x) (J x) := by
  refine ⟨h.sub x,?_⟩
  intro g hg y hy
  have a := h.act (hg.mono le_rfl (subset_insert _ _)) hy
  rwa [hg.2 x (mem_insert_self _ _)] at a

def joinRows (F J : Rows n) : Rows n := fun x => cover J (F x)

lemma Guarded.join (h : Guarded S r P F J) (e : Guarded S r Q F' J') :
    Guarded S r (P ∪ Q) (joinRows F F') (joinRows J J') := by
  refine ⟨fun x => cover_sub e.sub (h.sub x),?_⟩
  intro g hg x y hy
  obtain ⟨z,hz,hy⟩ := in_cover.mp hy
  exact in_cover.mpr ⟨_,h.act (hg.mono le_rfl subset_union_left) hz,
    e.act (hg.mono le_rfl subset_union_right) hy⟩

lemma col_join (F J : Rows n) : col (joinRows F J) = joinRows (col J) (col F) := by
  ext u v
  simp only [joinRows,in_col,in_cover]
  exact exists_congr fun z => and_comm

lemma Caps.join (h : Caps F a) (e : Caps J b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Caps (joinRows F J) (a*b) := by
  constructor
  · intro x
    exact (e.price _).trans (mul_le_mul_of_nonneg_right (h.out x) hb)
  intro x
  rw [col_join,mul_comm a b]
  exact (h.flip.price _).trans (mul_le_mul_of_nonneg_right (e.inn x) ha)

end Diameter250.Initial.Duo
