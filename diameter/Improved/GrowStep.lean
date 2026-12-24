import Improved.GrowTrial

/-!
# Growth with a common trial

All candidate images are allowed to change after the new pins are imposed.
The lower set grows by taking neighbours and closing under short words
fixing its anchor.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

abbrev Condition (n : ℕ) := Finset (Fin n) → Fin n → Fin n → Prop

def Done (S : Finset (A n)) : Condition n := fun T x y => ¬ Live S T x y

def Lasts (P : Condition n) := ∀ {T Z : Finset (Fin n)} {x y}, T ⊆ Z → P T x y → P Z x y

lemma State.lasts (S : Finset (A n)) (s e : ℝ) : Lasts (State S s e) :=
  fun h p => State.extend p h

lemma Done.lasts (S : Finset (A n)) : Lasts (Done S) :=
  fun h p a => p (a.fewer h)

lemma always (μ : Babai.Law B) {L : A n → Prop} (p : ∀ v ∈ B, L v) :
    gain ≤ μ.prob L := by
  exact gain_le.trans (μ.lower _ _ fun v hv => (bit_yes (p v hv)).symm.le)

lemma diff_lower {R F I : Finset (Fin n)} (h : I ⊆ R ∪ F) (q : V ⊆ F) :
    (I.card:ℝ) ≤ (#(R \ V):ℝ) + F.card := by
  have t : R ∪ F ⊆ (R \ V) ∪ F := by
    intro i hi
    rcases mem_union.mp hi with l|l
    · by_cases m : i ∈ V
      · exact mem_union_right _ (q m)
      exact mem_union_left _ (mem_sdiff.mpr ⟨l,m⟩)
    exact mem_union_right _ l
  exact_mod_cast (card_le_card (h.trans t)).trans (card_union_le _ _)

lemma union_size (U V : Finset (Fin n)) :
    (#(U ∪ V):ℝ) = (#(U \ V):ℝ) + V.card := by
  have e := card_sdiff_add_card_inter U V
  have t := card_union_add_card_inter U V
  exact_mod_cast (show #(U ∪ V) = #(U \ V) + V.card by omega)

namespace Data
variable (c : Data S)

def Step (P Q : Condition n) :=
  ∀ {T x y}, P T x y → gain ≤ c.μ.prob (fun v => Q (c.add T v) x y)

lemma carry (hv : v ∈ c.B) (hg : g ∈ ball S (cost n)) (pin : Pins g (c.add T v))
    (keep : Bool) :
    ∀ i ∈ spread keep c.G U v.val, g.val i ∈ spread keep c.H (U.image g.val) v.val := by
  have q (i : Fin n) (hi : i ∈ before c.G U v.val) :
      g.val i ∈ before c.H (U.image g.val) v.val := by
    obtain ⟨j,hj,e⟩ := before_iff.mp hi
    exact before_iff.mpr ⟨_,mem_image_of_mem _ hj,c.acts hv hg (c.pinned pin) e⟩
  cases keep
  · exact q
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact mem_union_left _ (mem_image_of_mem _ h)
  exact mem_union_right _ (q _ h)

lemma up_once (keep : Bool) (hs : 0 < s) (ha : 0 ≤ a) (q : Linked S T x y U V)
    (top : (U.card:ℝ) ≤ (1+e)*s) (low : (1-e)*s ≤ (#(U \ V):ℝ))
    (hv : v ∈ c.B) (u : c.loss keep (U ∪ V) v ≤ a*(s*amount keep c.d)) :
    State S (s*amount keep c.d) (e+a) (c.add T v) x y := by
  intro alive
  obtain ⟨R,J,m,l,b,p⟩ := (q.extend (c.extends_set T v)).follow alive
    (spread keep c.G U v.val) (fun W => spread keep c.H W v.val)
    (fun _ hg pin => c.carry hv hg pin keep)
  have k := (Nat.cast_nonneg (α:=ℝ) c.d).trans (amount_ge keep c.d)
  refine ⟨R,J,m,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_le_card b)).trans
    apply (spread_cap keep c.graph.bounded U v.val).trans
    linarith only [mul_le_mul_of_nonneg_right top k,
      mul_nonneg ha (mul_nonneg hs.le k)]
  have z := diff_lower ((united c.graph.sub keep U V v.val).trans
    (union_subset_union l (Subset.refl _))) p
  unfold loss at u
  rw [union_size] at u
  linarith only [u,z,spread_cap keep c.graph.bounded V v.val,mul_le_mul_of_nonneg_right low k]

lemma up (keep : Bool) (hs : 0 < s) (small : e ≤ 1)
    (price : 40*fine n+160*(s*((c.d:ℝ)/n)) ≤ a) :
    c.Step (State S s e) (State S (s*amount keep c.d) (e+a)) := by
  intro T x y p
  by_cases o : Live S T x y
  · obtain ⟨U,V,q,top,lo⟩ := p o
    have b := q.size o
    have t : (#(U ∪ V):ℝ) ≤ 4*s := by
      apply (Nat.cast_le.mpr (card_union_le _ _)).trans
      rw [b,Nat.cast_add]
      linarith only [top,mul_le_mul_of_nonneg_right small hs.le]
    have a0 : 0 ≤ a := by have := c.sample.bounds.1; exact (by positivity : 0 ≤ 40*fine n+160*(s*((c.d:ℝ)/n))).trans price
    apply (c.low_loss keep hs t price).trans
    exact c.μ.prob_mono fun _ hv u => c.up_once keep hs a0 q top lo hv u
  exact always c.μ fun w _ h => (o (h.fewer (c.extends_set T w))).elim

end Data

end Diameter250.Initial.Tri
