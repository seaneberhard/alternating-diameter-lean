import Improved.CellCover

/-!
# Upper bounds for new sets of possible images
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


/-- Possible images by individual words. No closure under products is assumed. -/
def imagesAt (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (x : Fin n) :=
  univ.filter fun y => ∃ g, Allowed S r T g ∧ g.val x = y

@[simp] lemma in_images : y ∈ imagesAt S r T x ↔ ∃ g, Allowed S r T g ∧ g.val x = y := by
  simp [imagesAt]

lemma Allowed.image (h : Allowed S r T g) (x : Fin n) :
    g.val x ∈ imagesAt S r T x := in_images.mpr ⟨g,h,rfl⟩

lemma images_le (h : ∀ g, Allowed S r T g → g.val x ∈ U) :
    imagesAt S r T x ⊆ U := by
  intro y hy
  obtain ⟨g,hg,rfl⟩ := in_images.mp hy
  exact h g hg

def limited (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (M : ℝ) :=
  univ.filter fun x => ((imagesAt S r T x).card:ℝ) ≤ M

@[simp] lemma in_limited : x ∈ limited S r T a ↔ ((imagesAt S r T x).card:ℝ) ≤ a := by
  simp [limited]

lemma pin_limited (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) :
    T ⊆ limited S r T 1 := by
  intro x hx
  exact in_limited.mpr ((Nat.cast_le.mpr (card_le_card
    (images_le (S:=S) (r:=r) (T:=T) (x:=x) (U:={x})
      (fun _ hg => mem_singleton.mpr (hg.2 _ hx))))).trans (by simp))

variable {K M : ℝ}

/-- The graph and the set live at the same scale. -/
structure Kit (S : Finset (A n)) (r a s K b : ℝ) where
  μ : Babai.Law (ball S r)
  draw : Draw μ
  pos : 0 ≤ r
  width : 0 < a
  scale : 0 < s
  factor : a*s=n
  one : 1 ≤ K
  F : Rows n
  J : Rows n
  W : Finset (Fin n)
  Y : Finset (Fin n)
  P : Finset (Fin n)
  Q : Finset (Fin n)
  valid : Guarded S (18*r) P F J
  stable : Guard S (18*r) Q W Y
  cap : Caps J a
  simple : Loopless F
  enough : (1-1/100:ℝ)*n*a ≤ total F
  lo : s^2 ≤ K*W.card
  hi : (Y.card:ℝ) ≤ K*s^2
  cost : (P.card:ℝ)+Q.card ≤ b

namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}

def guards (w : Trial n) :=
  (pull w.1.2 (pull w.1.1.1 D.P) ∪ pull w.1.2 (pull w.1.1.2 D.P)) ∪ pull w.2 D.Q

lemma price (w : Trial n) : ((D.guards w).card:ℝ) ≤ 2*b := by
  unfold guards
  apply le_trans (pin_union _ _ (pin_union _ _ le_rfl le_rfl) le_rfl)
  simp only [pull_size]
  linarith only [D.cost,Nat.cast_nonneg (α:=ℝ) D.Q.card]

lemma valid_for (hw : w ∈ ((ball S r ×ˢ ball S r) ×ˢ ball S r) ×ˢ ball S r)
    (h : Allowed S (10*r) (D.guards w) g) {u : Fin n}
    (e : u ∈ cell D.F D.W x y w) :
    g.val u ∈ cell D.J D.Y (g.val x) (g.val y) w := by
  simp only [mem_product] at hw
  have p := D.pos
  have f := D.valid.move p (by linarith : 0 ≤ 16*r) hw.1.1.1 (by linarith)
  have j := D.valid.move p (by linarith : 0 ≤ 16*r) hw.1.1.2 (by linarith)
  have ft : Guarded S (10*r) _ _ _ :=
    f.move p (by linarith) hw.1.2 (by linarith)
  have jt : Guarded S (10*r) _ _ _ :=
    j.move p (by linarith) hw.1.2 (by linarith)
  have st : Guard S (10*r) _ _ _ :=
    D.stable.move p (by linarith) hw.2 (by linarith)
  unfold cell meetRows leftRows rightRows at e ⊢
  simp only [mem_inter] at e ⊢
  exact ⟨⟨ft.act (h.mono le_rfl (subset_union_left.trans subset_union_left)) e.1.1,
    jt.act (h.mono le_rfl (subset_union_right.trans subset_union_left)) e.1.2⟩,
    st.act (h.mono le_rfl subset_union_right) e.2⟩

lemma implied (hw : w ∈ ((ball S r ×ˢ ball S r) ×ˢ ball S r) ×ˢ ball S r)
    (ne : x ≠ y) (e : z ∈ cell D.F D.W x y w) :
    imagesAt S (10*r) (T ∪ D.guards w) z ⊆
      (imagesAt S (10*r) T x).biUnion fun i =>
        ((imagesAt S (10*r) T y).erase i).biUnion fun j => cell D.J D.Y i j w := by
  apply images_le
  intro g hg
  have t : Allowed S (10*r) T g := hg.mono le_rfl subset_union_left
  refine mem_biUnion.mpr ⟨_,t.image x,mem_biUnion.mpr ⟨g.val y,?_,?_⟩⟩
  · exact mem_erase.mpr ⟨g.val.injective.ne ne.symm,t.image y⟩
  exact D.valid_for hw (hg.mono le_rfl subset_union_right) e

lemma determined (hw : w ∈ ((ball S r ×ˢ ball S r) ×ˢ ball S r) ×ˢ ball S r)
    (ne : x ≠ y) (e : z ∈ cell D.F D.W x y w) :
    ((imagesAt S (10*r) (T ∪ D.guards w) z).card:ℝ) ≤
      ∑ i ∈ imagesAt S (10*r) T x,
        ∑ j ∈ (imagesAt S (10*r) T y).erase i, ((cell D.J D.Y i j w).card:ℝ) := by
  have k := (card_le_card (D.implied (T:=T) hw ne e)).trans card_biUnion_le
  apply (Nat.cast_le.mpr k).trans
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  exact (Nat.cast_le.mpr card_biUnion_le).trans_eq (by rw [Nat.cast_sum])

end Kit

end Diameter250.Initial.Duo
