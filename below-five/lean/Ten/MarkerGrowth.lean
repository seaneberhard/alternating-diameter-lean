import Ten.MarkerProduct

/-!
# Many products from a centralizer or more agreement on entire cycles
-/
noncomputable section
open Finset
namespace Ten.Markers
variable {G X : Type*} [Group G] [MulAction G X]
def Agree (B : Finset G) (F : Finset X) :=
  ∀ g ∈ B, ∀ h ∈ B, ∀ x ∈ F, g • x = h • x

/-- Each later conjugating map puts earlier test points into the common
agreement set when inverted. The cycles through each row of test points
cover at least the next required number of letters. -/
structure Layout (G X : Type*) [Group G] [MulAction G X]
    (R : Filtration G) (C : Finset G) (h : G) (F : Finset X) (m u : ℕ) where
  I : Finset ℕ
  count : m = I.card
  r : ℕ → G
  Z : ℕ → Finset X
  cheap : ∀ i ∈ I, ∀ q ∈ C, ∀ g ∈ C, r i * (q⁻¹ * g) * (r i)⁻¹ ∈ R.ball 1
  later : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x ∈ Z i, (r j)⁻¹ • x ∈ F
  cover : ∀ i ∈ I, ∃ U : Finset X, u ≤ U.card ∧
    ∀ y ∈ U, ∃ x ∈ Z i, ∃ e : ℕ, y = h^e • ((r i)⁻¹ • x)

variable {R : Filtration G} {C B : Finset G} {h : G} {F : Finset X}
    {m u k : ℕ}

lemma row_step (T : Layout G X R C h F m u)
    (cc : ∀ g ∈ C, Commute g h)
    (sub : B ⊆ C) (hb : B.Nonempty) (common : Agree B F) (k : ℕ) :
    (∃ P : Finset G, k^m ≤ P.card ∧ ∀ g ∈ P, g ∈ R.ball m) ∨
      ∃ B' ⊆ B, B.card ≤ k * B'.card ∧ ∃ U : Finset X, u ≤ U.card ∧ Agree B' U := by
  classical
  obtain ⟨q,hq⟩ := hb
  let v : ℕ → G → G := fun i g => T.r i * (q⁻¹ * g) * (T.r i)⁻¹
  let A : ℕ → Finset G := fun i => B.image (v i)
  by_cases step : ∀ i ∈ T.I, k ≤ ((A i).image (read (T.Z i))).card
  · left
    rw [T.count]
    apply read_product R T.I T.Z A k _ _ step
    · intro i hi g hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      exact T.cheap i hi q (sub hq) x (sub hx)
    · intro i hi j hj lt g hg x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
      simp only [v,mul_smul,common y hy q hq _ (T.later i hi j hj lt x hx),
        inv_smul_smul,smul_inv_smul]
  · right
    push Not at step
    obtain ⟨i,hi,hsmall⟩ := step
    let key : G → (↥(T.Z i) → X) := read (T.Z i) ∘ v i
    have img : (B.image key).card < k := by
      simpa only [A,image_image] using hsmall
    let fibre := fun y => B.filter (fun g => key g = y)
    have ne : (B.image key).Nonempty := ⟨key q,mem_image_of_mem _ hq⟩
    obtain ⟨y,_,best⟩ := exists_max_image (B.image key) (fun z => (fibre z).card) ne
    have hsize : B.card ≤ k * (fibre y).card := by
      rw [Nat.mul_comm]
      exact (B.card_le_mul_card_image (f:=key) _ best).trans (Nat.mul_le_mul_left _ img.le)
    obtain ⟨U,hu,cov⟩ := T.cover i hi
    refine ⟨fibre y, filter_subset _ _,hsize,U,hu,?_⟩
    intro a ha b hb z hz
    obtain ⟨x,hx,e,rfl⟩ := cov z hz
    have eq := congrFun ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      (⟨x,hx⟩ : ↥(T.Z i))
    change v i a • x = v i b • x at eq
    simp only [v,mul_smul] at eq
    have eq' := (MulAction.injective q⁻¹) ((MulAction.injective (T.r i)) eq)
    rw [← mul_smul a (h^e), ← mul_smul b (h^e), (cc a (sub (mem_filter.mp ha).1)).pow_right e |>.eq,
      (cc b (sub (mem_filter.mp hb).1)).pow_right e |>.eq, mul_smul, mul_smul, eq']

/-- The initial class has more than k^L elements. At most L failures of
decoding can occur, as each forces agreement on a larger set and no
nontrivial quotient is allowed to fix the terminal number of points. -/
theorem amplify (cc : ∀ g ∈ C, Commute g h) (w : ℕ → ℕ) (m L : ℕ)
    (size : k^L < C.card) (hF : w 0 ≤ F.card) (start : Agree C F)
    (stop : ∀ B ⊆ C, ∀ E : Finset X, w L ≤ E.card → Agree B E → B.card ≤ 1)
    (supply : ∀ i < L, ∀ E : Finset X, w i ≤ E.card →
      Nonempty (Layout G X R C h E m (w (i+1)))) :
    ∃ P : Finset G, k^m ≤ P.card ∧ ∀ g ∈ P, g ∈ R.ball m := by
  classical
  by_contra fail
  have claim : ∀ i ≤ L, ∃ B ⊆ C, ∃ E : Finset X, w i ≤ E.card ∧
      Agree B E ∧ k^(L-i) < B.card := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨C,Subset.rfl,F,hF,start,by simpa using size⟩
    | succ i ih =>
      intro hi
      obtain ⟨B,sub,E,he,ag,hb⟩ := ih (by omega)
      obtain ⟨T⟩ := supply i (by omega) E he
      have ne : B.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hb)
      obtain ⟨B',sub',larger,U,hu,agree⟩ :=
        (row_step T cc sub ne ag k).resolve_left fail
      refine ⟨B',sub'.trans sub,U,hu,agree,?_⟩
      rw [show L-i = (L-(i+1))+1 by omega,pow_succ'] at hb
      exact lt_of_mul_lt_mul_left' (lt_of_lt_of_le hb larger)
  obtain ⟨S,sub,E,he,ag,hsize⟩ := claim L le_rfl
  rw [Nat.sub_self,pow_zero] at hsize
  exact (not_lt.mpr (stop S sub E he ag)) hsize

end Ten.Markers
