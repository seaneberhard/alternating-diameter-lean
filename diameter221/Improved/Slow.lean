import Improved.Marker

/-!
# An obstruction to transport on one more entry

If transport fails, one of two disjoint balls occupies at most half
the tuple space. Some two successive radii in it give almost the same
cardinality. We use an intermediate radius to leave room for a conjugate.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

def stages (n : ℕ) := ⌈2*log (n:ℝ)^2⌉₊
def step (n : ℕ) := 16 * (stages n:ℝ)
def δ (n : ℕ) := (log (n:ℝ))⁻¹

lemma tiny (hn : Tall n) : 0 < δ n ∧ δ n ≤ 1/10^100 := by
  have p := hn.plus
  unfold δ
  refine ⟨by positivity,?_⟩
  rw [inv_le_comm₀ (by positivity) (by norm_num),one_div,inv_inv]
  rw [←Real.log_le_log_iff (by norm_num) hn.plus,log_pow]
  push_cast
  linarith only [hn.deep,Real.log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ))]

lemma stages_large (hn : Tall n) : log (n:ℝ) < (stages n:ℝ)*δ n := by
  have p := hn.plus
  rw [δ,← div_eq_mul_inv,lt_div_iff₀ (by positivity),← sq]
  exact (by linarith only [pow_pos p 2] : log (n:ℝ)^2 < 2*log (n:ℝ)^2).trans_le
    (Nat.le_ceil _)

lemma missing (hr : 0 ≤ r) (miss : ¬Reaches (ball S (r+r)) (Tuples n t)) :
    ∃ x : Tuples n t, 2 * #(reachable S x r) ≤ Fintype.card (Tuples n t) := by
  classical
  unfold Reaches at miss
  push Not at miss
  obtain ⟨x,g,e⟩ := miss
  have dj : Disjoint (reachable S x r) (reachable S (g • x) r) := by
    rw [disjoint_left]
    intro z hx hy
    obtain ⟨a,ha,ea⟩ := mem_reachable.mp hx
    obtain ⟨b,hb,eb⟩ := mem_reachable.mp hy
    exact e (b⁻¹*a) (mem_ball_mul hr hr (mem_ball_inv hb) ha) (by
      rw [mul_smul,ea,← eb,inv_smul_smul];rfl)
  have u := card_le_univ (reachable S x r ∪ reachable S (g • x) r)
  rw [card_union_of_disjoint dj] at u
  rcases le_total #(reachable S x r) #(reachable S (g • x) r) with h|h
  · exact ⟨x,by omega⟩
  exact ⟨g • x,by omega⟩

lemma initial_card (room : t+2 ≤ n) (hr : 0 ≤ r)
    (reach : Reaches (ball S r) (Tuples n t)) (x : Tuples n (t+1)) :
    Fintype.card (Tuples n t) ≤ #(reachable S x (4*r)) := by
  let e := Fin.succEmb t
  let _ := Babai.Alt.transitive room
  have a : (univ : Finset (Tuples n t)) ⊆
      (reachable S x (4*r)).image (fun u => e.trans u) := by
    intro y _
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (A n) (e.trans x) y
    obtain ⟨v,hv,eq⟩ := reach (e.trans x) g
    exact mem_image.mpr ⟨v • x,mem_reachable.mpr ⟨v,ball_mono (by linarith) hv,rfl⟩,eq.trans hg⟩
  rw [←card_univ]
  exact (card_le_card a).trans card_image_le

lemma slow (hn : Tall n) (room : t+2 ≤ n) (hr : 0 ≤ r)
    (reach : Reaches (ball S r) (Tuples n t)) (x : Tuples n (t+1)) :
    ∃ i < stages n, (1-δ n) * #(reachable S x (4*(i+1+1:ℝ)*r)) ≤
      (#(reachable S x (4*(i+1:ℝ)*r)):ℝ) := by
  let u (i : ℕ) := (#(reachable S x (4*(i+1:ℝ)*r)):ℝ)
  have p (i : ℕ) : 0 < u i :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,reachable_self _ _ _⟩)
  by_contra! bad
  have many (i : ℕ) (hi : i ≤ stages n) : log (u 0) + i*δ n ≤ log (u i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have c := bad i hi
      have inc := Fast.log_step (p i) (p (i+1)) (b:=δ n) (by
        unfold u;rw [Nat.cast_succ];exact c.le)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (add_le_add_left (ih (by omega)) _).trans inc
  have y := many (stages n) le_rfl
  have up : u (stages n) ≤ (n:ℝ)*u 0 := by
    unfold u
    rw [Nat.cast_zero,zero_add,mul_one]
    apply le_trans (Nat.cast_le.mpr (card_le_univ _))
    have e := initial_card room hr reach x
    rw [tuple_card] at e
    rw [tuple_card,Nat.descFactorial_succ, Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul (Nat.sub_le ..) e
  have c := log_le_log (p _) up
  rw [log_mul hn.pos.ne' (p 0).ne'] at c
  linarith only [y,c,stages_large hn]

def Push (S : Finset (A n)) (r : ℝ) (X Y : Finset (Tuples n t)) :=
  ∀ g ∈ ball S r, ∀ x ∈ X, g • x ∈ Y

lemma pushes {u v : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (e : r+u ≤ v)
    (S : Finset (A n)) (x : Tuples n t) :
    Push S r (reachable S x u) (reachable S x v) := by
  intro g hg y hy
  obtain ⟨b,hb,rfl⟩ := mem_reachable.mp hy
  exact mem_reachable.mpr ⟨g*b, ball_mono e (mem_ball_mul hr hu hg hb), mul_smul ..⟩

structure Shell (S : Finset (A n)) (r : ℝ) (X Y Z : Finset (Tuples n t)) : Prop where
  pos : 0 < X.card
  small : 2*Z.card ≤ Fintype.card (Tuples n t)
  flat : (1-δ n) * Z.card ≤ (X.card:ℝ)
  inc : X ⊆ Y
  push : Push S (3*r) X Y
  last : Push S r Y Z

theorem shell (hn : Tall n) (room : t+2 ≤ n) (hr : 0 ≤ r)
    (reach : Reaches (ball S r) (Tuples n t))
    (miss : ¬Reaches (ball S (step n * r)) (Tuples n (t+1))) :
    ∃ X Y Z : Finset (Tuples n (t+1)), Shell S r X Y Z := by
  rw [show step n * r = 8*(stages n:ℝ)*r+8*(stages n:ℝ)*r by unfold step;ring] at miss
  obtain ⟨x,hx⟩ := missing (by positivity) miss
  obtain ⟨i,hi,e⟩ := slow hn room hr reach x
  refine ⟨reachable S x (4*(i+1:ℝ)*r),reachable S x (3*r+4*(i+1:ℝ)*r),
    reachable S x (4*(i+1+1:ℝ)*r),card_pos.mpr ⟨x,reachable_self _ _ _⟩,?_,e,
    reachable_mono _ _ (by linarith),pushes (by positivity) (by positivity) le_rfl _ _,
    pushes hr (by positivity) (by linarith) _ _⟩
  apply le_trans _ hx
  apply Nat.mul_le_mul_left
  apply card_le_card
  apply reachable_mono
  have h : (i:ℝ)+1 ≤ stages n := by exact_mod_cast hi
  exact mul_le_mul_of_nonneg_right (by linarith only [h,Nat.cast_nonneg (α:=ℝ) i]) hr

end Diameter250.Initial
