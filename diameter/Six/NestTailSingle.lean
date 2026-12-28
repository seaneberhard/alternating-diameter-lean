import Six.OrbitExposeTail
import Six.OrbitSwap

/-!
# A single continuation after the central departure

Paper.tex lines 968–977. The currently queried colour is fresh at the
starting letter. A transposition in that colour bounds the loss at each
step, even with the other colour already specified there.
-/

noncomputable section
namespace Six.NestTailSingle

open Equiv Finset Babai.Alt Classical
open Six.OrbitExpose Six.OrbitFreshPath Six.OrbitTail Six.OrbitSwap Six.NestChain

variable {n k : ℕ} {h : Perm (Fin n)} {g : Pair n} {S : Finset (Fin n)}
    {z y : Fin n} {c d : Bool} {w : List Letter} {a : Letter} {C : Pair n → Prop}

def short (h : Perm (Fin n)) := univ.filter fun x => (h^2) x = x

/-- Avoid all earlier vertices, and prohibit adjacency to their endpoints.
The initial letter is already exposed in the opposite colour. -/
def Safe (h : Perm (Fin n)) (S : Finset (Fin n)) (z : Fin n) (c : Bool)
    (w : List Letter) (g : Pair n) : Prop :=
  ∃ X : Vertices (Fin n) w, X 0 = z ∧ Trace (first h g) (second h g) 0 w X ∧
    (∀ i, X i ∉ S) ∧ ∀ i : Fin w.length, ∀ x, End X i x → ∀ t : Bool,
      step h g ((w.get i).1,t) x ∉ S ∧
      ((w.get i).1 ≠ c → step h g ((w.get i).1,t) x ≠ z)

def Danger (h : Perm (Fin n)) (S : Finset (Fin n)) (z : Fin n)
    (a : Letter) (g : Pair n) : Prop :=
  step h g a (step h g a z) = z ∨
    ∃ t : Bool, step h g (a.1,t) z ∈ S ∨ step h g (a.1,t) (step h g a z) ∈ S

lemma fresh (ok : ¬ Danger h S z a g) : step h g a z ∉ insert z S := by
  intro hbad
  rcases mem_insert.mp hbad with e|e
  · exact ok (Or.inl (by rw [e,e]))
  · exact ok (Or.inr ⟨a.2,Or.inl e⟩)

private lemma signed_sq {X : Type*} (p : Perm X) (t : Bool) (x : X)
    (h : signed p t (signed p t x) = x) : (p^2) x = x := by
  cases t
  · exact h
  · have e := congrArg (fun y => p (p y)) h
    simpa [signed, sq] using e.symm

private def forbidden (h : Perm (Fin n)) (a : Letter) (V : Finset (Fin n)) :=
  short h ∪ univ.biUnion fun t : Bool =>
    V.image (signed h t).symm ∪ V.image ((signed h t * signed h a.2).symm)

private lemma forbidden_card (h : Perm (Fin n)) (a : Letter) (V : Finset (Fin n)) :
    (forbidden h a V).card ≤ (short h).card + 4 * V.card := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  have hb (t : Bool) :
      (V.image (signed h t).symm ∪ V.image ((signed h t * signed h a.2).symm)).card ≤
        V.card + V.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  exact (sum_le_sum (s := univ) fun t _ => hb t).trans (by simp; omega)


private lemma forbidden_mem (bad : Danger h S z a g) :
    proj g a.1 z ∈ forbidden h a (S.image (proj g a.1)) := by
  rcases bad with bad | ⟨t,bad⟩
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,signed_sq h a.2 _ ?_⟩
    rw [← transport h g a z, ← transport h g a (step h g a z), bad]
  apply mem_union_right
  refine mem_biUnion.mpr ⟨t,mem_univ _,?_⟩
  rcases bad with hx|hx
  · apply mem_union_left
    refine mem_image.mpr ⟨_,mem_image_of_mem (proj g a.1) hx,?_⟩
    exact (signed h t).symm_apply_eq.mpr (transport h g (a.1,t) z)
  · apply mem_union_right
    refine mem_image.mpr ⟨_,mem_image_of_mem (proj g a.1) hx,?_⟩
    apply (signed h t * signed h a.2).symm_apply_eq.mpr
    rw [Perm.mul_apply, ← transport h g a z]
    exact transport h g (a.1,t) _

/-- Loss for a single fresh query, by interchanging its input with any
other unassigned letter. -/
theorem charge (h : Perm (Fin n)) (a : Letter) (p : Stable C S z a.1) (hz : z ∉ S) :
    ((n:ℝ) - S.card) * uniform (fun g => C g ∧ Danger h S z a g) ≤
      ((short h).card + 4 * (S.card:ℝ)) * uniform C := by
  refine OrbitSwap.count p hz
    (fun g => (forbidden h a (S.image (proj g a.1))).image (proj g a.1).symm) ?_ ?_
  · intro g x hx bad
    have e := forbidden_mem bad
    have hs : S.image (proj (twist a.1 z x g) a.1) = S.image (proj g a.1) := by
      apply image_congr
      intro y hy
      rw [twist_proj, ite_eq_left rfl, Perm.mul_apply, swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hy hz) (ne_of_mem_of_not_mem hy hx)]
    rw [hs, twist_proj, ite_eq_left rfl, Perm.mul_apply, swap_apply_left] at e
    exact mem_image.mpr ⟨_,e,(proj g a.1).symm_apply_apply _⟩
  · intro g
    exact_mod_cast card_image_le.trans ((forbidden_card _ _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 card_image_le) _))



private lemma end_head {X : Vertices (Fin n) w} (hz : z ∉ Set.range X) (x : Fin n) :
    End (Fin.Embedding.cons X hz) (0 : Fin (w.length+1)) x ↔ x = z ∨ x = X 0 := by
  change x = (Fin.Embedding.cons X hz) 0 ∨ x = (Fin.Embedding.cons X hz) (Fin.succ 0) ↔ _
  simp

private lemma end_tail {X : Vertices (Fin n) w} (hz : z ∉ Set.range X)
    (i : Fin w.length) (x : Fin n) :
    End (Fin.Embedding.cons X hz) i.succ x ↔ End X i x := by
  change x = (Fin.Embedding.cons X hz) (Fin.succ i.castSucc) ∨ x = (Fin.Embedding.cons X hz) (Fin.succ i.succ) ↔ _
  simp [End]

private lemma turn {x y : Fin n} {c t : Bool}
    (e : step h g (c,t) x = y) : step h g (c,!t) y = x := by
  rw [← e]
  cases t <;> simp [step,act,signed]

theorem cons (hz : z ∉ S) (ok : ¬ Danger h S z a g)
    (tail : Safe h (insert z S) (step h g a z) (!a.1) w g) :
    Safe h S z a.1 (a::w) g := by
  obtain ⟨X,hx,ht,avoid,far⟩ := tail
  have out : z ∉ Set.range X := by
    rintro ⟨i,rfl⟩
    exact avoid i (mem_insert_self _ _)
  let Y : Vertices (Fin n) (a::w) := Fin.Embedding.cons X out
  have head (x : Fin n) : End Y (0 : Fin (w.length+1)) x ↔ x = z ∨ x = step h g a z := by
    rw [← hx]
    exact end_head out x
  have rest (i : Fin w.length) (x : Fin n) : End Y i.succ x ↔ End X i x := end_tail out i x
  have v₀ : Y 0 = z := by simp [Y]
  have v₁ (i : Fin (w.length+1)) : Y i.succ = X i := by simp [Y]
  have sep (i : Fin w.length) (hi : (w.get i).1 = a.1) (x : Fin n) (ex : End X i x)
      (y : Fin n) (ey : End Y (0 : Fin (w.length+1)) y) (t : Bool) :
      step h g (a.1,t) x ≠ y := by
    have f := far i x ex t
    rw [hi] at f
    rcases (head y).mp ey with rfl | rfl
    · exact fun e => f.1 (mem_insert.mpr (Or.inl e))
    · exact f.2 (by simp)
  refine ⟨Y, v₀, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      change step h g a (Y 0) = Y (Fin.succ 0)
      rw [v₀, v₁, hx]
    | succ i =>
      change step h g (w.get i) (Y i.castSucc.succ) = Y i.succ.succ
      rw [v₁,v₁]
      exact ht.step i
  · intro i
    cases i using Fin.cases with
    | zero =>
      change step h g a (step h g a (Y 0)) ≠ Y 0
      rw [v₀]
      exact fun e => ok (Or.inl e)
    | succ i =>
      change step h g (w.get i) (step h g (w.get i) (Y i.castSucc.succ)) ≠ Y i.castSucc.succ
      rw [v₁]
      exact ht.short i
  · intro i j _ _ ne eq x ex y ey t
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (ne rfl)
      | succ j =>
        exact fun e => sep j eq.symm y ((rest j y).mp ey) x ex (!t) (turn e)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change (w.get i).1 = a.1 at eq
        change step h g ((w.get i).1,t) x ≠ y
        rw [eq]
        exact sep i eq x ((rest i x).mp ex) y ey t
      | succ j =>
        exact ht.spaced i j (Nat.zero_le _) (Nat.zero_le _)
          (fun e => ne (congrArg Fin.succ e)) eq x ((rest i x).mp ex) y ((rest j y).mp ey) t
  · intro i
    cases i using Fin.cases with
    | zero => rwa [v₀]
    | succ i =>
      rw [v₁]
      exact fun e => avoid i (mem_insert_of_mem e)
  · intro i x ex t
    cases i using Fin.cases with
    | zero =>
      refine ⟨?_, fun e => False.elim (e rfl)⟩
      rcases (head x).mp ex with rfl | rfl
      · exact fun h => ok (Or.inr ⟨t,Or.inl h⟩)
      · exact fun h => ok (Or.inr ⟨t,Or.inr h⟩)
    | succ i =>
      have f := (far i x ((rest i x).mp ex) t).1
      exact ⟨fun h => f (mem_insert_of_mem h),fun _ e => f (mem_insert.mpr (Or.inl e))⟩



private lemma partition (f : Pair n → Fin n) (Q : Pair n → Prop) :
    uniform Q = ∑ y : Fin n, uniform (fun g => Q g ∧ f g = y) := by
  unfold uniform OrbitCount.event
  rw [sum_comm (s := univ (α := Fin n))]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_eq_single_of_mem (f g) (mem_univ _)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]

private lemma mono {Q : Pair n → Prop} (e : ∀ g, C g → Q g) : uniform C ≤ uniform Q := by
  refine sum_le_sum fun g _ => ?_
  by_cases hc : C g
  · rw [ite_eq_left hc, ite_eq_left (e g hc)]
  · rw [ite_eq_right hc]
    split <;> positivity

private lemma split (C D E : Pair n → Prop) :
    uniform (fun g => C g ∧ ¬ E g) ≤ uniform (fun g => C g ∧ D g) +
      uniform (fun g => (C g ∧ ¬ E g) ∧ ¬ D g) := by
  unfold uniform OrbitCount.event
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  by_cases hc : C g <;> by_cases hd : D g <;> by_cases he : E g <;>
    simp [hc,hd,he]
  positivity

private lemma complement (C E : Pair n → Prop) :
    uniform C = uniform (fun g => C g ∧ ¬ E g) + uniform (fun g => C g ∧ E g) := by
  unfold uniform OrbitCount.event
  rw [← sum_add_distrib]
  exact sum_congr rfl fun g _ => by by_cases h : E g <;> simp [h]

private lemma base (h : Perm (Fin n)) (g : Pair n) (hz : z ∉ S) (c : Bool) :
    Safe h S z c [] g := by
  let X : Fin 1 ↪ Fin n := ⟨fun _ => z,fun _ _ _ => Subsingleton.elim _ _⟩
  exact ⟨X, rfl, ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩,
    fun _ => hz,fun i => i.elim0⟩

/-- The sequential estimate applies to every event stable under resampling
the unqueried coordinates, including an arbitrary first-colour pin. -/
theorem failure (h : Perm (Fin n)) {M : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (hm : M < n) (loss : ((short h).card : ℝ) + 4*M ≤ ε * ((n:ℝ)-M))
    (hw : Alternates c w d) (p : Stable C S z c) (hz : z ∉ S)
    (size : S.card + w.length ≤ M) :
    uniform (fun g => C g ∧ ¬ Safe h S z c w g) ≤ w.length * ε * uniform C := by
  induction w generalizing c C S z with
  | nil =>
    have good (g : Pair n) := base h g hz c
    simp [uniform,OrbitCount.event,good]
  | cons a w ih =>
    change a.1 = c ∧ Alternates (!c) w d at hw
    obtain ⟨rfl, hw⟩ := hw
    rw [List.length_cons] at size ⊢
    have le : (S.card : ℝ) ≤ M := Nat.cast_le.mpr (by omega)
    have hp : 0 < (n:ℝ)-S.card := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
    have first_step : uniform (fun g => C g ∧ Danger h S z a g) ≤ ε * uniform C := by
      apply le_of_mul_le_mul_left _ hp
      apply (charge h a p hz).trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (nn _)
      linarith only [loss,le,mul_le_mul_of_nonneg_left le he]
    apply (split C (Danger h S z a) (Safe h S z a.1 (a::w))).trans
    rw [Nat.cast_add, Nat.cast_one, show ((w.length:ℝ)+1)*ε*uniform C =
      ε*uniform C + w.length*ε*uniform C by ring]
    apply add_le_add first_step
    let f := fun g => step h g a z
    rw [partition f _, partition f C, mul_sum]
    apply sum_le_sum
    intro y _
    by_cases hy : y ∈ insert z S
    · have x : uniform (fun g => ((C g ∧ ¬ Safe h S z a.1 (a::w) g) ∧ ¬ Danger h S z a g)
          ∧ f g = y) = 0 := by
        refine sum_eq_zero fun g _ => ite_eq_right ?_
        rintro ⟨⟨_,ok⟩,e⟩
        exact fresh ok (show f g ∈ insert z S from e.symm ▸ hy)
      rw [x]
      exact mul_nonneg (by positivity) (nn _)
    · refine le_trans (mono ?_) (ih hw (OrbitSwap.extend (h := h) a p y) hy ?_)
      · rintro g ⟨⟨⟨cg,no⟩,ok⟩,e⟩
        refine ⟨⟨cg,e⟩, fun safe => no (cons hz ok ?_)⟩
        change Safe h (insert z S) (f g) (!a.1) w g
        rwa [e]
      · rw [card_insert_of_notMem hz]
        omega



/-- The specialisation to the old path, its two assignments and the single
extra assignment at the departure vertex. The loss is uniform in all these
data, even when the conditioning event has zero mass. -/
theorem price {d : Bool} (h : Perm (Fin n)) (P : Tuples n k)
    (U : Tuples n k × Tuples n k) (z t : Fin n) (hz : z ∉ Set.range P)
    (c : Bool) (w : List Letter) (hw : Alternates (!c) w d) (hk : k + 2*w.length + 10 ≤ n) :
    let C := fun g : Pair n => cell P P U g ∧ (if c then g.2 else g.1) z = t
    (1 - (w.length:ℝ) * ((((univ.filter fun x => (h^2) x = x).card : ℝ) +
      20*((k:ℝ)+w.length+1)) / ((n:ℝ)-k-w.length-2))) * uniform C ≤
      uniform (fun g => C g ∧ ∃ X : Vertices (Fin n) w, X 0 = z ∧
        Trace (first h g) (second h g) 0 w X ∧ ∀ i, X i ∉ Set.range P) := by
  intro C
  let S := univ.image P
  have mem (x : Fin n) : x ∈ S ↔ x ∈ Set.range P := by simp [S,Set.mem_range]
  have zS := mt (mem z).mp hz
  have sc : S.card = k := by simp [S,card_image_of_injective _ P.injective]
  have p : Stable C S z (!c) := by
    rintro g g' eq e ⟨⟨h₁,h₂⟩,h₃⟩
    have e' (i) := eq (P i) (mem_image_of_mem _ (mem_univ _))
    rw [Bool.not_not] at e
    exact ⟨⟨fun i => (e' i false).symm.trans (h₁ i),
      fun i => (e' i true).symm.trans (h₂ i)⟩,e.symm.trans h₃⟩
  let ε := (((short h).card : ℝ) + 20*((k:ℝ)+w.length+1)) /
    ((n:ℝ)-k-w.length-2)
  have den : 0 < ((n:ℝ)-k-w.length-2) := by
    have hkn : ((k:ℝ)+2*w.length+10) ≤ n := by exact_mod_cast hk
    linarith only [hkn,Nat.cast_nonneg (α := ℝ) w.length]
  have he : 0 ≤ ε := by unfold ε; positivity
  have loss : ((short h).card : ℝ) + 4*((k+w.length : ℕ):ℝ) ≤ ε * ((n:ℝ)-(k+w.length:ℕ)) := by
    rw [Nat.cast_add]
    apply le_trans (b := ε * ((n:ℝ)-k-w.length-2))
    · unfold ε
      rw [div_mul_cancel₀ _ den.ne']
      linarith only [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) w.length]
    exact mul_le_mul_of_nonneg_left (by linarith) he
  have b := failure h he (by omega : k + w.length < n) loss hw p zS (by rw [sc])
  have e := complement C (Safe h S z (!c) w)
  refine le_trans (b := uniform (fun g => C g ∧ Safe h S z (!c) w g)) ?_ (mono ?_)
  · change (1 - (w.length:ℝ)*ε)*uniform C ≤ _
    linarith only [e,b]
  · rintro g ⟨cg,X,hx,ht,avoid,_⟩
    exact ⟨cg,X,hx,ht,fun i => mt (mem (X i)).mpr (avoid i)⟩

end Six.NestTailSingle
