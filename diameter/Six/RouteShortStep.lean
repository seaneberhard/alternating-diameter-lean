import Six.NestTailSingle
import Six.OrbitFollow

/-! A suffix beginning immediately after a short signed step. On summing
over starts, reindex by the image after this step, so the event to be
conditioned on requires only one coordinate of the previous colour.
Paper.tex lines 1900–1908. -/
noncomputable section
open Equiv Finset Classical Babai.Alt
open Six.OrbitExpose Six.NestChain Six.OrbitSwap Six.OrbitSlice Six.NestTailSingle Six.OrbitTail

namespace Six.RouteShortStep
variable {n M : ℕ} {ε : ℝ} {d : Bool} {w : List Letter} {a : Letter}

def pin (h : Perm (Fin n)) (c : Bool) (x : Fin n) (g : Pair n) :=
  (h^2) (proj g c x) = proj g c x

lemma pinned (h : Perm (Fin n)) (c : Bool) (x : Fin n) :
    Stable (pin h c x) ∅ x (!c) := by
  intro g g' _ u b
  rw [Bool.not_not] at u
  unfold pin at *
  rwa [← u]

lemma after (h : Perm (Fin n)) (he : 0 ≤ ε)
    (hm : M < n) (loss : ((NestTailSingle.short h).card : ℝ) + 4*M ≤ ε * ((n:ℝ)-M))
    (hw : Alternates (!a.1) w d) (size : w.length ≤ M) (x : Fin n) :
    uniform (fun g => pin h a.1 x g ∧ ¬ Retained (first h g) (second h g) w x) ≤
      w.length * ε * uniform (pin h a.1 x) := by
  have e := failure h he hm loss hw (pinned h a.1 x) (by simp) (by simpa using size)
  refine le_trans (uniform_mono ?_) e
  rintro g ⟨p,b⟩
  refine ⟨p,?_⟩
  rintro ⟨X,hx,ht,_,_⟩
  exact b (hx ▸ ht.retained)

lemma equiv (h : Perm (Fin n)) (g : Pair n) (a : Letter) (x : Fin n) :
    step h g a (step h g a x) = x ↔ pin h a.1 x g := by
  rw [← (proj g a.1).injective.eq_iff, transport, transport]
  unfold pin
  cases a.2
  · rfl
  · simp only [signed, sq, Perm.mul_apply]
    constructor
    · intro b
      have e := congrArg (fun z => h (h z)) b
      simpa using e.symm
    · intro b
      have e := congrArg (fun z => h.symm (h.symm z)) b
      simpa using e.symm

lemma total (h : Perm (Fin n)) (c : Bool) :
    (∑ x : Fin n, uniform (pin h c x)) = ((NestTailSingle.short h).card : ℝ) := by
  unfold uniform OrbitCount.event
  rw [sum_comm]
  have d (g : Pair n) :
      (∑ x : Fin n, if pin h c x g then (Fintype.card (Pair n):ℝ)⁻¹ else 0) =
        ((NestTailSingle.short h).card:ℝ) * (Fintype.card (Pair n):ℝ)⁻¹ := by
    let f := fun y => if (h^2) y = y then (Fintype.card (Pair n):ℝ)⁻¹ else 0
    refine Eq.trans ?_ ((Equiv.sum_comp (proj g c) f).trans ?_)
    · refine sum_congr rfl fun x _ => ?_
      by_cases e : (h^2) (proj g c x) = proj g c x <;> simp [pin,f,e]
    · unfold f
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl
  rw [sum_congr rfl (fun g _ => d g), sum_const, card_univ,nsmul_eq_mul]
  have p : 0 < (Fintype.card (Pair n):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

lemma reindex (h : Perm (Fin n)) (a : Letter) (P : Fin n → Pair n → Prop) :
    (∑ x, uniform (fun g => P (step h g a x) g)) = ∑ x, uniform (P x) := by
  unfold uniform OrbitCount.event
  rw [sum_comm,sum_comm (s:=univ (α:=Fin n))]
  exact sum_congr rfl fun g _ => Equiv.sum_comp (step h g a)
    (fun x => if P x g then (Fintype.card (Pair n):ℝ)⁻¹ else 0)

def missed (h : Perm (Fin n)) (u v : List Letter) (x : Fin n) (g : Pair n) : Prop :=
  ¬ Retained (first h g) (second h g) u x ∧
    ¬ Retained (first h g) (second h g) v (eval (first h g) (second h g) u x)

def dropped (h : Perm (Fin n)) (a : Letter) (w : List Letter) (x : Fin n) (g : Pair n) : Prop :=
  pin h a.1 x g ∧ ¬ Retained (first h g) (second h g) w x

lemma parts (h : Perm (Fin n)) (a : Letter) (u v : List Letter) (x : Fin n) (g : Pair n)
    (b : missed h (a::u) v x g) :
    dropped h a (u++v) (step h g a x) g ∨ missed h u v (step h g a x) g := by
  obtain ⟨e,f⟩ := b
  by_cases p : step h g a (step h g a x) = x
  · refine Or.inl ⟨(equiv h g a _).mp (by rw [p]),?_⟩
    rw [retained_append]
    exact fun q => f q.2
  · exact Or.inr ⟨fun q => e ⟨p,q⟩, f⟩

lemma estimate (h : Perm (Fin n)) {u v : List Letter} {c d e : Bool}
    (he : 0 ≤ ε) (hm : M < n)
    (loss : ((NestTailSingle.short h).card : ℝ) + 4*M ≤ ε * ((n:ℝ)-M))
    (hu : Alternates c u d) (hv : Alternates d v e) (size : u.length + v.length ≤ M) :
    (∑ x : Fin n, uniform (missed h u v x)) ≤
      (u.length:ℝ) * (M * ε * ((NestTailSingle.short h).card:ℝ)) := by
  induction u generalizing c with
  | nil => simp [missed,Retained,uniform,OrbitCount.event]
  | cons a u ih =>
    change a.1 = c ∧ Alternates (!c) u d at hu
    obtain ⟨rfl,hu⟩ := hu
    rw [List.length_cons] at size
    have uv : (u++v).length ≤ M := by rw [List.length_append]; omega
    have f : (∑ x, uniform (dropped h a (u++v) x)) ≤
        M * ε * ((NestTailSingle.short h).card:ℝ) := by
      refine (sum_le_sum (s:=univ) fun x _ => after (a:=a) h he hm loss (hu.append hv) uv x).trans ?_
      rw [← mul_sum,total]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr uv) he)
        (by positivity)
    have per (x : Fin n) : uniform (missed h (a::u) v x) ≤
        uniform (fun g => dropped h a (u++v) (step h g a x) g) +
          uniform (fun g => missed h u v (step h g a x) g) :=
      OrbitFollow.dominated (parts h a u v x)
    refine (sum_le_sum (s:=univ) fun x _ => per x).trans ?_
    rw [sum_add_distrib,reindex h a (dropped h a (u++v)),reindex h a (missed h u v),
      List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (ih hu (by omega)) f

theorem bound (a : A n) {u v : List Letter} {c d e : Bool} {M : ℕ} {ε : ℝ}
    (he : 0 ≤ ε) (hm : M < n)
    (loss : ((NestTailSingle.short a.val).card : ℝ) + 4*M ≤ ε * ((n:ℝ)-M))
    (hu : Alternates c u d) (hv : Alternates d v e) (size : u.length + v.length ≤ M) :
    (∑ x : Fin n, uniform (fun g =>
      ¬ Retained (first a.val g) (second a.val g) u x ∧
      ¬ Retained (first a.val g) (second a.val g) v
        (eval (first a.val g) (second a.val g) u x))) ≤ (n:ℝ) * ((M:ℝ)*ε)^2 := by
  refine (estimate a.val he hm loss hu hv size).trans ?_
  have s : ((NestTailSingle.short a.val).card:ℝ) ≤ ε * n := by
    linarith only [loss,Nat.cast_nonneg (α:=ℝ) M,mul_nonneg he (Nat.cast_nonneg M)]
  have k : (u.length:ℝ) ≤ M := Nat.cast_le.mpr (by omega)
  refine (mul_le_mul k (mul_le_mul_of_nonneg_left s (by positivity)) (by positivity)
      (by positivity)).trans_eq ?_
  ring

end Six.RouteShortStep
#print axioms Six.RouteShortStep.bound
