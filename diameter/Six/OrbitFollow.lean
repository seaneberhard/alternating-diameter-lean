import Six.OrbitSwap
import Six.OrbitSlice
import Six.OrbitOutside
import Six.OrbitLower

/-! The second fresh-letter count. Stop at the first repeated old
letter, paying at most one exposed-label probability per step.
Paper.tex lines 956–966. -/
noncomputable section
open Finset Equiv Classical Real Diameter250 Babai.Alt Vtlean.NonVN
open Six.OrbitExpose Six.NestChain Six.OrbitSwap Six.OrbitSlice

namespace Six.OrbitFollow
variable {n k : ℕ} {h : Perm (Fin n)} {c : Bool} {w : List Letter}
    {x y : Fin n} {S : Finset (Fin n)} {P Q : Pair n → Prop}

lemma dominated {R : Pair n → Prop} (h : ∀ g, R g → P g ∨ Q g) :
    uniform R ≤ uniform P + uniform Q := by
  unfold uniform OrbitCount.event
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  split
  · rename_i e
    rcases h g e with a|a
    · rw [ite_eq_left a]
      exact le_add_of_nonneg_right (by split <;> positivity)
    · rw [ite_eq_left a]
      exact le_add_of_nonneg_left (by split <;> positivity)
  · split_ifs <;> positivity

lemma gather (f : Pair n → Fin n) (P R : Pair n → Prop) {C : ℝ} (hC : 0 ≤ C)
    (U : Finset (Fin n))
    (k : ∀ y ∉ U, uniform (fun g => (P g ∧ f g = y) ∧ R g) ≤
      C * uniform (fun g => P g ∧ f g = y)) :
    uniform (fun g => P g ∧ f g ∉ U ∧ R g) ≤ C * uniform P := by
  rw [split_by _ f, split_by P f, mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases b : y ∈ U
  · have d : (fun g => (P g ∧ f g ∉ U ∧ R g) ∧ f g = y) = (fun _ => False) := by
      funext g
      exact propext ⟨fun e => e.1.2.1 (e.2.symm ▸ b),False.elim⟩
    rw [d]
    have v : uniform (n:=n) (fun _ => False) = 0 := by simp [uniform,OrbitCount.event]
    rw [v]; exact mul_nonneg hC (nn _)
  · exact le_trans (uniform_mono fun g e => ⟨⟨e.1.1,e.2⟩,e.1.2.2⟩) (k y b)

theorem follow (h : Perm (Fin n)) (p : OrbitSwap.Stable P S x c)
    (hx : x ∉ S) (alt : Alternates c w false)
    (s : S.card + w.length ≤ k) :
    ((n:ℝ) - k)*uniform (fun g => P g ∧ Ends h g w x S) ≤
      (NestSquare.fixed h + w.length * (k:ℝ))*uniform P := by
  have hf : 0 ≤ NestSquare.fixed h := by unfold NestSquare.fixed; positivity
  induction w generalizing P S x c with
  | nil =>
    change c = false at alt
    subst c
    simp only [Ends,List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (nn _)) (loop h p hx)
    exact sub_le_sub_left (Nat.cast_le.mpr (by simpa using s)) _
  | cons a w ih =>
    change a.1 = c ∧ Alternates (!c) w false at alt
    obtain ⟨rfl,alt⟩ := alt
    rw [List.length_cons] at s
    let f := fun g => step h g a x
    let R := fun g => Ends h g w (f g) (insert x S)
    have edge : ((n:ℝ) - k)*uniform (fun g => P g ∧ f g ∈ S) ≤ k * uniform P := by
      have u : (S.card:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left u _) (nn _)).trans
        ((hit h a p hx).trans (mul_le_mul_of_nonneg_right u (nn _)))
    have u : uniform (fun g => P g ∧ Ends h g (a::w) x S) ≤
        uniform (fun g => P g ∧ f g ∈ S) +
          uniform (fun g => P g ∧ f g ∉ insert x S ∧ R g) := by
      refine dominated ?_
      rintro g ⟨hg,he⟩
      rcases he with b | ⟨b,t,r⟩
      · exact Or.inl ⟨hg,b⟩
      · exact Or.inr ⟨hg,fun e => (mem_insert.mp e).elim b t,r⟩
    have v : ((n:ℝ)-k) * uniform (fun g => P g ∧ f g ∉ insert x S ∧ R g) ≤
        (NestSquare.fixed h + w.length * (k:ℝ)) * uniform P := by
      by_cases q : 0 < (n:ℝ)-k
      · rw [← le_div_iff₀' q, mul_div_right_comm]
        refine gather f P R (by positivity) _ ?_
        intro y hy
        rw [div_mul_eq_mul_div,le_div_iff₀' q]
        refine le_trans (mul_le_mul_of_nonneg_left (uniform_mono ?_) q.le)
          (ih (extend a p y) hy alt ?_)
        · rintro g ⟨⟨hg,eq⟩,r⟩
          exact ⟨⟨hg,eq⟩,show Ends h g w y (insert x S) from eq ▸ r⟩
        · rw [card_insert_of_notMem hx]; omega
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt q) (nn _)).trans
          (mul_nonneg (by positivity) (nn _))
    by_cases q : 0 ≤ (n:ℝ)-k
    · refine (mul_le_mul_of_nonneg_left u q).trans ?_
      rw [mul_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [edge,v]
    · exact (mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge q).le (nn _)).trans
        (mul_nonneg (by positivity) (nn _))


lemma start_loop {j : ℕ} :
    OrbitSwap.Stable (fun g => slice h j x S g ∧ (g.1⁻¹*h*g.1) y = y) S y true := by
  rintro g g' e z ⟨p,b⟩
  refine ⟨OrbitSlice.stable (fun u t => e u t false) (fun u t => e u t true) p,?_⟩
  change g.1 y = g'.1 y at z
  apply g'.1.injective
  have u := congrArg g.1 b
  simp [Perm.mul_apply] at u ⊢
  rwa [← z]

theorem next (hn : Tall n) (a : A n)
    (hf : (n:ℝ)^(0.5054:ℝ) ≤ ((fixed a).card:ℝ))
    (hk : start n ≤ k) (hk' : k ≤ OrbitBudget.size n 0.05295)
    (j : ℕ) (hj : j < OrbitExactTree.turns k) (x y : Fin n) :
    uniform (OrbitRoots.exterior a.val j x y) ≤
      (1+(n:ℝ)^(-0.01:ℝ)/1000)*OrbitRoots.rate a.val*uniform (OrbitRoots.root a.val j x) := by
  have h₀ : (n:ℝ)^(0.5054:ℝ) ≤ NestSquare.fixed a.val := by rwa [NestWords.fixed_val]
  have h₁ := (OrbitLower.length_bound hn hk hk' hj).1
  let m := (expand j false).length
  let b := 2*m+1
  have nb : 0 < (n:ℝ)-b := sub_pos.mpr (Nat.cast_lt.mpr (OrbitOutside.pos hn h₁))
  have hf' : 0 ≤ NestSquare.fixed a.val := (rpow_nonneg (Nat.cast_nonneg _) _).trans h₀
  refine OrbitSlice.join _ _ _ _ (by unfold OrbitRoots.rate; positivity) ?_
  intro S hs hy
  let E := slice a.val j x S
  have st : OrbitSwap.Stable E S y false :=
    fun _ _ e _ => OrbitSlice.stable (fun u t => e u t false) (fun u t => e u t true)
  let R := fun g => E g ∧ (g.1⁻¹*a.val*g.1) y = y
  have sb : (S.card:ℝ) ≤ b := Nat.cast_le.mpr (by unfold b m; omega)
  have first : uniform R ≤ NestSquare.fixed a.val / (n-b:ℝ) * uniform E := by
    rw [div_mul_eq_mul_div,le_div_iff₀' nb]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left sb _) (nn _)).trans (loop a.val st hy)

  have second : uniform (fun g => R g ∧ Ends a.val g (expand j false) y S) ≤
      (NestSquare.fixed a.val + (m:ℝ)*b) / (n-b:ℝ) * uniform R := by
    rw [div_mul_eq_mul_div,le_div_iff₀' nb]
    exact follow a.val start_loop hy (expand_alternates j false) (by unfold b m; omega)
  have c : (NestSquare.fixed a.val + (m:ℝ)*b) / (n-b:ℝ) *
        (NestSquare.fixed a.val / (n-b:ℝ)) ≤
        (1+(n:ℝ)^(-0.01:ℝ)/1000)*OrbitRoots.rate a.val := by
    unfold b m
    push_cast
    exact OrbitOutside.bound hn h₀ h₁
  rw [show (fun g => E g ∧ (g.1⁻¹*a.val*g.1) y = y ∧ Ends a.val g (expand j false) y S) =
      (fun g => R g ∧ Ends a.val g (expand j false) y S) by
    funext g; exact propext and_assoc.symm]
  refine second.trans ((mul_le_mul_of_nonneg_left first (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right c (nn _)

theorem estimates (hn : Tall n) (a : A n)
    (hf : (n:ℝ)^(0.5054:ℝ) ≤ ((fixed a).card:ℝ))
    (hs : ((fixed (a ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ))
    (hk : start n ≤ k) (hk' : k ≤ OrbitBudget.size n 0.05295) :
    OrbitRoots.Estimates a.val (OrbitExactTree.turns k) :=
  ⟨OrbitLower.first hn a hf hs hk hk',next hn a hf hk hk'⟩

end Six.OrbitFollow
