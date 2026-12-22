import Reduction.Resampling

/-! The bridge estimate in Section 3. A common relabelling of a path through a
disjoint tuple avoids the cost of conditioning independent lists to be injective. -/

noncomputable section
open Finset
namespace Babai.Alt.Reading
open Classical
variable {n t : ℕ} {c : ℝ} {x y z : Tuples n t}

/-- The two endpoints consist of distinct letters and differ exactly at i. -/
def Replacement (i : Fin t) (x y : Tuples n t) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

/-- Simultaneous uniform relabelling of both endpoints. -/
def edgeMean (g : Tuples n t → ℝ) (x y : Tuples n t) : ℝ :=
  (randomPerm n).mean fun v => |g (v • x) - g (v • y)|

private lemma edge_triangle (g : Tuples n t → ℝ) (x y z : Tuples n t) :
    edgeMean g x z ≤ edgeMean g x y + edgeMean g y z := by
  unfold edgeMean
  rw [← Law.mean_add]
  apply Law.mono
  intro v _
  exact abs_sub_le _ _ _

private lemma travel (g : Tuples n t → ℝ)
    (localBound : ∀ i X Y, Replacement i X Y → edgeMean g X Y ≤ c)
    (a : Repair.Apart x y) : edgeMean g x y ≤ t * c := by
  have m (D : Finset (Fin t)) : edgeMean g x (Repair.splice a D) ≤ D.card * c := by
    induction D using Finset.induction_on with
    | empty =>
      have q : Repair.splice a ∅ = x :=
        Function.Embedding.ext fun i => by simp [Repair.splice]
      simp only [q,edgeMean,sub_self,abs_zero,Law.const,card_empty,Nat.cast_zero,zero_mul,le_refl]
    | @insert i D hi ih =>
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      refine (edge_triangle g x (Repair.splice a D) _).trans
        (add_le_add ih (localBound i _ _ ?_))
      constructor
      · change (if i ∈ D then y i else x i) ≠ (if i ∈ insert i D then y i else x i)
        simpa [hi] using a i i
      intro j hj
      simp [Repair.splice,hj]
      rfl
  have full : Repair.splice a univ = y :=
    Function.Embedding.ext fun i => by simp [Repair.splice]
  simpa only [full,card_univ,Fintype.card_fin] using m univ

private lemma two_legs (ht : 3*t ≤ n) (g : Tuples n t → ℝ)
    (localBound : ∀ i X Y, Replacement i X Y → edgeMean g X Y ≤ c)
    (x y : Tuples n t) : edgeMean g x y ≤ 2*(t*c) := by
  obtain ⟨w,hw,hw'⟩ := Repair.bridge ht x y
  rw [two_mul]
  exact (edge_triangle g x w y).trans
    (add_le_add (travel g localBound hw) (travel g localBound hw'))

private lemma double_variance {X : Type} {B : Finset X} (μ : Law B) (g : X → ℝ) :
    μ.mean (fun x => μ.mean fun y => (g x-g y)^2) =
      2 * μ.mean (fun x => (g x-μ.mean g)^2) := by
  have e (x : X) :
      μ.mean (fun y => (g x-g y)^2) =
      μ.mean (fun y => g y^2) - (2*μ.mean g)*g x + g x^2 := by
    simp_rw [show ∀ y, (g x-g y)^2 = (g y-g x)^2 from fun y => by ring]
    rw [μ.deviation g (g x)]
    ring
  simp_rw [e]
  rw [μ.mean_add,μ.mean_sub,μ.const,μ.scale,μ.deviation g (μ.mean g)]
  ring

private lemma square_abs (g : Tuples n t → ℝ)
    (unit : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (x y : Tuples n t) :
    (g x - g y)^2 ≤ |g x-g y| := by
  have bound : |g x-g y| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [(unit x).1,(unit y).2],
                by linarith only [(unit y).1,(unit x).2]⟩
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) bound

/-- Every single-coordinate replacement has uniform mean absolute change
at most c. Then the variance on uniform injective tuples is at most t c. -/
theorem variance_bridge (ht : 3*t ≤ n) (g : Tuples n t → ℝ)
    (unit : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (localBound : ∀ i X Y, Replacement i X Y → edgeMean g X Y ≤ c) :
    unif (fun x => (g x-unif g)^2) ≤ t*c := by
  have : Nonempty (Tuples n t) := ⟨Fin.castLEEmb (by omega)⟩
  let μ := Slot.flat (Tuples n t)
  let ν := randomPerm n
  have fixed (v : Sym n) : μ.mean (fun x => μ.mean fun y => |g (v • x)-g (v • y)|) =
      μ.mean (fun x => μ.mean fun y => |g x-g y|) := by
    let f := fun p : Tuples n t × Tuples n t => (v • p.1,v • p.2)
    have inj : Function.Injective f := by
      intro p q eq
      exact Prod.ext ((MulAction.toPerm v).injective (congrArg Prod.fst eq))
        ((MulAction.toPerm v).injective (congrArg Prod.snd eq))
    exact Slot.flat_pair f inj (fun x y => |g x-g y|)
  have d : μ.mean (fun x => μ.mean fun y => |g x-g y|) ≤ 2*(t*c) := by
    calc
      _ = ν.mean (fun v => μ.mean fun x => μ.mean fun y => |g (v • x)-g (v • y)|) := by
        simp_rw [fixed,Law.const]
      _ = μ.mean (fun x => μ.mean fun y => edgeMean g x y) := by
        rw [ν.swap μ]
        exact μ.congr (fun x _ => ν.swap μ (fun v y => |g (v • x)-g (v • y)|))
      _ ≤ _ := μ.cap _ _ (fun x _ => μ.cap _ _ (fun y _ => two_legs ht g localBound x y))
  have q : 2 * μ.mean (fun x => (g x-μ.mean g)^2) ≤ 2*(t*c) := by
    rw [← double_variance]
    exact le_trans (μ.mono fun x _ => μ.mono fun y _ => square_abs g unit x y) d
  have h := (mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num)).mp q
  simpa only [μ,Slot.flat_mean] using h

private lemma new_letter {i : Fin t} (a : Replacement i x y) :
    Function.Injective (Slot.put (y i) (x : Fin t → Fin n)) := by
  refine (Slot.put_inj _ _).mpr ⟨?_,x.injective⟩
  intro e
  obtain ⟨j,_,h⟩ := mem_image.mp e
  by_cases b : j = i
  · exact a.1 (b ▸ h)
  exact b (y.injective ((a.2 j b).symm.trans h))

/-- For any fixed coordinate the same mean is obtained from every
ordered pair of distinct replacements at that coordinate. -/
theorem edgeMean_eq {i : Fin t} {x' y' : Tuples n t}
    (g : Tuples n t → ℝ) (a : Replacement i x y) (b : Replacement i x' y') :
    edgeMean g x y = edgeMean g x' y' := by
  obtain ⟨v,hv⟩ := Equiv.Perm.exists_extending_pair _ _ (new_letter b) (new_letter a)
  have ex (j : Fin t) : v (x' j) = x j := by
    simpa only [Slot.put,Fin.cons_succ] using hv j.succ
  have hy : v • y' = y := by
    apply Function.Embedding.ext
    intro j
    change v (y' j) = y j
    by_cases h : j = i
    · subst j
      simpa only [Slot.put,Fin.cons_zero] using hv 0
    rw [← b.2 j h,← a.2 j h,ex]
  have hx : v • x' = x := Function.Embedding.ext ex
  rw [← hx,← hy]
  unfold edgeMean
  simp_rw [← mul_smul]
  exact Nest.perm_right v (fun w => |g (w • x') - g (w • y')|)

/-- The variance test of Section 3, with no error for repeated letters.
The witnessing pair ensures that the conclusion is nonvacuous. -/
theorem variance_replacement (ht : 3*t ≤ n) (g : Tuples n t → ℝ)
    (unit : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (large : t*c < unif (fun x => (g x-unif g)^2)) :
    ∃ i : Fin t, (∃ x y : Tuples n t, Replacement i x y) ∧
      ∀ x y : Tuples n t, Replacement i x y → c < edgeMean g x y := by
  have e : ∃ i X Y, Replacement i X Y ∧ c < edgeMean g X Y := by
    by_contra! h
    exact large.not_ge (variance_bridge ht g unit h)
  obtain ⟨i,X,Y,a,b⟩ := e
  exact ⟨i,⟨X,Y,a⟩,fun _ _ p => b.trans_eq (edgeMean_eq g a p)⟩

open Real

/-- With the parameters of the reading proof this is the claimed lower
bound on the uniform comparison mean of the centred absolute difference. -/
theorem variance_signal {H : ℝ} (height : 10^4 ≤ H)
    (ht : 3*t ≤ n) (size : (t:ℝ) ≤ exp (H/10)) (g : Tuples n t → ℝ)
    (unit : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (large : exp (-100*H) < unif (fun x => (g x-unif g)^2)) :
    ∃ i : Fin t, (∃ x y : Tuples n t, Replacement i x y) ∧
      ∀ x y : Tuples n t, Replacement i x y →
        exp (-101*H) ≤ (randomPerm n).mean
          (fun v => |g (v • x)-g (v • y)| - exp (-200*H)) := by
  have p : exp (-200*H) ≤ exp (-101*H) :=
    exp_le_exp.mpr (by linarith only [height])
  have w : 2 ≤ exp (9*H/10) :=
    (show (2:ℝ) ≤ 9*H/10 + 1 by linarith only [height]).trans (add_one_le_exp _)
  have bound : (t:ℝ)*(exp (-101*H)+exp (-200*H)) ≤ exp (-100*H) := by
    calc
      _ ≤ exp (H/10) * (2 * exp (-101*H)) :=
        mul_le_mul size (by linarith only [p]) (by positivity) (by positivity)
      _ ≤ exp (H/10) * (exp (9*H/10) * exp (-101*H)) := by gcongr
      _ = exp (-100*H) := by rw [← exp_add,← exp_add];congr 1;ring
  obtain ⟨i,e,r⟩ := variance_replacement ht g unit (bound.trans_lt large)
  refine ⟨i,e,fun x y h => ?_⟩
  rw [Law.mean_sub,Law.const]
  exact le_sub_iff_add_le.mpr (r x y h).le

end Babai.Alt.Reading
end
