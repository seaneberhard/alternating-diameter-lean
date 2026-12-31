import Ten.CycleMean
import Ten.Chains

/-!
# Cutting permutation cycles into chains

Give each point its index measured from an arbitrary starting point
on its cycle. Cutting at indices divisible by m yields chains of
length at most m. A row records both distances to the ends.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Twist.Cut

variable {Ω : Type*} [Fintype Ω] (p : Perm Ω) {m : ℕ}

def base (x : Ω) := (Quotient.mk (Perm.SameCycle.setoid p) x).out

theorem reaches (x : Ω) : ∃ j : ℕ, (p^j) (base p x) = x :=
  Perm.SameCycle.exists_nat_pow_eq (Quotient.exact
    (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid p) x)))

def pos (x : Ω) := Nat.find (reaches p x)

theorem loc (x : Ω) : (p^(pos p x)) (base p x) = x := Nat.find_spec (reaches p x)

omit [Fintype Ω] in
theorem base_succ (x : Ω) : base p (p x) = base p x :=
  congrArg Quotient.out (Quotient.sound (Perm.SameCycle.refl p x).apply_left)

theorem succ (x : Ω) (hx : 0 < pos p (p x)) :
    pos p (p x) = pos p x + 1 := by
  apply le_antisymm
  · apply Nat.find_min' (reaches p (p x))
    rw [base_succ,pow_succ',Perm.mul_apply,loc]
  · have h := loc p (p x)
    rw [base_succ,show pos p (p x) = pos p (p x) - 1 + 1 by omega,pow_succ',
      Perm.mul_apply] at h
    have he : pos p x ≤ pos p (p x) - 1 :=
      Nat.find_min' (reaches p x) (p.injective h)
    omega

def dep (m : ℕ) (x : Ω) := pos p x % m

theorem rise (hm : 0 < m) (x : Ω) (hx : 0 < dep p m (p x)) :
    dep p m (p x) = dep p m x + 1 := by
  have ha : 0 < pos p (p x) := hx.trans_le (Nat.mod_le _ _)
  unfold dep at hx ⊢
  rw [succ p x ha,← Nat.mod_add_mod] at hx ⊢
  have h := Nat.mod_lt (pos p x) hm
  apply Nat.mod_eq_of_lt
  by_contra! he
  rw [show pos p x % m + 1 = m by omega,Nat.mod_self] at hx
  omega

theorem run (hm : 0 < m) (x : Ω) (j : ℕ)
    (h : ∀ i < j, 0 < dep p m (p ((p^i) x))) :
    dep p m ((p^j) x) = dep p m x + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',Perm.mul_apply,rise p hm _ (h j (by omega)),ih (fun i hi => h i (by omega))]
    omega

theorem exit (hm : 0 < m) (x : Ω) : ∃ j : ℕ, dep p m (p ((p^j) x)) = 0 := by
  by_contra! h
  have he := run p hm x m (fun i _ => Nat.pos_of_ne_zero (h i))
  have hi : dep p m ((p^m) x) < m := Nat.mod_lt _ hm
  omega

def left (hm : 0 < m) (x : Ω) := Nat.find (exit p hm x)

theorem last (hm : 0 < m) (x : Ω) :
    dep p m (p ((p^(left p hm x)) x)) = 0 := Nat.find_spec (exit p hm x)

theorem left_lt (hm : 0 < m) (x : Ω) : left p hm x < m := by
  have h := run p hm x (left p hm x) fun _ hi =>
    Nat.pos_of_ne_zero (Nat.find_min (exit p hm x) hi)
  have he : dep p m ((p^(left p hm x)) x) < m := Nat.mod_lt _ hm
  omega

theorem last_iff (hm : 0 < m) (x : Ω) :
    0 < left p hm x ↔ 0 < dep p m (p x) := by
  have h := last p hm x
  constructor
  · exact fun hx => Nat.pos_of_ne_zero (Nat.find_min (exit p hm x) hx)
  · intro he
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf] at h
    exact (Nat.ne_of_gt he) h

theorem drop (hm : 0 < m) (x : Ω) (hx : 0 < left p hm x) :
    left p hm x = left p hm (p x) + 1 := by
  apply le_antisymm
  · apply Nat.find_min' (exit p hm x)
    rw [pow_succ,Perm.mul_apply,last]
  · have h := last p hm x
    rw [show left p hm x = left p hm x - 1 + 1 by omega,pow_succ,Perm.mul_apply] at h
    have he : left p hm (p x) ≤ left p hm x - 1 :=
      Nat.find_min' (exit p hm (p x)) h
    omega

def paths (hm : 0 < m) : Chains p (Fin m × Fin m) where
  row x := (⟨dep p m x,Nat.mod_lt _ hm⟩,⟨left p hm x,left_lt p hm x⟩)
  depth a := a.1.val
  active a := 0 < a.2.val
  previous x hx := by
    apply (last_iff p hm _).mpr
    rwa [Chains.cancel2]
  step x hx := rise p hm x ((last_iff p hm x).mp hx)
  same x y hx e := by
    have e1 : dep p m x = dep p m y := congrArg (fun a => a.1.val) e
    have e2 : left p hm x = left p hm y := congrArg (fun a => a.2.val) e
    change 0 < left p hm x at hx
    have hy : 0 < left p hm y := by omega
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · exact (rise p hm x ((last_iff p hm x).mp hx)).trans
        ((congrArg Nat.succ e1).trans (rise p hm y ((last_iff p hm y).mp hy)).symm)
    · exact Nat.succ.inj ((drop p hm x hx).symm.trans (e2.trans (drop p hm y hy)))

end Ten.Twist.Cut

#print axioms Ten.Twist.Cut.paths
