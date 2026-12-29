import Ten.TraceComparison
import Ten.HalfSupport
import Mathlib.Algebra.Order.Ring.Pow
import Ten.BurstBlock

/-!
# The trace loss from discarding part of a law

A retained law of mass z means that its probability at each point,
multiplied by z, is bounded by that of the original law.
-/

open Matrix Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Law

section
variable {G : Type*} [Group G] [Fintype G] {p q u v : Law G} {z y : ℝ}

def Keeps (p q : Law G) (z : ℝ) : Prop :=
  0 ≤ z ∧ ∀ g, z * q.w g ≤ p.w g

omit [Group G] in
theorem full (p : Law G) : p.Keeps p 1 := ⟨zero_le_one,fun _ => by simp⟩

theorem Keeps.backward (h : p.Keeps q z) : p.rev.Keeps q.rev z :=
  ⟨h.1,fun g => h.2 g⁻¹⟩

theorem Keeps.combine (h : p.Keeps q z) (a : u.Keeps v y) :
    (p.prod u).Keeps (q.prod v) (z*y) := by
  refine ⟨mul_nonneg h.1 a.1,fun g => ?_⟩
  simp only [prod,Finset.mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul (h.2 r) (a.2 _) (mul_nonneg a.1 (v.nn _)) (p.nn _)

theorem Keeps.gram (h : p.Keeps q z) : p.gram.Keeps q.gram (z*z) :=
  h.backward.combine h

theorem Keeps.iterate (h : p.Keeps q z) (m : ℕ) :
    (p.power m).Keeps (q.power m) (z^m) := by
  induction m with
  | zero => rw [power,power,pow_zero]; exact full _
  | succ m ih => rw [power,power,pow_succ']; exact h.combine ih

end

open Ten.Twist Ten.Involution
variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {p q : Law H} {z : ℝ}

theorem Keeps.trace (h : p.Keeps q z) (t m : ℕ) :
    z^m * traceAt q.w (fun g : H => g.val) t m ≤ traceAt p.w (fun g : H => g.val) t m := by
  rw [asTrace,asTrace]
  rw [← op_power,← op_power,op_trace,op_trace,Finset.mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((h.iterate m).2 g) (by positivity)

theorem Keeps.insert (h : p.Keeps q z) (B : Law H) (t m : ℕ) :
    (z*z)^m * traceAt (B.prod q).gram.w (fun g : H => g.val) t m ≤
      traceAt p.gram.w (fun g : H => g.val) t m :=
  ((show (B.prod p).Keeps (B.prod q) z from
    by simpa only [one_mul] using (full B).combine h).gram.trace t m).trans (insertTrace B p t m)

end Ten.Law
end

/-!
## Restoring the initial trace before an accelerated block

The input walk is an independent quotient. We can retain only a
fraction of one half of its power and then prepend any law. This
loses at most a factor 3/2 if the discarded mass is at most one part
in 10^10 and the initial time is at most 20,000.
-/

open Matrix Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Law
open Ten.Twist

theorem retained {m : ℕ} (hm : m ≤ 20000) {z : ℝ} (hz : 1-1/10^10 ≤ z) :
    2 ≤ 3*(z*z)^m := by
  have a : (-2:ℝ) ≤ z-1 := by linarith
  have b := one_add_mul_le_pow a (m+m)
  rw [show 1+(z-1)=z by ring,pow_add,← mul_pow] at b
  have c : (↑(m+m:ℕ):ℝ) ≤ 40000 := by exact_mod_cast (show m+m ≤ 40000 by omega)
  have e := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) (m+m))
  linarith only [b,c,e]

variable {n : ℕ} {H : Subgroup (Perm (Fin n))}

theorem resetTrace {p q : Law H} (B : Law H) {z : ℝ} {t m r : ℕ}
    (hm : m ≤ 20000) (hz : 1-1/10^10 ≤ z) (keep : (p.halfLaw r).Keeps q z)
    (old : traceAt p.gram.w (fun g : H => g.val) t (r*m) ≤ 2) :
    traceAt (B.prod q).gram.w (fun g : H => g.val) t m ≤ 3 := by
  have a := keep.insert B t m
  have b : traceAt (p.halfLaw r).gram.w (fun g : H => g.val) t m ≤ 2 := by
    rw [asTrace,half_op,← pow_mul,← asTrace]
    exact old
  have hp : 0 < (z*z)^m := by
    have : 0 < z := by linarith only [hz]
    positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_comm _ (3:ℝ)]
  exact (a.trans b).trans (retained hm hz)

end Ten.Law
end

/-!
## Restriction to the ball chosen in the displacement argument

The restriction has mass at least 1−10⁻¹⁰. Both the retained fraction
and the exact formula for the new law are available to later steps.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Law

variable {G : Type*} [Group G] [Fintype G] (p : Law G) (d : Gauge G) {W : ℝ}

def part (W : ℝ) (u : G) := if d.dist u ≤ 10^5 * W then p.w u else 0

def kept (W : ℝ) := ∑ u, part p d W u

theorem keptLarge (hw : 0 < W) (hr : ∑ u, p.w u * d.dist u ^ 2 ≤ W^2) :
    1-1/10^10 ≤ kept p d W := by
  have one (u : G) : (p.w u - part p d W u)*(10^5*W)^2 ≤ p.w u * d.dist u ^ 2 := by
    unfold part
    split
    · rw [sub_self,zero_mul]
      exact mul_nonneg (p.nn u) (sq_nonneg _)
    · rename_i h
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_not_ge h) _) (p.nn u)
  have h := (sum_le_sum (s:=univ) fun u _ => one u).trans hr
  rw [← sum_mul,sum_sub_distrib,p.total] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < W^2)
  unfold kept
  linarith only [h]

def restrictBall (W : ℝ) (h : 0 < kept p d W) : Law G where
  w u := part p d W u / kept p d W
  nn u := div_nonneg (by unfold part; split; exact p.nn _; exact le_rfl) h.le
  total := by rw [← sum_div]; exact div_self h.ne'

theorem restrictExact (h : 0 < kept p d W) (u : G) :
    kept p d W * (restrictBall p d W h).w u = part p d W u := by
  exact mul_div_cancel₀ _ h.ne'

theorem restrictKeeps (h : 0 < kept p d W) :
    p.Keeps (restrictBall p d W h) (kept p d W) := by
  refine ⟨h.le,fun u => ?_⟩
  rw [restrictExact]
  unfold part
  split
  · exact le_rfl
  · exact p.nn _

theorem restrictInside (h : 0 < kept p d W) :
    (restrictBall p d W h).inside d (10^5*W) := by
  intro u hu
  by_contra e
  exact hu (by simp [restrictBall,part,e])

end Ten.Law
end

/-!
## Accelerated trace with a new law at each block

Start with a trace at time r*m. Truncate one half of the r-step walk
in an arbitrary subadditive gauge, prepend an auxiliary law B, and
take the independent quotient. The trace at the larger length for
the new law is at most 2 at the original time r*m. The hypothesis
on elementary abelian cosets is needed only for B.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Burst

open Ten.Involution Ten.Twist

theorem insertBlock {m k r : ℕ} (hm : 0 < m) (mh : m ≤ 20000) (many : 3*m ≤ k)
    (times : r*m = m+k) {x Y β G : ℝ}
    (hx : 0 < x) (hy : Y ≤ 1/4) (hb : 1/2 ≤ β) (ht : β+0.00003 ≤ 1)
    (hg : exp (tally (β+0.00003) 0.99999 Y m k) ≤ G) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : ℕ), (n:ℝ)^x ≤ s → (s:ℝ) ≤ (n:ℝ)^Y →
    ∀ {H : Subgroup (Perm (Fin n))} (p B : Law H) (d : Law.Gauge H) {W R : ℝ},
      0 < W → 0 ≤ R →
      (∑ u, (p.halfLaw r).w u * d.dist u ^ 2 ≤ W^2) →
      cosetBound B.w ((n:ℝ)^(-(G*s))) → B.inside d R →
      (∀ u, d.dist u ≤ 2*((m+k:ℕ):ℝ)*(R+10^5*W) → u^2 ≠ 1 →
        (fixedCount (Fin n) u:ℝ) ≤ (n:ℝ)^β) →
      traceAt p.gram.w (fun u : H => u.val) s (r*m) ≤ 2 →
    let Q := p.halfLaw r
    let C := tally (β+0.00003) 0.99997 x m k / x
    ∃ h : 0 < Q.kept d W, ∃ v : ℕ, s < v ∧
      (v:ℝ) ≤ (s:ℝ)*exp (tally (β+0.00003) 0.99999 Y m k) ∧
      C ≤ (log (n:ℝ)+C)*(log (log (v:ℝ)) - log (log (s:ℝ))) ∧
      traceAt (B.prod (Q.restrictBall d W h)).gram.w (fun u : H => u.val) v (r*m) ≤ 2 := by
  filter_upwards [blockPrice hm many hx hy hb ht hg] with n ready
  intro s low high H p B d W R hw hr energy cap near test old
  have hz := (p.halfLaw r).keptLarge d hw energy
  have h : 0 < (p.halfLaw r).kept d W := by linarith only [hz]
  let Q' := (p.halfLaw r).restrictBall d W h
  have keep := (p.halfLaw r).restrictKeeps d h
  have init := Law.resetTrace B mh hz keep old
  have g := B.cap_left Q' (by positivity) cap
  have a := B.inside_prod Q' d near ((p.halfLaw r).restrictInside d h)
  refine ⟨h,?_⟩
  rw [times]
  exact ready s low high (B.prod Q') d (by positivity) g a test init

end Ten.Burst
end

#print axioms Ten.Law.Keeps.insert
#print axioms Ten.Law.resetTrace
#print axioms Ten.Law.keptLarge
#print axioms Ten.Law.restrictKeeps
#print axioms Ten.Burst.insertBlock
