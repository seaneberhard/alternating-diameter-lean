import Six.NestRunCharge
import Six.NestFinishCount
import Six.NestTailSingle
import Six.OrbitTailSum
import Six.OrbitRunsPrice
import Six.OrbitSlack
import Six.OrbitTailTwo

/-!
# The fresh-candidate estimates and signed word counts

Paper.tex lines 951–977. Split on the new letter and the fixed
assignments on the old path. Charge the two continuations according
to the number of common runs, then average over the assignments.
-/

noncomputable section
open Equiv Finset Classical Babai.Alt Diameter250
namespace Six.NestTailFinish

open NestRuns NestRunCharge NestChain NestMatches NestProbe NestKernel
  OrbitExpose OrbitExposeTail OrbitTail OrbitFreshPath
open OrbitTailSplit (tail TailOK)
open NestSigned (steps)

variable {n j e : ℕ} {h : Perm (Fin n)} {P : Prior n j} {U : Prior n j × Prior n j}
  {g : Pair n} {z : Fin n} {a b : Signs (steps n)}

def T (L : ℕ) : ℝ := 2*((L:ℝ)+1)

theorem branch (hp : Path (first h g) (second h g) (expand j false) P)
    (hc : forkCell h P U z g) (ne : a ≠ b)
    (hn : size j + 4*(tail j a).length + 12 ≤ n)
    (small : (T (tail j a).length)^4/n ≤ 1/2) :
    uniform (fun g' => forkCell h P U z g' ∧ OrbitTailSum.meet h P z a b g') ≤
      (1+2*(T (tail j a).length)^12/n) * (n:ℝ)⁻¹ *
        (scale n (size j) (tail j a).length * uniform (forkCell h P U z)) := by
  let L := (tail j a).length
  have he := NestBoundary.lengths j a b
  have hw := after_fork_alternates j a
  have hv := after_fork_alternates j b
  obtain ⟨p,q,valid⟩ := NestBoundary.valid (n:=n) he hw hv (NestBoundary.different j ne)
  let S := univ.filter (fun R : Reln L => Valid p q R)

  have ok (R) (hR : R ∈ S) : Valid p q R := (mem_filter.mp hR).2
  let C := forkCell h P U z
  refine (cover _ S (Run h P z C he) ?_).trans ?_
  · rintro g' ⟨cell,⟨X,hx,tx,ax⟩,⟨Y,hy,ty,ay⟩,heval⟩
    have last : X (Fin.last (tail j a).length) = Y (Fin.last (tail j b).length) := by
      rw [← tx.last_eval, ← ty.last_eval, hx,hy,heval]
    have har := valid _ _ X Y tx ty (hx.trans hy.symm) last
    have avoidX : ∀ i, X i ∉ univ.image P := fun i h' =>
      ax i (by obtain ⟨k,_,hk⟩ := mem_image.mp h'; exact ⟨k,hk⟩)
    have avoidY : ∀ i, Y i ∉ univ.image P := fun i h' =>
      ay i (by obtain ⟨k,_,hk⟩ := mem_image.mp h'; exact ⟨k,hk⟩)
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,har⟩,cell,(X,Y),
      ⟨hx,hy,avoidX,avoidY,g',tx,ty⟩,rfl,tx,ty⟩
  · have price := OrbitRunsPrice.pay (n:=n) (by omega) S p q ok small
    have sc : 0 ≤ scale n (size j) L := by
      unfold scale
      exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (D_pos hn).le) _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right price (mul_nonneg sc (mass C)))
    rw [sum_mul]
    refine sum_le_sum fun R hR => ?_
    exact charge he hw hv hn (fork_depends hp hc.1 z) (assigned_card P z) (mem_assigned P z)
      (ok R hR)

theorem all_turns (hn : Tall n) (he : (2:ℝ)^e ≤ (n:ℝ)^(0.01595:ℝ))
    (h : Perm (Fin n)) (hs : NestSquare.fixed (h^2) < (n:ℝ)^(0.804:ℝ)) :
    OrbitTail.Uniform h e :=
  ⟨OrbitTailOne.single hn he h hs,
    OrbitTailTwo.double hn he h hs (fun hp hc ne len small => branch hp hc ne len small)⟩

theorem tests (hn : Tall n) : OrbitFresh.Tests n := by
  intro a _ hs k hk hk'
  have sq : NestSquare.fixed (a.val^2) < (n:ℝ)^(0.804:ℝ) := by
    rwa [← Subgroup.coe_pow,NestWords.fixed_val]
  exact all_turns hn (OrbitBudget.turns_fit hn (u:=0.05295) (by norm_num) (by norm_num) hk hk')
    a.val sq

theorem counts (hn : Tall n) : OrbitOrdinary.Counts n :=
  NestFinishCount.counts hn (tests hn)

end Six.NestTailFinish

#print axioms Six.NestTailFinish.counts
