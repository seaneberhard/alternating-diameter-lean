import Structure.Relative
import Structure.Radii

/-!
# A logarithmic bound on conjugators

Any failure of commutation between a pair and a conjugate is witnessed by
a conjugating word of length at most 16 log n. The alphabet may generate
a proper subgroup. We use normal generation to put all the intermediate
commutators within range of the fixed point test.
-/
open Real Filter Equiv Finset Ten.Reload Ten.LocalBreak Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace ShortNormal

variable {n d : ℕ} {x y g : A n} {D : Ten.Law.Gauge (A n)} {S : Set (A n)}

def reach (n : ℕ) := ⌊16*log (n:ℝ)⌋₊

structure Safe (D : Ten.Law.Gauge (A n)) (R : ℝ) : Prop where
  large : 1 ≤ (n:ℝ)
  full : ∀ g, D.dist g ≤ 4*R → g ≠ 1 → (n:ℝ)/2 ≤ g.val.support.card

variable {R : ℝ}

theorem Safe.miss (m : Safe D R) (a : D.dist x ≤ R) (b : D.dist y ≤ R)
    (ne : x*y ≠ y*x) : (n:ℝ)/2 ≤ (misses x y).card := by
  let g := (y*x)⁻¹*(x*y)
  have small : D.dist g ≤ 4*R := by
    have h := D.triangle (y*x)⁻¹ (x*y)
    rw [D.rev] at h
    unfold g
    linarith only [h,D.triangle y x,D.triangle x y,a,b]
  have eq : g.val.support = misses x y := by
    ext z
    rw [Perm.mem_support,misses,mem_filter,and_iff_right (mem_univ _)]
    change (y*x).val.symm ((x*y).val z) ≠ z ↔ _
    rw [ne_eq,Equiv.symm_apply_eq]
    rfl
  rw [← eq]
  exact m.full g small (fun e => ne (inv_mul_eq_one.mp e).symm)

theorem Safe.bound (m : Safe D R) (X Y : ℕ → A n)
    (cross : ∀ i j, i < j → j < d → X i * Y j = Y j * X i)
    (diag : ∀ i < d, D.dist (X i) ≤ R ∧ D.dist (Y i) ≤ R ∧ X i*Y i ≠ Y i*X i) :
    d ≤ reach n := by
  have h := lengthBound cross (fun i hi =>
    m.miss (diag i hi).1 (diag i hi).2.1 (diag i hi).2.2)
  apply Nat.le_floor
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le m.large)
  linarith only [h]

theorem signalBound (D : Ten.Law.Gauge (A n)) (x g : A n) :
    D.dist (signal x g) ≤ D.dist x+2*D.dist g := by
  have h := D.triangle (g*x) g⁻¹
  rw [D.rev] at h
  unfold signal
  linarith only [h,D.triangle g x]

theorem Safe.resize {h : ℕ} {B C : ℝ} (m : Safe D R)
    (letter : ∀ a ∈ S, D.dist a ≤ C) (pc : 0 ≤ C)
    (room : B+2*h*C ≤ R) (a : D.dist x ≤ B) (b : D.dist y ≤ B)
    (initial : ∃ g, Path S h g ∧ x * signal y g ≠ signal y g * x) :
    ∃ g, Path S (reach n) g ∧ x * signal y g ≠ signal y g * x := by
  obtain ⟨j,le,u,v,⟨g,p,ne⟩,cross,diag⟩ := shortestBreak initial
  refine ⟨g,p.mono (m.bound _ _ cross ?_),ne⟩
  intro i hi
  obtain ⟨l,r,t⟩ := diag i hi
  have step := signalBound D x (u i)⁻¹
  rw [D.rev] at step
  exact ⟨by linarith only [step,a,(l.mono le).cost letter pc,room],
    by linarith only [signalBound D y (v i),b,(r.mono le).cost letter pc,room],t⟩

theorem support_eq (g : A n) : F g + g.val.support.card = (n:ℝ) := by
  have a := card_filter_add_card_filter_not (s:=univ) (fun i : Fin n => g.val i = i)
  rw [card_univ,Fintype.card_fin] at a
  have c : (fixed g).card + g.val.support.card = n := by
    have e : g.val.support = univ.filter fun i : Fin n => ¬g.val i = i := by
      ext i
      simp only [mem_filter,mem_univ,true_and,Perm.mem_support]
    have f : fixed g = univ.filter fun i : Fin n => g.val i = i := by
      ext i
      rw [memFixed,mem_filter,and_iff_right (mem_univ _)]
    rw [e,f]
    exact a
  unfold F
  exact_mod_cast c

end ShortNormal

namespace Ten.Passage.Chain.Residual
open ShortNormal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting (A n) E} {ξ : E} {S : Set (A n)}

def Logs (D : Law.Gauge (A n)) :=
  ∀ S : Set (A n), (∀ a ∈ S, a⁻¹ ∈ S) →
    (∀ a ∈ S, D.dist a ≤ (n:ℝ)^(1.055:ℝ)) →
    ∀ x y : A n, D.dist x ≤ (n:ℝ)^(1.092:ℝ) → D.dist y ≤ (n:ℝ)^(1.092:ℝ) →
    Break S x y → ∃ g, Path S (reach n) g ∧ x * signal y g ≠ signal y g * x

theorem logs :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (A n) E} {ξ : E}, Basic ρ ξ →
      Safe (ρ.gauge ξ) (7*(n:ℝ)^(1.092:ℝ)) ∧ Logs (ρ.gauge ξ) := by
  filter_upwards [regular,shiftPower (show (1.092:ℝ) < 1.11 by norm_num) 28,
    shiftPower (show (0.533:ℝ) < 1 by norm_num) 2,eventually_ge_atTop 1] with n reg a b large
  intro E _ _ ρ ξ test
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast large
  have np := zero_lt_one.trans_le hn
  have safe : Safe (ρ.gauge ξ) (7*(n:ℝ)^(1.092:ℝ)) := by
    refine ⟨hn,?_⟩
    intro g small ne
    have t := test.close g (by linarith only [small,a]) ne
    rw [rpow_one] at b
    linarith only [t,b,support_eq g]
  refine ⟨safe,?_⟩
  intro S symm cost x y hx hy br
  have eq := (reg test).1 S {y} symm (by rintro _ rfl; exact hy) cost
  apply safe.resize cost (by positivity) _ hx hy (findBreak eq br)
  have up := upperSteps hn (by norm_num : (0:ℝ) ≤ 0.037)
  have h := mul_le_mul_of_nonneg_right up (rpow_nonneg np.le 1.055)
  rw [mul_assoc,← rpow_add np,show (0.037:ℝ)+1.055=1.092 by norm_num] at h
  linarith only [h]

#print axioms logs
end Ten.Passage.Chain.Residual
end

