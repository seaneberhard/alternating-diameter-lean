import Improved.Diagonal

/-!
# Row counts of the smaller and larger graphs

The column bound is used exactly when comparing two different rows. We
expose the target of the second edge before its source, so it makes no
difference whether the two edges share a target.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {budget : ℕ}
variable {B : Finset (A n)} {μ : Babai.Law B}

def aim (G : Arcs n) (x : Fin n) (σ : Sym n) := row G (σ x)

lemma row_sum (G : Arcs n) : ∑ i, (#(row G i):ℝ) = G.card := by
  have z : ∑ p : Fin n × Fin n, bit (p ∈ G) = (G.card:ℝ) := by
    rw [bit_sum]
    simp
  rw [Fintype.sum_prod_type] at z
  simpa only [bit_sum,row] using z

lemma Bounded.aim {η : ℝ} (b : Bounded H d) (h : Sample μ η budget)
    (c : (1-2*η)*n*d ≤ (H.card:ℝ)) (x : Fin n) :
    Target μ {x} (aim H x) d η := by
  refine ⟨by simp,?_,fun σ => b.out _,?_,?_⟩
  · intro σ τ e
    unfold Initial.aim
    rw [e x (mem_singleton_self x)]
  · intro σ i hi
    rw [mem_singleton.mp hi]
    exact fun e => b.simple _ (row_iff.mp e)
  apply le_of_mul_le_mul_left _ h.tall.pos
  apply le_trans _ (h.first x (fun i => (#(row H i):ℝ)) (fun _ => by positivity))
  rw [row_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left c
    (show 0 ≤ 1-η by linarith only [h.bounds.2]))
  have p : 0 ≤ (n:ℝ)*d := by positivity
  linarith only [mul_nonneg h.bounds.1.le p,mul_nonneg (sq_nonneg (η)) p]

variable (a : Diagram P G H d)
include a

lemma Diagram.outG : Bounded G d := by
  refine ⟨fun i => le_trans (card_le_card ?_) (a.bounded.out i),
    fun i => le_trans (card_le_card ?_) (a.bounded.into i),fun i e => a.bounded.simple i (a.sub e)⟩
  · exact fun _ e => row_iff.mpr (a.sub (row_iff.mp e))
  · exact fun _ e => col_iff.mpr (a.sub (col_iff.mp e))

lemma Diagram.aimG (h : Sample μ (δ n) budget) (x : Fin n) : Target μ {x} (aim G x) d :=
  a.outG.aim h a.edges x

lemma Diagram.aimH (h : Sample μ (δ n) budget) (x : Fin n) : Target μ {x} (aim H x) d :=
  a.bounded.aim h (a.edges.trans (Nat.cast_le.mpr (card_le_card a.sub))) x

lemma Diagram.two_rows (h : Sample μ) (ne : x ≠ y) (hx : x ∉ W) (hy : y ∉ W)
    {i j : Fin n} (hi : i ∈ W) (hj : j ∈ W) :
    μ.mean (fun w => hit (aim G x) i w.val * hit (aim G y) j w.val) ≤ (rate n d)^2 := by
  let U : Finset (Fin n) := {x,i,j}
  have c : U.card < 4 := by
    unfold U
    have := card_insert_le x {i,j}
    have := card_insert_le i {j}
    have := card_singleton j
    omega
  have y0 : y ∉ U := by
    simp [U,ne.symm,show y ≠ i by rintro rfl;contradiction,
      show y ≠ j by rintro rfl;contradiction]
  have q := (a.aimG h x).probe (show ({x}:Finset (Fin n)) ⊆ U by simp [U])
    (show i ∈ U by simp [U])
  have f : Pair.Reads U (fun σ => col G (σ j)) := by
    intro σ τ e
    dsimp
    rw [e j (by simp [U])]
  have b := h.leaf c y0 q (fun _ => bit_pos _) f (fun σ => a.outG.into (σ j))
  have e (σ : Sym n) : hit (aim G y) j σ = bit (σ y ∈ col G (σ j)) := by
    simp only [hit,aim,row_iff,col_iff]
  simp only [e,pow_two]
  exact b.trans (mul_le_mul_of_nonneg_left ((a.aimG h x).hi h
    (by rintro v; rw [mem_singleton.mp v] at hi;contradiction)) (rate_nn h.tall d))

lemma Diagram.cross (h : Sample μ) (ne : x ≠ y) (hx : x ∉ W) (hy : y ∉ W) :
    μ.mean (fun w => tally (aim G x) W w.val * tally (aim G y) W w.val) ≤
      ((1+3*δ n)*expected W d)^2 := by
  rw [tally_linear μ _ _ (tally (aim G y) W),←rate_total,mul_pow,
    sq (W.card:ℝ),mul_assoc,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  simp only [tally,mul_sum]
  rw [μ.linear_sum W (fun j w => hit (aim G x) i w.val * hit (aim G y) j w.val),
    ←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ hj => a.two_rows h ne hx hy hi hj

end Diameter250.Initial
