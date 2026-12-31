import Improved.Target

/-!
# The two-hit lower bound

When two edges share their source, the second hit has at most one lost
choice. The row deficit is paid in expectation before taking the second hit.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {budget : ℕ}
variable {B : Finset (A n)} {μ : Babai.Law B}
variable {Y : Sym n → Finset (Fin n)} {U : Finset (Fin n)} {i j l : Fin n}

lemma hit_sq (Y : Sym n → Finset (Fin n)) (i : Fin n) (σ : Sym n) :
    hit Y i σ * hit Y i σ = hit Y i σ := by
  unfold hit bit
  split <;> simp

lemma Target.deficit (a : Target μ T Y d) (h : Sample μ (δ n) budget) (hi : i ∉ T) :
    μ.mean (fun w => ((d:ℝ)-(Y w.val).card)*hit Y i w.val) ≤
      8*δ n*d*((d:ℝ)/n) := by
  have b := a.cost h (Subset.refl _) (by have := a.small;omega) hi
    (F:=fun σ => (d:ℝ)-(Y σ).card)
    (fun σ τ e => by dsimp; rw [a.reads σ τ e])
    (fun σ => sub_nonneg.mpr (Nat.cast_le.mpr (a.upper σ)))
  rw [μ.mean_sub,μ.const] at b
  apply b.trans
  apply (mul_le_mul_of_nonneg_left (show (d:ℝ)-μ.mean (fun w => ((Y w.val).card:ℝ)) ≤
    4*δ n*d by linarith only [a.large]) (rate_nn h.tall d)).trans
  have c : rate n d ≤ 2*((d:ℝ)/n) :=
    mul_le_mul_of_nonneg_right (by linarith only [(tiny h.tall).2]) (by positivity)
  have z := (tiny h.tall).1
  linarith only [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 4*δ n*d)]

lemma Target.two_raw (a : Target μ T Y d) (h : Sample μ (δ n) budget) (hi : i ∉ T) (hj : j ∉ T)
    (ne : j ≠ i) :
    (1-δ n)*μ.mean (fun w => (((Y w.val).card:ℝ)-1)*hit Y i w.val) ≤
      (n:ℝ)*μ.mean (fun w => hit Y i w.val*hit Y j w.val) := by
  let D (σ : Sym n) (l : Fin n) := hit Y i σ * bit (l ∈ Y σ)
  have r : Pair.Reads (insert i T) D := by
    intro σ τ e
    unfold D
    rw [a.probe (subset_insert i T) (mem_insert_self i T) _ _ e,
      a.reads σ τ (fun k hk => e k (mem_insert_of_mem hk))]
  have u := h.sum_lower (by have := a.small; have := card_insert_le i T;omega)
    (by simp [ne,hj] : j ∉ insert i T) r (fun _ _ => mul_nonneg (bit_pos _) (bit_pos _))
  have e (σ : Sym n) :
      ∑ l ∈ (insert i T)ᶜ, D σ (σ l) = (((Y σ).card:ℝ)-1)*hit Y i σ := by
    change ∑ l ∈ (insert i T)ᶜ, hit Y i σ*hit Y l σ = _
    have w : (insert i T)ᶜ = Tᶜ.erase i := by ext; simp
    have z := sum_erase_add _ (fun l => hit Y l σ) (mem_compl.mpr hi)
    rw [a.free_sum σ] at z
    rw [w,←mul_sum,eq_sub_of_add_eq z,mul_sub,hit_sq]
    ring
  simp only [e] at u
  exact u

lemma Target.two_lo (a : Target μ T Y d) (h : Sample μ (δ n) budget) (hi : i ∉ T) (hj : j ∉ T)
    (ne : j ≠ i) :
    (1-20*δ n)*((d:ℝ)/n)^2 - 2*((d:ℝ)/n)/n ≤
      μ.mean (fun w => hit Y i w.val*hit Y j w.val) := by
  let p := (d:ℝ)/n
  have nn : 0 ≤ p := by unfold p; positivity
  have e := tiny h.tall
  have b := a.two_raw h hi hj ne
  have eq (σ : Sym n) : (((Y σ).card:ℝ)-1)*hit Y i σ =
      (d:ℝ)*hit Y i σ - ((d:ℝ)-(Y σ).card)*hit Y i σ - hit Y i σ := by ring
  simp only [eq,μ.mean_sub,μ.scale] at b
  have z : (d:ℝ)*μ.mean (fun w => hit Y i w.val) -
      μ.mean (fun w => ((d:ℝ)-(Y w.val).card)*hit Y i w.val) -
      μ.mean (fun w => hit Y i w.val) ≥ (1-13*δ n)*d*p - (1+3*δ n)*p := by
    unfold p
    have r := a.hi h hi
    unfold rate at r
    linarith only [r,a.deficit h hi,mul_le_mul_of_nonneg_left (a.lo h hi)
      (Nat.cast_nonneg (α:=ℝ) d)]
  apply le_of_mul_le_mul_left _ h.tall.pos
  apply le_trans _ ((mul_le_mul_of_nonneg_left z
    (show 0 ≤ 1-δ n by linarith only [e.2])).trans b)
  have w : (n:ℝ)*((1-20*δ n)*p^2 - 2*p/n) = (1-20*δ n)*d*p - 2*p := by
    have nz := h.tall.pos
    unfold p
    field_simp
  rw [w]
  have b₀ : 0 ≤ (d:ℝ)*p := by positivity
  linarith only [mul_nonneg e.1.le b₀,mul_nonneg (sq_nonneg (δ n)) b₀,
    mul_nonneg (sq_nonneg (δ n)) nn,mul_le_mul_of_nonneg_right e.2 nn,nn]

end Diameter250.Initial
