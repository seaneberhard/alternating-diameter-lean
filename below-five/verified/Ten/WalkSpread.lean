import Ten.WalkStep

/-!
# One short walk for a family of actions

We work with the transition operator on functions.  The probability of going
from x to y in k steps equals the value at x of the k-th iterate of the
indicator of y. This convention makes the local hypothesis on x transparent.
-/
open Finset
open scoped Classical
noncomputable section
namespace Ten.Walk
variable {M Ω : Type*} {d N K k m : ℕ}

/-- All vertices reachable in at most k steps belong to X. -/
def Safe (E : M → Equiv.Perm Ω) (m : ℕ) (b : ℕ → Fin K → M) (X : Set Ω) :
    ℕ → Ω → Prop
  | 0, x => x ∈ X
  | j+1, x => x ∈ X ∧ ∀ i < m, ∀ r,
      Safe E m b X j (E (b i r) x) ∧ Safe E m b X j ((E (b i r)).symm x)

/-- Transition probability from x to y in k steps, given recursively. -/
def atom (E : M → Equiv.Perm Ω) (m : ℕ) (b : ℕ → Fin K → M) (y : Ω) : ℕ → Ω → ℝ
  | 0, x => if x = y then 1 else 0
  | j+1, x => step E m b (atom E m b y j) x

variable {E : M → Equiv.Perm Ω} {b : ℕ → Fin K → M} {X : Set Ω}

theorem atom_pos (y : Ω) (j : ℕ) : ∀ x, 0 ≤ atom E m b y j x := by
  induction j with
  | zero => intro x; simp only [atom]; split <;> norm_num
  | succ j ih => exact positive ih

theorem atom_mass [Fintype Ω] (hm : 0 < m) (hK : 0 < K) (y : Ω) (j : ℕ) :
    ∑ x, atom E m b y j x = 1 := by
  induction j with
  | zero => simp [atom]
  | succ j ih => exact mass hm hK ih

theorem contraction_pos (hd : 0 < d) : (0:ℝ) ≤ 1-1/(24*d) := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [sub_nonneg, div_le_iff₀ (by positivity : (0:ℝ) < 24*d)]
  linarith

theorem exp_bound (hd : 0 < d) (hN : 0 < N)
    (hk : 24*(d:ℝ)*Real.log N ≤ k) :
    (1-1/(24*(d:ℝ)))^k ≤ 1/(N:ℝ) := by
  calc
    _ ≤ (Real.exp (-(1/(24*(d:ℝ)))))^k := by
      apply pow_le_pow_left₀ (contraction_pos hd)
      linarith [Real.add_one_le_exp (-(1/(24*(d:ℝ))))]
    _ = Real.exp ((k:ℝ) * -(1/(24*(d:ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-Real.log N) := by
      rw [Real.exp_le_exp, mul_neg, neg_le_neg_iff, ← mul_div_assoc, mul_one]
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 24*d)]
      linarith
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

theorem decay [Fintype Ω] (hd : 0 < d) (hm : 0 < m) (hmd : m ≤ 2*d+1)
    (hK : 0 < K) (hN : 0 < N)
    (he : ∀ x ∈ X, ∀ C : Finset Ω, C.card ≤ N →
      K ≤ 4 * ∑ i ∈ range m, away E (b i) x C)
    (y : Ω) (j : ℕ) :
    ∀ x, Safe E m b X j x → atom E m b y j x ≤ 1/N + (1-1/(24*(d:ℝ)))^j := by
  induction j with
  | zero =>
    intro x _
    simp only [atom, pow_zero]
    split
    · exact le_add_of_nonneg_left (by positivity)
    · positivity
  | succ j ih =>
    intro x hx
    rw [Safe] at hx
    rw [atom, pow_succ']
    exact point_step hd hm hmd hK hN (atom_pos _ _) (atom_mass hm hK _ _) x (he x hx.1)
      (pow_nonneg (contraction_pos hd) _) fun i hi r =>
        ⟨ih _ (hx.2 i hi r).1, ih _ (hx.2 i hi r).2⟩

/-- Uniform cardinality of each orbit gives simultaneous arrays of moves. -/
theorem arrays [Fintype M] (h : ∀ x : X, K ≤ (univ.image (fun a => E a x.val)).card) :
    ∃ a : X → Fin K → M, ∀ x : X, Function.Injective fun i => E (a x i) x.val := by
  have rows (x : X) : ∃ a : Fin K → M, Function.Injective fun i => E (a i) x.val := by
    let S := univ.image (fun a => E a x.val)
    have hk : Fintype.card (Fin K) ≤ Fintype.card S := by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact h x
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
    have choose_one (i : Fin K) : ∃ a : M, E a x.val = (e i).val := by
      obtain ⟨a,_,ha⟩ := mem_image.mp (e i).property
      exact ⟨a,ha⟩
    choose a ha using choose_one
    refine ⟨a, fun i j hij => e.injective (Subtype.ext ?_)⟩
    exact (ha i).symm.trans (hij.trans (ha j))
  choose a ha using rows
  exact ⟨a,ha⟩

/-- Every orbit is large, and the triangular depth is at most d.
One symmetric random walk spreads every eligible point. -/
theorem simultaneous [Fintype M] [Fintype Ω] (E : M → Equiv.Perm Ω)
    (X : Set Ω) [Nonempty X] (hd : 0 < d) (hN : 0 < N)
    (tri : Triangular (fun (x : X) a => E a x.val) d)
    (horb : ∀ x : X, 2*N^d < (univ.image (fun a => E a x.val)).card) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2*d+1 ∧ ∃ b : ℕ → Fin (2*N^d+1) → M,
      (∀ x ∈ X, ∀ C : Finset Ω, C.card ≤ N →
        2*N^d+1 ≤ 4 * ∑ i ∈ range m, away E (b i) x C) ∧
      ∀ k : ℕ, 24*(d:ℝ)*Real.log N ≤ k →
        ∀ x, Safe E m b X k x → ∀ y, atom E m b y k x ≤ 2/N := by
  obtain ⟨a,ha⟩ := arrays (K := 2*N^d+1) (E := E) (X := X) horb
  obtain ⟨m,hm,hmd,w,hw⟩ := escape _ a tri ha (Nat.lt_succ_self (2*N^d)) hN
  let b := fun i => a (w i)
  have he : ∀ x ∈ X, ∀ C : Finset Ω, C.card ≤ N →
      2*N^d+1 ≤ 4 * ∑ i ∈ range m, away E (b i) x C :=
    fun x hx => hw ⟨x,hx⟩
  refine ⟨m,hm,hmd,b,he,?_⟩
  intro k hk x hx y
  apply (decay hd hm hmd (Nat.succ_pos _) hN he y k x hx).trans
  have hu := exp_bound hd hN hk
  exact (add_le_add_right hu _).trans_eq (by ring)

end Ten.Walk

#print axioms Ten.Walk.simultaneous

