import Ten.WalkSquare
/-!
# Short products whose pairwise differences have nonidentity square

The hypotheses are the local triangular depth bound, a lower bound for
the number of conjugates, and elementary length axioms. The construction
uses the same distribution for all elements in a smaller ball.
-/
open Finset
open scoped Classical
noncomputable section
namespace Ten.Walk
variable {G : Type*} [Group G] {d N k m B R : ℕ}

structure Cost (G : Type*) [Group G] where
  len : G → ℕ
  unit : len 1 = 0
  symm (a : G) : len a⁻¹ = len a
  mul (a b : G) : len (a*b) ≤ len a + len b

variable (L : Cost G) (A X : Set G)

theorem word_bound (ha : ∀ a ∈ A, L.len a ≤ R) (k : ℕ) {g : G}
    (h : Word A k g) : L.len g ≤ k * R := by
  induction k generalizing g with
  | zero =>
    rw [Word] at h
    simp [h,L.unit]
  | succ k ih =>
    rw [Word] at h
    obtain ⟨u,v,hu,hv,rfl⟩ := h
    have z : L.len v ≤ R := by
      rcases hv with hv|hv
      · exact ha _ hv
      · simpa [L.symm] using ha _ hv
    rw [Nat.succ_mul]
    exact (L.mul _ _).trans (Nat.add_le_add (ih hu) z)

theorem inside {K : ℕ} (b : ℕ → Fin K → A)
    (ha : ∀ a ∈ A, L.len a ≤ R) (hX : ∀ x, x ≠ 1 → L.len x ≤ B → x ∈ X)
    (k : ℕ) (x : G) (hne : x ≠ 1) (hx : L.len x + 2*(k*R) ≤ B) :
    Safe (conj A) m b X k x := by
  induction k generalizing x with
  | zero =>
    rw [Safe]
    exact hX x hne (by omega)
  | succ k ih =>
    rw [Safe]
    refine ⟨hX x hne (by omega),?_⟩
    intro i hi j
    have move (a : G) (h : L.len a ≤ R) :
        Safe (conj A) m b X k (a*x*a⁻¹) := by
      apply ih
      · intro e
        exact hne (by calc
          x = a⁻¹ * (a*x*a⁻¹) * a := by group
          _ = 1 := by rw [e]; group)
      · have u := L.mul (a*x) a⁻¹
        rw [L.symm] at u
        have v := L.mul a x
        rw [Nat.succ_mul k R] at hx
        omega
    have w := ha _ (b i j).property
    have winv : L.len (b i j).val⁻¹ ≤ R := (L.symm _).trans_le w
    constructor
    · exact move _ winv
    · simpa [conj, MulAut.conj_apply] using move _ w

theorem family [Fintype G] [Fintype A] [Nonempty X]
    (ha : ∀ a ∈ A, L.len a ≤ R) (hX : ∀ x, x ≠ 1 → L.len x ≤ B → x ∈ X)
    (hd : 0 < d) (hN : 0 < N)
    (tri : Triangular (fun (x : X) a => conj A a x.val) d)
    (horb : ∀ x : X, 2*N^d < (univ.image (fun a => conj A a x.val)).card)
    (hk : 24*(d:ℝ)*Real.log N ≤ k) :
    ∃ r : ℕ, 0 < r ∧ ∃ f : Fin r → G,
      (∀ i, Word A k (f i) ∧ L.len (f i) ≤ k*R) ∧
      ∀ x, x ≠ 1 → L.len x + 2*(k*R) ≤ B → ∀ y,
        N * (univ.filter (fun i => f i * x * (f i)⁻¹ = y)).card ≤ 2*r := by
  obtain ⟨u,hu,_,b,_,hp⟩ := simultaneous (conj A) X hd hN tri horb
  obtain ⟨r,hr,f,hf,h⟩ := realize A hu (Nat.succ_pos _) b k
  refine ⟨r,hr,f,fun i => ⟨hf i,word_bound L A ha _ (hf i)⟩,?_⟩
  intro x ne hx y
  have he := h x y
  rw [sum_boole] at he
  have hq := hp k hk x (inside L A X b ha hX k x ne hx) y
  have z := he.trans_le (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < N),mul_comm _ (N:ℝ),mul_comm _ (2:ℝ)] at z
  exact_mod_cast z

/-- A large short packing for a finite group. The element z witnesses
one admissible conjugation action, for bounding single-atom masses. -/
theorem packing [Fintype G] [Fintype A] [Nonempty X]
    (ha : ∀ a ∈ A, L.len a ≤ R) (hX : ∀ x, x ≠ 1 → L.len x ≤ B → x ∈ X)
    (hd : 0 < d) (hN : 0 < N)
    (tri : Triangular (fun (x : X) a => conj A a x.val) d)
    (horb : ∀ x : X, 2*N^d < (univ.image (fun a => conj A a x.val)).card)
    (hk : 24*(d:ℝ)*Real.log N ≤ k) (hb : 4*(k*R) ≤ B)
    (hz : ∃ z, z ≠ 1 ∧ L.len z + 2*(k*R) ≤ B) (large : 32*m^2 < N) :
    ∃ S : Finset G, S.card = m ∧ (∀ x ∈ S, Word A k x ∧ L.len x ≤ k*R) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x⁻¹*y)^2 ≠ 1 := by
  obtain ⟨r,hr,f,hf,hu⟩ := family L A X ha hX hd hN tri horb hk
  obtain ⟨z,ne,hz⟩ := hz
  have small (a : G) : N * (univ.filter (fun i => f i = a)).card ≤ 2*r := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hu z ne hz (a*z*a⁻¹))
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]⟩
  have cap (i j : Fin r) (neq : f i ≠ f j) := by
    have hne : (f i)⁻¹ * f j ≠ 1 := fun e => neq (inv_mul_eq_one.mp e)
    have eq := L.mul (f i)⁻¹ (f j)
    rw [L.symm] at eq
    have a := (hf i).2
    have b := (hf j).2
    exact hu _ hne (by omega)
  obtain ⟨S,hS,hf',sep⟩ := extract f hr large cap small
  refine ⟨S,hS,?_,sep⟩
  intro x hx
  obtain ⟨i,rfl⟩ := hf' x hx
  exact hf i

end Ten.Walk
#print axioms Ten.Walk.family
#print axioms Ten.Walk.packing

