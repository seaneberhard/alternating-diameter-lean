import Ten.WalkPack
/-!
# Packing from simultaneous bounds on conjugation

We use only finite counts and a codegree estimate. 32 m² < N suffices
for m representatives with no involutory difference.
-/
open Finset
open scoped Classical
noncomputable section
namespace Ten.Walk
variable {G : Type*} [Group G] {r m N : ℕ}

lemma inv_eq_of_sq {u : G} (h : u ^ 2 = 1) : u⁻¹ = u :=
  inv_eq_of_mul_eq_one_right (by rwa [sq] at h)

lemma swap_sq {a b : G} (h : (a⁻¹*b)^2 = 1) : (b⁻¹*a)^2 = 1 := by
  rw [show b⁻¹*a = (a⁻¹*b)⁻¹ by group, inv_pow, h, inv_one]

lemma forced {a c b : G} (h : (a⁻¹*b)^2 = 1) (h' : (c⁻¹*b)^2 = 1) :
    b * (a⁻¹*c) * b⁻¹ = a * (a⁻¹*c)⁻¹ * a⁻¹ := by
  let x := a⁻¹*c
  let t := a⁻¹*b
  have ht : t⁻¹ = t := inv_eq_of_sq h
  have hu : (x⁻¹*t)⁻¹ = x⁻¹*t := by
    apply inv_eq_of_sq
    rw [show x⁻¹*t = c⁻¹*b by unfold x t; group]
    exact h'
  rw [mul_inv_rev, ht, inv_inv] at hu
  change b*x*b⁻¹ = a*x⁻¹*a⁻¹
  calc
    _ = a * (t*x) * t⁻¹ * a⁻¹ := by unfold t; group
    _ = _ := by rw [hu]; group

/-- An upper bound on the number of common neighbours summed over the
two centre variables. -/
theorem count_sq (f : Fin r → G)
    (cap : ∀ i j, f i ≠ f j → ∀ y,
       N * (univ.filter (fun k => f k * ((f i)⁻¹*f j) * (f k)⁻¹ = y)).card ≤ 2*r)
    (small : ∀ a, N * (univ.filter (fun i => f i = a)).card ≤ 2*r) :
    N * ∑ i, (nbr (fun j k => ((f j)⁻¹ * f k)^2 = 1) i).card ^ 2 ≤
      4 * Fintype.card (Fin r) ^ 3 := by
  let R := fun j k => ((f j)⁻¹ * f k)^2 = 1
  have symm (i j : Fin r) : R i j ↔ R j i := ⟨swap_sq,swap_sq⟩
  rw [moment R symm, Fintype.card_fin, mul_sum]
  have estimate (i j : Fin r) :
      N * (nbr R i ∩ nbr R j).card ≤ 2*r + if f j = f i then N*r else 0 := by
    split
    · have h := card_le_univ (nbr R i ∩ nbr R j)
      rw [Fintype.card_fin] at h
      exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _)
    · next h =>
      rw [add_zero]
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
        (cap i j (Ne.symm h) (f i * ((f i)⁻¹*f j)⁻¹ * (f i)⁻¹))
      intro k hk
      obtain ⟨a,b⟩ := mem_inter.mp hk
      exact mem_filter.mpr ⟨mem_univ _, forced (show R i k from mem_nbr.mp a) (show R j k from mem_nbr.mp b)⟩
  have row (i : Fin r) : N * ∑ j, (nbr R i ∩ nbr R j).card ≤ 4 * r^2 := by
    rw [mul_sum]
    apply (sum_le_sum fun j _ => estimate i j).trans
    rw [sum_add_distrib, ← sum_filter]
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right r (small (f i))]
  refine (sum_le_sum fun i _ => row i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

/-- A packing of actual group elements, from a finite list of samples. -/
theorem extract (f : Fin r → G) (hr : 0 < r) (large : 32*m^2 < N)
    (cap : ∀ i j, f i ≠ f j → ∀ y,
       N * (univ.filter (fun k => f k * ((f i)⁻¹*f j) * (f k)⁻¹ = y)).card ≤ 2*r)
    (small : ∀ a, N * (univ.filter (fun i => f i = a)).card ≤ 2*r) :
    ∃ S : Finset G, S.card = m ∧ (∀ x ∈ S, ∃ i, f i = x) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x⁻¹*y)^2 ≠ 1 := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let R := fun j k => ((f j)⁻¹ * f k)^2 = 1
  obtain ⟨I,hI,hu⟩ := sparse_pack R (by simp [R]) (fun _ _ => ⟨swap_sq,swap_sq⟩)
    (count_sq f cap small) large
  have inj : Set.InjOn f ↑I := by
    intro i hi j hj e
    by_contra h
    exact hu i hi j hj h (by simp [R,e])
  refine ⟨I.image f, (card_image_of_injOn inj).trans hI,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,e⟩ := mem_image.mp hx
    exact ⟨i,e⟩
  intro x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact hu i hi j hj (fun e => ne (congrArg f e))

end Ten.Walk
#print axioms Ten.Walk.extract

