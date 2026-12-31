import Actions.Zones

/-!
# Logarithmic counts

All logarithms in the argument are of positive integers. We compare
at the level of natural numbers before passing to logarithms.
-/
open Finset Equiv Real Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] [Fintype Ω] {f : G →* Perm Ω} {d : Gauge G}
    {P A B : Finset Ω} {R T : ℝ} {U V Y : Set G}

theorem nonneg (f : G →* Perm Ω) (A : Finset Ω) (U : Set G) :
    0 ≤ score f U A := by
  by_cases h : count f U A=0
  · simp [score,h]
  exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem score_mono (f : G →* Perm Ω) (A : Finset Ω) (a : U.Nonempty) (sub : U ⊆ V) :
    score f U A ≤ score f V A :=
  log_le_log (by exact_mod_cast positive f A a) (by exact_mod_cast monotone f A sub)

theorem cap {n k : ℕ} (a : U.Nonempty)
    (h : count f U A ≤ n^k) : score f U A ≤ k*log (n:ℝ) := by
  have z : score f U A ≤ log ((n:ℝ)^k) :=
    log_le_log (by exact_mod_cast positive f A a) (by exact_mod_cast h)
  rwa [log_pow] at z

theorem ambient {n : ℕ} (a : U.Nonempty)
    (high : Fintype.card Ω ≤ n) : score f U A ≤ A.card * log (n:ℝ) :=
  cap a ((occupation f A U).trans (Nat.pow_le_pow_left high _))

theorem limited {n : ℕ} (a : U.Nonempty) (low : 1 ≤ n)
    (high : P.card ≤ n) (kept : ∀ x ∈ U, Keeps f x P) :
    score f U P ≤ n * log (n:ℝ) :=
  cap a ((restricted (A:=P) (P:=P) fun x hx z hz => (kept x hx z).mpr hz).trans
    ((Nat.pow_le_pow_left high _).trans (Nat.pow_le_pow_right low high)))

theorem add_lower (a : U.Nonempty) (b : V.Nonempty)
    (prod : ∀ x ∈ U, ∀ y ∈ V, x*y ∈ Y)
    (fix : ∀ y ∈ V, Fixes f y A) (B : Finset Ω) :
    score f U A + score f V B ≤ score f Y (A ∪ B) := by
  have p : 0 < (count f U A:ℝ) := by exact_mod_cast positive f A a
  have q : 0 < (count f V B:ℝ) := by exact_mod_cast positive f B b
  unfold score
  rw [← log_mul p.ne' q.ne']
  exact log_le_log (mul_pos p q) (by exact_mod_cast lower prod fix B)

theorem add_upper (a : U.Nonempty) (b : V.Nonempty)
    (diff : ∀ x ∈ U, ∀ y ∈ U, Fixes f (x⁻¹*y) A → x⁻¹*y ∈ V) (B : Finset Ω) :
    score f U (A ∪ B) ≤ score f U A + score f V B := by
  have p : 0 < (count f U A:ℝ) := by exact_mod_cast positive f A a
  have q : 0 < (count f V B:ℝ) := by exact_mod_cast positive f B b
  unfold score
  rw [← log_mul p.ne' q.ne']
  exact log_le_log (by exact_mod_cast positive f (A ∪ B) a) (by exact_mod_cast upper diff B)

omit [Fintype Ω] in
theorem jne (f : G →* Perm Ω) (d : Gauge G) (P A : Finset Ω) (h : 0 ≤ R) :
    (J f d R P A).Nonempty := ⟨_,jin f d P A h⟩

omit [Fintype Ω] in
theorem hne (f : G →* Perm Ω) (d : Gauge G) (P A : Finset Ω) (h : 0 ≤ R) :
    (H f d R P A).Nonempty := ⟨_,hin f d P A h⟩

theorem empty (f : G →* Perm Ω) (a : U.Nonempty) : score f U ∅ = 0 := by
  have eq := le_antisymm (empty_bound f U) (positive f ∅ a)
  simp [score,eq]

#print axioms add_lower
#print axioms add_upper
end JoinActions
end
