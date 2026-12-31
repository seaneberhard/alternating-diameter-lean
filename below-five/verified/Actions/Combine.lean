import Actions.Gain
import Actions.Restrict

/-!
# Joining local actions

A finite statement with the loss and the word length given explicitly.
At each step the next block can depend on the entire previously chosen
union. Its representatives need impose no conditions on future blocks.
-/
open Finset Equiv Real Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] [Fintype Ω]
    {f : G →* Perm Ω} {d : Gauge G} {P Z : Finset Ω}
    {n b r w N D m k t : ℕ} {R A : ℝ}

def Available (f : G →* Perm Ω) (d : Gauge G) (R : ℝ) (k b r w N : ℕ) (A : ℝ) :=
  ∀ P : Finset Ω, P.card < N → ∃ Z, Disjoint P Z ∧ Z.card = k ∧ Block f d R P Z b r w A

theorem collect (hn : Fintype.card Ω ≤ n) (hn' : 1 ≤ n) (hr : 0 ≤ R)
    (hw : 1 ≤ w) (hnn : 1 ≤ N) (D : ℕ) (offer : Available f d R k b r w N A)
    (hk : 0 < k) (j : ℕ) (le : j*k ≤ N) :
    ∃ P : Finset Ω, P.card = j*k ∧ j*net n b r w N D A ≤ total w D R (C f d P ∅) := by
  induction j with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    rw [Nat.cast_zero,zero_mul]
    exact total_nonneg hw hr D (fun _ _ => nonneg _ _ _)
  | succ j ih =>
    rw [Nat.succ_mul] at le ⊢
    obtain ⟨P,size,above⟩ := ih (by omega)
    obtain ⟨Z,sep,count,step⟩ := offer P (by omega)
    have eq : (P ∪ Z).card = j*k+k := by rw [card_union_of_disjoint sep,size,count]
    refine ⟨P ∪ Z,eq,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add above le_rfl).trans (gain hn hn' hr hw hnn (eq.le.trans le) D step)

theorem final_count (f : G →* Perm Ω) (d : Gauge G) (P : Finset Ω)
    (hw : 1 ≤ w) (hr : 0 ≤ R) (D : ℕ) :
    total w D R (C f d P ∅) ≤ D*C f d P ∅ (radius w R D) :=
  last_bound hw hr D (fun _ _ lo le => score_mono _ _ (jne _ _ _ _ (hr.trans lo)) (jsub le))

theorem large_count (hr : 0 ≤ R) (hp : 1 < P.card)
    (a : 9 * ceiling P.card ≤ 10*C f d P ∅ R) :
    P.card^(9*P.card) ≤ (count f (J f d R P ∅) P)^10 := by
  have hc := positive f P (jne f d P ∅ hr)
  have cp : 0 < (count f (J f d R P ∅) P:ℝ) := by exact_mod_cast hc
  have pp : 0 < (P.card:ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  have h : (P.card:ℝ)^(9*P.card) ≤ (count f (J f d R P ∅) P:ℝ)^10 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    unfold ceiling C score at a
    linarith only [a]
  exact_mod_cast h

structure Parameters (n k m b r w D t : ℕ) (R A : ℝ) : Prop where
  positive : 1 ≤ n
  radius0 : 0 ≤ R
  batches : 1 ≤ w
  block : 0 < k
  scales : 0 < D
  size : TwoReadings.Size t (m*k)
  balance : 9 * D * ceiling (m*k) ≤ 10 * m * net n b r w (m*k) D A

theorem join [Finite G] (hn : Fintype.card Ω ≤ n)
    (p : Parameters n k m b r w D t R A) (s : Available f d R k b r w (m*k) A) :
    ∃ x, d.dist x ≤ (TwoReadings.budget t (m*k):ℝ)*radius w R D ∧ 2^t ≤ orderOf x := by
  have nn := p.size.nontrivial
  obtain ⟨P,e,count⟩ := collect hn p.positive p.radius0 p.batches nn.le D s p.block m le_rfl
  have cost := count.trans (final_count f d P p.batches p.radius0 D)
  have bound : 9 * ceiling P.card ≤ 10*C f d P ∅ (radius w R D) := by
    rw [e]
    have dp : 0 < (D:ℝ) := by exact_mod_cast p.scales
    apply le_of_mul_le_mul_left _ dp
    linarith only [cost,p.balance]
  have pos := p.radius0.trans (first p.batches p.radius0 D)
  rw [← e]
  exact from_count f d P pos (by rw [e]; exact p.size)
    (large_count pos (by rw [e]; exact nn) bound)

#print axioms collect
#print axioms join
end JoinActions
end
