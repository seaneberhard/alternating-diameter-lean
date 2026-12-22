import Reduction.Conjugates

/-! Section 6. Independent conjugates and additional fixed letters. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading
open Classical Nest Paths Blocks
variable {n t k : ℕ} {B : Finset (A n)} {μ : Law B} {q : ℝ}

private def dropFirst (Y : Tape n (t+1)) : Tape n t := fun i => Y i.succ

/-- Split the independent tape at the factor which acts last. -/
private theorem splitTape (μ : Law B) (V : A n → Sym n)
    (P : Tape n (t+1) → Prop) :
    (tapes μ V (t+1)).prob P =
      (tapes μ V t).mean (fun Y => μ.prob (fun v => P (Fin.cons (V v) Y))) := by
  have cover (Z : Tape n (t+1))
      (h : Z ∈ @Finset.image _ _ (fun _ _ => Classical.propDecidable _) (produce V) (pool B (t+1))) :
      dropFirst Z ∈ @Finset.image _ _ (fun _ _ => Classical.propDecidable _) (produce V) (pool B t) := by
    obtain ⟨z,hz,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp h
    exact (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mpr ⟨fun i => z i.succ,
      pool_mem.mpr (fun i => pool_mem.mp hz i.succ),rfl⟩
  rw [(tapes μ V (t+1)).prob_cells dropFirst P cover, (tapes μ V t).weighted]
  refine sum_congr rfl fun Y _ => ?_
  let Q : Fin (t+1) → Sym n → Prop :=
    Fin.cons (fun w => P (Fin.cons w Y)) (fun i w => w = Y i)
  have eq (Z : Tape n (t+1)) :
      (dropFirst Z = Y ∧ P Z) ↔ ∀ i, Q i (Z i) := by
    have rebuild : Fin.cons (Z 0) (dropFirst Z) = Z := by
      funext i
      cases i using Fin.cases <;> simp [dropFirst]
    constructor
    · rintro ⟨rfl,h⟩ i
      cases i using Fin.cases
      · simpa only [Q,Fin.cons_zero,rebuild] using h
      · simp [Q,dropFirst]
    · intro h
      have h' : dropFirst Z = Y := by
        funext i
        simpa [Q,dropFirst] using h i.succ
      subst Y
      exact ⟨rfl,by simpa only [Q,Fin.cons_zero,rebuild] using h 0⟩
  have atom : (tapes μ V t).weight Y =
      (tapes μ V t).prob (fun Z => ∀ i, Z i = Y i) := by
    change (tapes μ V t).prob (fun Z => Z = Y) = _
    exact Law.prob_congr _ (fun _ _ => funext_iff)
  simp_rw [eq]
  rw [tapes_joint μ V Q, Fin.prod_univ_succ, atom,
    tapes_joint μ V (fun i w => w = Y i),mul_comm]
  simp only [Q,Fin.cons_zero,Fin.cons_succ]

/-- Ordered composition, with the factor indexed by zero acting last. -/
def tapeProduct : {t : ℕ} → Tape n t → Sym n
  | 0, _ => 1
  | _+1, Y => Y 0 * tapeProduct (dropFirst Y)

def extraFixed (x : Fin n) (Y : Tape n t) : Prop :=
  tapeProduct Y x = x ∧ x ∉ common Y

private theorem extraStep (sz : Size n q) (u : Kernel μ univ q) (g : A n)
    (x : Fin n) (Y : Tape n t) :
    μ.prob (fun v => extraFixed x (Fin.cons (Blocks.colour g v) Y)) ≤
      bit (extraFixed x Y) + 2/(n:ℝ) := by
  have act (v : A n) :
      tapeProduct (Fin.cons (Blocks.colour g v) Y) x = Blocks.colour g v (tapeProduct Y x) := by
    have tail : dropFirst (Fin.cons (Blocks.colour g v) Y) = Y := by
      funext i
      simp [dropFirst]
    rw [tapeProduct,tail,Fin.cons_zero,Equiv.Perm.mul_apply]
  by_cases h : tapeProduct Y x = x
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply μ.cap
    intro v _
    apply bit_mono
    rintro ⟨e,miss⟩
    refine ⟨h,fun hc => miss (common_mem.mpr ?_)⟩
    rw [act,h] at e
    intro i
    cases i using Fin.cases
    · simpa using e
    · rename_i j
      simpa using common_mem.mp hc j
  have b := u.other sz (mem_univ (tapeProduct Y x)) (mem_univ x) h g
  rw [card_univ,Fintype.card_fin] at b
  refine le_trans ?_ (le_add_of_nonneg_left (bit_pos _))
  refine le_trans ?_ b
  exact μ.prob_mono fun v _ e => (act v).symm.trans e.1

theorem extraFixed_prob (sz : Size n q) (u : Kernel μ univ q) (g : A n)
    (x : Fin n) (t : ℕ) :
    (tapes μ (Blocks.colour g) t).prob (extraFixed x) ≤ (t:ℝ)*(2/(n:ℝ)) := by
  induction t with
  | zero =>
    rw [Law.zero_prob _ (fun Y _ h => h.2 (common_mem.mpr (fun i => Fin.elim0 i)))]
    simp
  | succ t ih =>
    rw [splitTape]
    refine le_trans (Law.mono _ (fun Y _ => extraStep sz u g x Y)) ?_
    rw [Law.mean_add,Law.const,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left ih _

/-- The expected number of fixed letters outside the common fixed set
is at most twice the number of factors. -/
theorem extraFixed_mean (sz : Size n q) (u : Kernel μ univ q) (g : A n) (t : ℕ) :
    (tapes μ (Blocks.colour g) t).mean
      (fun Y => ((univ.filter fun x => extraFixed x Y).card : ℝ)) ≤ 2*(t:ℝ) := by
  rw [Law.mean_count _ univ (fun x Y => extraFixed x Y)]
  refine le_trans (sum_le_sum (fun x _ => extraFixed_prob sz u g x t)) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,
    mul_div_cancel₀ _ sz.large.pos.ne',mul_comm]

theorem extraFixed_of_mix (sz : Size n q)
    (h : μ.Mixes (Tuples n k) (precision n k)) (hk : k+2 ≤ n) (hk' : 2 ≤ k)
    (g : A n) (t : ℕ) :
    (tapes μ (Blocks.colour g) t).mean
      (fun Y => ((univ.filter fun x => extraFixed x Y).card : ℝ)) ≤ 2*(t:ℝ) :=
  extraFixed_mean sz (sz.exact_kernel h hk hk') g t

end Babai.Alt.Reading
end


