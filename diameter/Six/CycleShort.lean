import Six.CycleShortBudget
import Six.CycleConcentration

/-! Shorter power interval for training, paper.tex lines 3000–3171. -/
noncomputable section
open Real Finset Equiv Babai Babai.Alt Diameter250
open Six.CycleInterval Six.CycleStart Six.CycleProof Six.CycleConcentration
namespace Six.CycleShort
variable {n D : ℕ} {u : A n}

theorem interval (hn : Room n) (lo : (n:ℝ)^(55/100:ℝ) ≤ D) (_top : D ≤ n)
    (small : ∀ x, (period u x:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ))
    (fix : ∀ i : ℕ, 0 < i → i ≤ D → ((fixed (u^i)).card:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ)) :
    ∃ a b m : ℕ, 0 < a ∧ a ≤ D ∧ (fixed (u^a)).card=m ∧ n ≤ m^2 ∧
      (m:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ) ∧ 0 < b ∧ b ≤ D ∧
      (∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark ((u^b).val) p).card) ∧
      (∀ i, 0 < i → i ≤ D/b → (colour (u^b) i).card ≤ m) ∧
      Coverage (u^b) (D/b) m ∧ 9*n ≤ 10*(eligible (u^b) (window n m) (D/b)).card := by
  have dp : 1 ≤ D := Nat.one_le_cast.mp
    ((one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 55/100)).trans lo)
  obtain ⟨a,ha,top⟩ := exists_max_image (Icc 1 D) (fun i => (fixed (u^i)).card)
    ⟨1,mem_Icc.mpr ⟨le_rfl,dp⟩⟩
  obtain ⟨pa,da⟩ := mem_Icc.mp ha
  let m := (fixed (u^a)).card
  have mp : (m:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ) := fix _ pa da
  have hfix : CycleShortFilter.Limit u.val m D := by
    constructor
    · intro x
      exact Nat.cast_le.mp ((small x).trans
        ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans lo))
    intro i hi e
    rw [fixedLetters_eq]
    exact top i (mem_Icc.mpr ⟨hi,e⟩)
  have sq : n ≤ m^2 := by simpa using hfix.square
  obtain ⟨b,hb,_,_,span,mark,cls,cov⟩ :=
    CycleShortBudget.interval u.val (Fintype.card_fin n) (by have := hn.size; omega)
      (by linarith only [hn.long]) hfix lo mp
  have cov' : Coverage (u^b) (D/b) m := cov
  have span' : 1 ≤ (window n m:ℝ) := by
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := hn.size; by_contra! h; simp [show m=0 by omega] at sq; omega)
    have np := hn.pos
    have lp := hn.plus
    exact Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have db : b ≤ D := Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) span').trans
    (span.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans lo)))
  refine ⟨a,b,m,pa,da,rfl,sq,mp,hb,db,?_,cls,cov',?_⟩
  · simpa only [Subgroup.coe_pow] using mark
  exact_mod_cast (show 9*(n:ℝ) ≤ 10*(eligible (u^b) (window n m) (D/b)).card by
    linarith only [eligible_large hn cov',hn.pos])

end Six.CycleShort
end
