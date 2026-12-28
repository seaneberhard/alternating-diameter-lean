import Six.CycleCentral

/-! Each nonidentity short element has many short conjugates,
paper.tex lines 240–244. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250
open Six.CycleBreak Six.CycleCentral
namespace Six.CycleLarge
variable {n : ℕ} {S : Finset (A n)} {x : A n}

def copies (S : Finset (A n)) (x : A n) :=
  (ball S (2*R n)).image (signal x)

lemma encode (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (sep : Tight S ((n:ℝ)^3)) (hx : x ∈ ball S (n:ℝ)) (nx : x ≠ 1) :
    (ball S (R n)).card ≤ (copies S x).card ^ K n := by
  obtain ⟨f,hf,cent⟩ := central hn gen sep hx nx
  have rp : 0 ≤ R n := by unfold R; positivity
  let F (a : ↥(ball S (R n))) (i : Fin (K n)) : ↥(copies S x) :=
    ⟨signal x (a.val*f i),mem_image_of_mem _ (show a.val*f i ∈ ball S (2*R n) by
      rw [two_mul]; exact mem_ball_mul rp rp a.property (hf _ i.isLt))⟩
  have inj : Function.Injective F := by
    intro a b e
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    refine cent _ (by rw [two_mul]; exact mem_ball_mul rp rp (mem_ball_inv a.property) b.property) ?_
    intro i hi
    have eq : signal x (a.val*f i) = signal x (b.val*f i) :=
      congrArg Subtype.val (congrFun e ⟨i,hi⟩)
    have u := congrArg (fun z => a.val⁻¹*z*b.val) eq
    simp only [signal,mul_inv_rev,mul_assoc,inv_mul_cancel,inv_mul_cancel_left,mul_one] at u ⊢
    exact u
  simpa using Fintype.card_le_of_injective F inj

lemma input (hn : Room n) (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S (R n)) :
    (n^10)^(K n) ≤ (ball S (R n)).card := by
  have np := hn.pos
  have lp := hn.plus
  have kp : (K n:ℝ) ≤ 18*log (n:ℝ) :=
    by unfold K; linarith only [hn.L,Nat.ceil_lt_add_one (show 0 ≤ 17*log (n:ℝ) by positivity)]
  have speed : 180 ≤ log (n:ℝ)^(9/10:ℝ) := by
    apply le_trans (b:=((10:ℝ)^60)^(9/10:ℝ))
    · rw [←rpow_natCast_mul (by norm_num)]
      norm_num
    exact rpow_le_rpow (by norm_num) hn.long (by norm_num)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow,←log_le_log_iff (by positivity) (Vtlean.NonVN.card_pos _ _),
    log_pow,log_pow]
  push_cast
  refine le_trans ?_ rich
  have e := mul_le_mul_of_nonneg_right speed (sq_nonneg (log (n:ℝ)))
  rw [←Real.rpow_add_natCast lp.ne',show (9:ℝ)/10 + ↑(2:ℕ) = 29/10 by norm_num] at e
  linarith only [e,mul_le_mul_of_nonneg_right kp lp.le]

lemma many (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (sep : Tight S ((n:ℝ)^3)) (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S (R n))
    (hx : x ∈ ball S (n:ℝ)) (nx : x ≠ 1) :
    n^10 ≤ (copies S x).card := by
  have k : 0 < K n := Nat.ceil_pos.mpr (by have := hn.plus; positivity)
  by_contra! h
  exact (Nat.pow_lt_pow_left h k.ne').not_ge ((input hn rich).trans (encode hn gen sep hx nx))

end Six.CycleLarge
end
