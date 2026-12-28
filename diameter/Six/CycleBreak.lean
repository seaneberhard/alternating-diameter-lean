import Six.CycleSplits

/-! Short noncommuting conjugates, paper.tex lines 238–242. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250
open Six.CycleTriangle Six.CycleSplits
namespace Six.CycleBreak
variable {n d : ℕ} {S : Finset (A n)} {x y : A n}

def R (n : ℕ) := (n:ℝ)^(1/1000:ℝ)
def K (n : ℕ) := ⌈17 * log (n:ℝ)⌉₊

lemma radius (hn : Room n) : 20*log (n:ℝ) ≤ R n ∧ R n ≤ n := by
  have low : 20*log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have h := (by linarith only [hn.long] : 20 ≤ log (n:ℝ)).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (9:ℕ) ≠ 0))
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h hn.plus.le
  exact ⟨low.trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))),
    rpow_le_self_of_one_le hn.one.le (by norm_num)⟩

lemma bound (hn : Room n) (sep : Tight S ((n:ℝ)^3))
    (hx : x ∈ ball S (20*n*log (n:ℝ))) (hy : y ∈ ball S (20*n*log (n:ℝ)))
    (ne : x*y ≠ y*x) : (n:ℝ)/2 ≤ (misses x y).card := by
  have np := hn.pos
  have lp := hn.plus
  let t := 20*(n:ℝ)*log (n:ℝ)
  have tp : 0 ≤ t := by unfold t; positivity
  have big : t+t+(t+t) ≤ (n:ℝ)^3 := by
    have h := (radius hn).1.trans (radius hn).2
    unfold t
    linarith only [mul_le_mul_of_nonneg_left h np.le,
      mul_le_mul_of_nonneg_left (by linarith only [hn.huge] : (4:ℝ) ≤ n) (sq_nonneg (n:ℝ))]
  let g := (y*x)⁻¹ * (x*y)
  have e : g ∈ ball S ((n:ℝ)^3) := ball_mono big (mem_ball_mul (by positivity) (by positivity)
    (mem_ball_inv (mem_ball_mul tp tp hy hx)) (mem_ball_mul tp tp hx hy))
  have lim := sep g e (fun h => ne (inv_mul_eq_one.mp h).symm)
  have cap := hn.power (x:=804/1000) (y:=1) (by norm_num)
  rw [rpow_one] at cap
  have two : 2 ≤ log (n:ℝ)^10 := (by linarith only [hn.long] : 2 ≤ log (n:ℝ)).trans
    (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10:ℕ) ≠ 0))
  have few := (mul_le_mul two lim.le (Nat.cast_nonneg _) (by positivity)).trans cap
  have eq : misses x y = (fixed g)ᶜ := by
    ext z
    rw [CycleTriangle.misses,mem_filter,mem_compl,mem_fixed]
    change (_ ∧ _) ↔ (y*x).val.symm ((x*y).val z) ≠ z
    rw [ne_eq,ne_eq,Equiv.symm_apply_eq,and_iff_right (mem_univ _)]
    rfl
  rw [eq,card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ (fixed g))]
  linarith only [few]

lemma total {X Y : ℕ → A n}
    (cross : ∀ i j, i < j → j < d → X i * Y j = Y j * X i)
    {M : ℝ} (lower : ∀ i < d, M ≤ (misses (X i) (Y i)).card) :
    (d:ℝ)*M ≤ 8*n*log (n:ℝ) := by
  have h := sum_le_sum (s:=range d) (fun i hi => lower i (mem_range.mp hi))
  rw [sum_const,nsmul_eq_mul,card_range] at h
  exact h.trans (triangular X Y cross)

lemma short (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (sep : Tight S ((n:ℝ)^3)) (hx : x ∈ ball S ((n:ℝ))) (hy : y ∈ ball S ((n:ℝ)))
    (nx : x ≠ 1) (ny : y ≠ 1) : ∃ g ∈ ball S (R n), x * signal y g ≠ signal y g * x := by
  obtain ⟨d,⟨g,hg,ng⟩,X,Y,cross,miss⟩ := shortest hn gen nx ny
  have np := hn.pos
  have low (i) (hi : i < d) : (1:ℝ) ≤ (misses (X i) (Y i)).card := by
    apply Nat.one_le_cast.mpr
    apply card_pos.mpr
    by_contra h
    apply (miss i hi).1
    apply Subtype.ext
    apply Equiv.ext
    intro z
    by_contra e
    exact h ⟨z,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have len := total cross low
  have sub : (d:ℝ)+(n:ℝ)+d ≤ 20*n*log (n:ℝ) := by
    linarith only [len,(radius hn).2,mul_le_mul_of_nonneg_left
      (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) np.le]
  have small (i) (hi : i < d) : (n:ℝ)/2 ≤ (misses (X i) (Y i)).card := by
    obtain ⟨hne,⟨a,ha,hx'⟩,⟨b,hb,hy'⟩⟩ := miss i hi
    have rp : 0 ≤ (n:ℝ) := by positivity
    refine bound hn sep ?_ ?_ hne
    · rw [hx']; exact ball_mono sub (CycleList.conj_mem rp (by positivity) hx ha)
    rw [hy']; exact ball_mono sub (CycleList.conj_mem rp (by positivity) hy hb)
  have len' : (d:ℝ) ≤ 16*log (n:ℝ) := by
    apply le_of_mul_le_mul_left _ np
    linarith only [total cross small]
  exact ⟨g,ball_mono (by linarith only [len',(radius hn).1,hn.plus]) hg,ng⟩

end Six.CycleBreak
end
