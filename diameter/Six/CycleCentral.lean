import Six.CycleBreak

/-! A bounded sequence of conjugates separating short words,
paper.tex lines 240–244. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250
open Six.CycleBreak
namespace Six.CycleCentral
variable {n : ℕ} {S : Finset (A n)} {x : A n}
def cap (n : ℕ) := (n:ℝ)^(21/10000:ℝ)

lemma cap_bound (hn : Room n) : 2*R n ≤ 2*cap n ∧ 2*cap n ≤ n := by
  have a : 2 ≤ log (n:ℝ)^10 := (by linarith only [hn.long] : 2 ≤ log (n:ℝ)).trans
    (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10:ℕ) ≠ 0))
  have b := hn.power (x:=21/10000) (y:=1) (by norm_num)
  rw [rpow_one] at b
  exact ⟨mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    (by norm_num), (mul_le_mul_of_nonneg_right a (show 0 ≤ cap n by unfold cap; positivity)).trans b⟩

lemma central (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (sep : Tight S ((n:ℝ)^3)) (hx : x ∈ ball S (n:ℝ)) (nx : x ≠ 1) :
    ∃ f : ℕ → A n, (∀ i < K n, f i ∈ ball S (R n)) ∧
      ∀ y ∈ ball S (2*R n), (∀ i < K n, signal x (f i)*y = y*signal x (f i)) → y=1 := by
  classical
  by_contra! bad
  have rp : 0 ≤ R n := by unfold R; positivity
  have lp := hn.plus
  have np := hn.pos
  have sub := (cap_bound hn).1.trans (cap_bound hn).2
  have run (l : ℕ) (le : l ≤ K n) : ∃ f Y : ℕ → A n, (∀ i, f i ∈ ball S (R n)) ∧
      (∀ i < l, Y i ∈ ball S (2*R n) ∧ signal x (f i)*Y i ≠ Y i*signal x (f i)) ∧
      ∀ i j, i < j → j < l → signal x (f i)*Y j = Y j*signal x (f i) := by
    induction l with
    | zero => exact ⟨fun _ => 1,fun _ => 1,fun _ => one_ball _ _,
        fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ l ih =>
      obtain ⟨f,Y,hf,hY,cross⟩ := ih (by omega)
      · obtain ⟨y,hy,e,ne⟩ := bad f (fun i _ => hf i)
        obtain ⟨g,hg,nc⟩ := short hn gen sep (ball_mono sub hy) hx ne nx
        refine ⟨Function.update f l g,Function.update Y l y,?_,?_,?_⟩
        · intro i
          by_cases m : i=l
          · subst i; simpa using hg
          simpa [m] using hf i
        · intro i hi
          rcases eq_or_ne i l with rfl|h
          · simpa using And.intro hy nc.symm
          simpa [h] using hY i (by omega)
        intro i j ij jl
        have il : i ≠ l := by omega
        rcases eq_or_ne j l with rfl|h
        · simpa [il] using e i (by omega)
        simpa [il,h] using cross i j ij (by omega)
  obtain ⟨f,Y,hf,hY,cross⟩ := run (K n) le_rfl
  have lim (i) (hi : i < K n) :
      (n:ℝ)/2 ≤ (CycleTriangle.misses (signal x (f i)) (Y i)).card := by
    have e := hY i hi
    refine bound hn sep ?_ ?_ e.2
    · refine ball_mono ?_ (CycleList.conj_mem np.le rp hx (hf i))
      linarith only [sub,np,mul_le_mul_of_nonneg_left hn.L np.le]
    exact ball_mono (by linarith only [sub,np,mul_le_mul_of_nonneg_left hn.L np.le]) e.1
  have cost := total (X:=fun i => signal x (f i)) (Y:=Y) (d:=K n) cross lim
  have high : 17*log (n:ℝ) ≤ (K n:ℝ) := Nat.le_ceil _
  linarith only [cost,mul_le_mul_of_nonneg_right high np.le,mul_pos np lp,np]

end Six.CycleCentral
end
