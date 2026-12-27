import SpeedMass
/-! The two-letter test with a variable agreement threshold. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster.Independent.SpeedProfile
open Classical

private lemma pair_space_count {n L : ℕ} (hn : Room n) (low : 4*log (n:ℝ) ≤ L) :
    (Fintype.card (Tuples n 2):ℝ) ≤ 2^L := by
  have card : (Fintype.card (Tuples n 2):ℝ) ≤ (n:ℝ)^2 := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n 2
  apply card.trans
  rw [← Real.log_le_log_iff (pow_pos hn.pos _) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith only [low, mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) L)]

variable {β : ℝ}

private lemma pair_radius {n L : ℕ} {W : ℝ} (hn : Room n) (hβ : 0 ≤ β)
    (lim : (L:ℝ) < 4*log (n:ℝ)+1)
    (total : W ≤ 2*(n:ℝ)^(2*β:ℝ)) :
    (4*(L:ℝ)+4)*(n:ℝ)^(1/1000:ℝ)*(2*W+2) ≤ (n:ℝ)^(2*β+2/1000:ℝ) := by
  have h : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have budget : 6*(4*(L:ℝ)+4) ≤ log (n:ℝ)^10 := by
    apply le_trans _ (pow_le_pow_right₀ h (by decide : 2 ≤ 10))
    linarith only [lim,hn.L,mul_le_mul_of_nonneg_right hn.L hn.plus.le]
  have mass : 2*W+2 ≤ 6*(n:ℝ)^(2*β:ℝ) := by
    linarith only [total, one_le_rpow hn.one.le (by positivity : (0:ℝ) ≤ 2*β)]
  calc
    _ ≤ (4*(L:ℝ)+4)*(n:ℝ)^(1/1000:ℝ)*(6*(n:ℝ)^(2*β:ℝ)) :=
      mul_le_mul_of_nonneg_left mass (by positivity)
    _ = (6*(4*(L:ℝ)+4))*(n:ℝ)^(1/1000+2*β:ℝ) := by
      rw [Real.rpow_add hn.pos]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right budget (Real.rpow_pos_of_pos hn.pos _).le).trans
      (hn.power (x:=1/1000+2*β) (y:=2*β+2/1000) (by linarith))


variable {n : ℕ} {S B : Finset (A n)}

def Few (β : ℝ) (B : Finset (A n)) : Prop :=
  (∑ a ∈ B, ∑ b ∈ B,
    (((univ : Finset (Tuples n 2)).filter fun x => a • x = b • x).card : ℝ)) ≤
    2*(n:ℝ)^(2*β:ℝ)*(B.card:ℝ)^2

theorem reach (hn : Room n) (hβ : 0 ≤ β) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hb : B.Nonempty) (sub : B ⊆ ball S ((n:ℝ)^(1/1000:ℝ))) (small : Few β B) :
    Reaches (ball S ((n:ℝ)^(2*β+2/1000:ℝ))) (Tuples n 2) := by
  let L := ⌈4*log (n:ℝ)⌉₊
  have p : 0 < 4*log (n:ℝ) := mul_pos (by norm_num) hn.plus
  have hl : 0 < L := Nat.ceil_pos.mpr p
  have size := pair_space_count (L:=L) hn (Nat.le_ceil _)
  have hr : 1 ≤ (n:ℝ)^(1/1000:ℝ) := one_le_rpow hn.one.le (by norm_num)
  obtain ⟨w,wn,hm,id⟩ := SpeedMass.collision_mass_nonneg (X:=Tuples n 2) S _ sub hb
  have total : (∑ x, w x) ≤ 2*(n:ℝ)^(2*β:ℝ) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hb) : 0 < (B.card:ℝ)))
    rw [id]
    exact small
  apply (packing (w:=w) gen hr hl size wn hm).mono
  exact ball_mono (pair_radius (L:=L) hn hβ (Nat.ceil_lt_add_one p.le) total)


private lemma sum_pair_cost {G : Type*} (B : Finset G) (f : G → G → ℝ) (H : ℝ)
    (hH : 0 ≤ H) (diag : ∀ a ∈ B, f a a ≤ (B.card:ℝ) * H)
    (off : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → f a b ≤ H) :
    (∑ a ∈ B, ∑ b ∈ B, f a b) ≤ 2*H*(B.card:ℝ)^2 := by
  have row (a : G) (ha : a ∈ B) : (∑ b ∈ B, f a b) ≤ 2*(B.card:ℝ)*H := by
    calc
      _ ≤ ∑ b ∈ B, (H + if a = b then (B.card:ℝ)*H else 0) := by
        apply sum_le_sum
        intro b hb
        by_cases h : a = b
        · subst b
          rw [ite_eq_left rfl]
          exact (diag a ha).trans (le_add_of_nonneg_left hH)
        rw [ite_eq_right h,add_zero]
        exact off a ha b hb h
      _ = _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left ha]
        ring
  calc
    _ ≤ ∑ _a ∈ B, 2*(B.card:ℝ)*H := sum_le_sum row
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring


private lemma off (hn : Room n) {a b : A n}
    (hf : ((fixed (b⁻¹*a)).card:ℝ) ≤ (n:ℝ)^(β:ℝ)) :
    (((Finset.univ : Finset (Tuples n 2)).filter (fun x => a • x = b • x)).card : ℝ) ≤
      (n:ℝ)^(2*β:ℝ) := by
  let F := fixed (b⁻¹*a)
  have count : ((Finset.univ : Finset (Tuples n 2)).filter
      (fun x => a • x = b • x)).card ≤ (F ×ˢ F).card := by
    refine Finset.card_le_card_of_injOn (fun x : Tuples n 2 => (x 0, x 1)) ?_ ?_
    · intro x hx
      have he := (Finset.mem_filter.mp hx).2
      have hit (i : Fin 2) : x i ∈ F := by
        have eq : a.val (x i) = b.val (x i) := congrArg (fun y : Tuples n 2 => y i) he
        exact mem_fixed.mpr (b.val.symm_apply_eq.mpr eq)
      exact Finset.mem_product.mpr ⟨hit 0, hit 1⟩
    intro x _ y _ e
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  rw [Finset.card_product] at count
  have bound : (F.card : ℝ) * F.card ≤ (n:ℝ)^(2*β:ℝ) := by
    apply (mul_le_mul hf hf (Nat.cast_nonneg F.card) (rpow_pos_of_pos hn.pos _).le).trans
    rw [← Real.rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith)
  exact le_trans (by exact_mod_cast count) bound


lemma many (hn : Room n) (size : (n:ℝ)^(2-2*β:ℝ) ≤ (B.card:ℝ))
    (sep : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      ((fixed (b⁻¹*a)).card:ℝ) ≤ (n:ℝ)^(β:ℝ)) :
    Few β B := by
  unfold Few
  refine sum_pair_cost B (fun a b =>
    (((univ : Finset (Tuples n 2)).filter (fun x => a • x = b • x)).card:ℝ))
    ((n:ℝ)^(2*β:ℝ)) (by positivity) ?_ ?_
  · intro a _
    refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
    rw [card_univ,tuple_card]
    have v : ((n.descFactorial 2:ℕ):ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast Nat.descFactorial_le_pow n 2
    apply v.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right size (by positivity))
    rw [← rpow_add hn.pos,show (2:ℝ)-2*β+2*β = 2 by ring,rpow_ofNat]
  exact fun a ha b hb ne => off hn (sep a ha b hb ne)

theorem five : ∀ᶠ n : ℕ in atTop, ∀ {S B : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    B.Nonempty → B ⊆ ball S ((n:ℝ)^(1/1000:ℝ)) → Few (97655/100000) B →
    (⌈(n:ℝ)^(866/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(20000/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room, SpeedTable.pair19551] with n hn finish
  intro S B gen hb sub small
  have p := reach hn (by norm_num : (0:ℝ) ≤ 97655/100000) gen hb sub small
  rw [show (2:ℝ)*(97655/100000)+2/1000 = 19551/10000 by norm_num] at p
  exact finish gen p

end Diameter250.Faster.Independent.SpeedProfile
end
