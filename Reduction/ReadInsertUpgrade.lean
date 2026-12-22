import Reduction.ReadInsertLower

/-! Propositions 11.2 and 11.3. The two half-prefix tests pay exactly
the list factor used before taking the million-fold product. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Insert

variable {n k p q j : ℕ} {S : Finset (A n)} {F : Finset (Fin n)} {r : ℝ}

/-- At the width of Proposition 9.4 the list estimate is an equality. -/
lemma exact_list_price (hn : 1 ≤ n) (f p q : ℕ) :
    ((n:ℝ)^(3*(1/10000000:ℝ)))^p * (((f:ℝ)/n)^p * (n:ℝ)^(-(3*(q:ℝ)/1000))) =
      (1/4:ℝ)^2*((f:ℝ)/(2*n))^p * listFactor n p q := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have split : (f:ℝ)/n = ((f:ℝ)/(2*n))*2 := by ring
  rw [split,mul_pow ((f:ℝ)/(2*n)),listFactor,sub_eq_add_neg,rpow_add np,
    rpow_mul_natCast np.le,show -(3*(q:ℝ)/1000) = -(3/1000*q) by ring]
  ring

/-- The two records concern the same word, so only one ball size
occurs in the denominator of the reciprocal-fibre bound. -/
lemma pair_reciprocal (S : Finset (A n)) (r : ℝ) :
    exp (volume S r/4)^2 / (ball S r).card = exp (-(volume S r/2)) := by
  have bp := Vtlean.NonVN.card_pos S r
  have b : exp (volume S r) = ((ball S r).card:ℝ) := Real.exp_log bp
  rw [div_eq_iff bp.ne',← b,← exp_add,← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The same law acts on each balanced layer. Keep the exact factor
until the point where all the layers are put together. -/
theorem balanced (hn : 1 ≤ n) (hk : 400 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hr : 0 ≤ r) (many : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (f : Forecast (ball S r) F (exp (volume S r/4)) ((ball S r).card:ℝ)
      ((n:ℝ)^(3*(1/10000000:ℝ))))
    (sep : Separated S (36*r)) (hb : (ball S r).Nonempty)
    {μ : Law (ball S r)} (hm : μ.Mixes (Tuples n k) (precision n k))
    (kj : k < j) (jt : j ≤ 51*k/50) :
    OnLayer (μ.product (Law.uniform hb) (D := ball S (r+r))
      (fun _ hx _ hy => mem_ball_mul hr hr hx hy)) j (listFactor n (j-k/25) (k/25)) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have e : 4*(k:ℝ) ≤ (n:ℝ)^(47/100:ℝ) := by
    have h : 4 ≤ (k:ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
    refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k)).trans ?_
    rw [← sq]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) small 2).trans ?_
    rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
    exact rpow_le_rpow_of_exponent_le one (by norm_num)
  have big : 4*k ≤ n := by
    exact_mod_cast e.trans (rpow_le_self_of_one_le one (by norm_num))
  have enough : 4*k ≤ F.card := by exact_mod_cast e.trans many
  let q := k/25
  let i := (j-q)/2
  let l := (j-q)-i
  have arithmetic : j = i+l+q ∧ 2*i ≤ k ∧ 2*l ≤ k := by unfold l i q; omega
  obtain ⟨eq,hi,hl⟩ := arithmetic
  change OnLayer _ j (listFactor n (j-q) q)
  rw [eq,Nat.add_sub_cancel]
  exact Insert.random_layer hi hl (by omega) rfl small hr sep big enough many hb
    (fun _ hx _ hy => mem_ball_mul hr hr hx hy) hm f (by positivity) (exp_pos _).le
    (pair_reciprocal S r).le (exact_list_price hn F.card (i+l) q).le

/-- The entire step in Proposition 11.3 costs two million times the
original radius, including the two factors in each copy. -/
theorem upgrade (hk : 400 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hr : 0 ≤ r) (many : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (f : Forecast (ball S r) F (exp (volume S r/4)) ((ball S r).card:ℝ)
      ((n:ℝ)^(3*(1/10000000:ℝ))))
    (sep : Separated S (36*r)) (base : Level S r k) :
    Level S (2000000*r) (51*k/50) := by
  obtain ⟨kn,μ,hm⟩ := base
  have hb : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  refine power_from_layers (by omega) hk small hr μ (Law.uniform hb) hm ?_
  intro j kj jt
  exact balanced (by omega) hk small hr many f sep hb hm kj jt

#print axioms upgrade

end Babai.Alt.Reading.Insert
end
