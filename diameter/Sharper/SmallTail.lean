import SmallComponents

/-! Bound the complement of the union of large orbits. The singleton
contribution uses only independence and the one-point kernel bound. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.SmallTail
open Diameter250.XIII SmallPins
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n b d : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {q : ℝ} {g : A n}

theorem singleton_bound (t : Size n q) (u : Kernel μ univ q) (g : A n) (x : Fin n) :
    (μ.iid 3).prob (fun w => ∀ i, (w i).val x ∈ fixed g) ≤ (2 * density g)^3 := by
  have pt (y : Fin n) : μ.prob (fun v => v.val x = y) ≤ 2/(n:ℝ) := by
    have a := u.upper x (mem_univ _) y
    rw [card_univ,Fintype.card_fin] at a
    exact a.trans (div_le_div_of_nonneg_right (by linarith only [t.small 14]) t.large.pos.le)
  rw [μ.iid_prob (fun _ v => v.val x ∈ fixed g),prod_const,card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ (μ.prob_nonneg _) _ 3
  apply (μ.union_bound (fixed g) (fun y v => v.val x = y)
    (fun v _ h => ⟨_,h,rfl⟩) (fun y _ => pt y)).trans
  unfold density
  exact le_of_eq (by ring)

private theorem combine {r c : ℝ} (t : Size n q) (hc : c ≤ q) (hb : 20 ≤ b)
    (hr : 0 ≤ r) (hi : r * q^b ≤ 1) : c * r^4 + (2*r)^3 ≤ 9*r^3 := by
  have a : c ≤ q^b := hc.trans (le_self_pow₀ t.one (by omega))
  have h : c*r ≤ 1 := (mul_le_mul_of_nonneg_right a hr).trans (by rwa [mul_comm])
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hr 3)]

theorem one_letter (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (u : Kernel μ univ q) (lo : q^804 ≤ ((fixed g).card:ℝ))
    (hi : density g * q^b ≤ 1) (hb : 20 ≤ b) (hc : SmallPins.constant (10^8) ≤ q)
    (x : Fin n) : (μ.iid 3).prob (fun w => x ∈ (bigPart (tripleSet g w))ᶜ) ≤
      9 * density g ^ 3 := by
  apply le_trans _ (combine t hc hb (rho_bounds t lo).1 hi)
  apply le_trans _ (add_le_add (small_components t law lo x) (singleton_bound t u g x))
  apply (μ.iid 3).split_le
  intro w _ hw
  have le : (reach g x w).card ≤ 10^8 := by
    exact le_of_not_gt (fun h => (mem_compl.mp hw) (mem_filter.mpr ⟨mem_univ _,h⟩))
  by_cases large : 2 ≤ (reach g x w).card
  · exact Or.inl ⟨large,le⟩
  right
  intro i
  have self : x ∈ reach g x w := orb_self _ _
  have move : (back (w i) g).val x ∈ reach g x w := next_mem (i:=i) self rfl
  exact back_fixed.mp (mem_fixed.mpr (card_le_one.mp (show (reach g x w).card ≤ 1 by omega)
    _ move _ self))

private theorem price {r : ℝ} (t : Size n q) (hr : 0 ≤ r) (hi : r*q^b ≤ 1)
    (hd : d+12 ≤ 3*b) : (n:ℝ) * (9*r^3) ≤ (n:ℝ)/q^d * (q^11)⁻¹ := by
  have qp := t.pos
  have h9 : 9*q^d*q^11 ≤ (q^b)^3 := by
    calc
      _ ≤ q^1*q^d*q^11 := by
        gcongr
        rw [pow_one]
        linarith only [t.big]
      _ ≤ _ := by
        rw [← pow_add,← pow_add,← pow_mul]
        exact pow_le_pow_right₀ t.one (by omega)
  have hh : r^3 * (9*q^d*q^11) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left h9 (pow_nonneg hr 3)).trans
    simpa only [mul_pow,one_pow] using pow_le_pow_left₀ (mul_nonneg hr (pow_nonneg qp.le _)) hi 3
  rw [← div_eq_mul_inv,div_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh t.large.pos.le]

theorem bound (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (u : Kernel μ univ q) (lo : q^804 ≤ ((fixed g).card:ℝ))
    (hi : ((fixed g).card:ℝ)*q^b ≤ (n:ℝ)) (hb : 20 ≤ b) (hd : d+12 ≤ 3*b)
    (hc : SmallPins.constant (10^8) ≤ q) :
    (μ.iid 3).prob (fun w =>
      ¬ (((bigPart (univ.image fun i => back (w i) g))ᶜ.card:ℝ)*q^d ≤ (n:ℝ))) ≤
        (q^11)⁻¹ := by
  have r : density g * q^b ≤ 1 := by
    rw [density,div_mul_eq_mul_div,div_le_iff₀ t.large.pos,one_mul]
    exact hi
  let D := fun w => (bigPart (tripleSet g w))ᶜ
  have m : (μ.iid 3).mean (fun w => ((D w).card:ℝ)) ≤ (n:ℝ)*(9*density g^3) := by
    have e := (μ.iid 3).mean_count univ (fun x w => x ∈ D w)
    have eq (w) : univ.filter (fun x => x ∈ D w) = D w := by ext; simp
    simp_rw [eq] at e
    rw [e]
    apply (sum_le_sum (s:=univ) (fun x _ => one_letter t law u lo r hb hc x)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (div_pos t.large.pos (pow_pos t.pos d))
  apply le_trans _ (m.trans (price t (rho_bounds t lo).1 r hd))
  apply (μ.iid 3).markov (fun _ _ => Nat.cast_nonneg _)
  intro w _ hw
  exact (div_le_iff₀ (pow_pos t.pos d)).mpr (not_le.mp hw).le

private theorem eventually_large (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {q : ℝ}, Size n q → c ≤ q := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c^1000))] with n hn
  intro q t
  change c^1000 ≤ (n:ℝ) at hn
  rw [← t.total] at hn
  exact le_of_not_gt (fun e => hn.not_gt (pow_lt_pow_left₀ e t.pos.le (by decide)))

theorem eventually_constant :
    ∀ᶠ n : ℕ in atTop, ∀ {q : ℝ}, Size n q → SmallPins.constant (10^8) ≤ q :=
  eventually_large _

end Diameter250.Faster.Independent.SmallTail
end
