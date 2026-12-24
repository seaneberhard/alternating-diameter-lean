import Improved.LinkedSets

/-!
# A fixed row distinguishes two sets

The first two moments of the difference only see the disjoint parts.
In the third-moment truncation we use the entire sets so that even
points in their intersection are allowed a row error.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

variable {Y : Sym n → Finset (Fin n)}

lemma cross (h : Sample μ (δ n) 3) (a : Target μ ∅ Y d) (dj : Disjoint U V)
    (eq : V.card = U.card) :
    μ.mean (fun w => tally Y U w.val * tally Y V w.val) ≤
      ((1+3*δ n)*expected U d)^2 := by
  have t {i j : Fin n} (hi : i ∈ U) (hj : j ∈ V) :
      μ.mean (fun w => hit Y i w.val * hit Y j w.val) ≤ (rate n d)^2 := by
    have c : j ∉ ({i} : Finset (Fin n)) :=
      fun e => disjoint_left.mp dj hi (mem_singleton.mp e ▸ hj)
    have z := a.cost h (empty_subset _) (by simp : ({i} : Finset (Fin n)).card < max 3 (min 4 3))
      c (a.probe (empty_subset _) (mem_singleton_self i)) (fun _ => bit_pos _)
    rw [pow_two]
    exact z.trans (mul_le_mul_of_nonneg_left (a.hi h (by simp)) (rate_nn h.tall d))
  rw [tally_linear μ _ _ (tally Y V),←rate_total,mul_pow,
    sq (U.card:ℝ),mul_assoc,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  simp only [tally,mul_sum]
  rw [μ.linear_sum V (fun j w => hit Y i w.val * hit Y j w.val),
    ←eq,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ hj => t hi hj

lemma apart_gap (h : Sample μ (δ n) 3) (a : Target μ ∅ Y d) (half : 100*d ≤ 51*n)
    (dj : Disjoint U V) (eq : V.card = U.card) (small : 20*U.card ≤ n)
    (top : expected U d ≤ Q) :
    1/2*expected U d ≤ μ.mean (fun w => (tally Y U w.val-tally Y V w.val)^2) := by
  have c := cross h a dj eq
  have e := tiny h.tall
  have z := expected_nn U d
  have k := (mul_le_mul_of_nonneg_left top e.1.le).trans (error_q h.tall)
  have m := mul_le_mul_of_nonneg_right k z
  have t := mul_le_mul_of_nonneg_left m e.1.le
  have l := mul_le_mul_of_nonneg_right e.2 z
  have v := a.second_lo h (by simp : ∀ i ∈ V, i ∉ (∅ : Finset (Fin n))) half (by rwa [eq])
  rw [show expected V d = expected U d by rw [expected,expected,eq]] at v
  have form (s t : ℝ) : 2*s*t = 2*(s*t) := by ring
  simp only [sub_sq,form,μ.mean_add,μ.mean_sub,μ.scale]
  linarith only [z,m,t,l,c,v,a.second_lo h (by simp) half small]

lemma tally_remove (Y : Sym n → Finset (Fin n)) (U V : Finset (Fin n)) (σ : Sym n) :
    tally Y U σ-tally Y V σ = tally Y (U \ V) σ-tally Y (V \ U) σ := by
  have q (S T : Finset (Fin n)) :
      tally Y (S \ T) σ + tally Y (S ∩ T) σ = tally Y S σ := by
    unfold tally
    rw [←sum_union (disjoint_left.mpr fun _ h e => (mem_sdiff.mp h).2 (mem_inter.mp e).2)]
    congr 1
    ext i
    simp
  have t := q V U
  rw [inter_comm] at t
  linarith only [t,q U V]

lemma full_gap (h : Sample μ (δ n) 3) (a : Target μ ∅ Y d) (half : 100*d ≤ 51*n)
    (eq : V.card = U.card) (b : Balanced U d) (sep : U.card ≤ 4*(U \ V).card) :
    1/8*expected U d ≤ μ.mean (fun w => (tally Y U w.val-tally Y V w.val)^2) := by
  have q := card_le_card (show U \ V ⊆ U from sdiff_subset)
  have ge : expected (U \ V) d ≤ expected U d :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) (by positivity)
  have lo : expected U d ≤ 4*expected (U \ V) d := by
    rw [expected,expected,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sep) (by positivity)
  have diff : (V \ U).card = (U \ V).card := by
    have e := card_sdiff_add_card_inter V U
    rw [inter_comm] at e
    have := card_sdiff_add_card_inter U V
    omega
  have m := apart_gap h a half
    (disjoint_left.mpr (fun _ i j => (mem_sdiff.mp i).2 (mem_sdiff.mp j).1) :
       Disjoint (U \ V) (V \ U)) diff (by have := b.small;omega) (ge.trans b.high)
  have e : (fun w : A n => (tally Y U w.val-tally Y V w.val)^2) =
      (fun w : A n => (tally Y (U \ V) w.val-tally Y (V \ U) w.val)^2) :=
    funext fun w => congrArg (· ^ 2) (tally_remove Y U V w.val)
  rw [e]
  linarith only [lo,m]

abbrev hits (D U : Finset (Fin n)) (σ : Sym n) := tally (fun _ => D) U σ

def wins (D E U V : Finset (Fin n)) (σ : Sym n) :=
  hits E V σ < hits D U σ ∨ hits E U σ < hits D V σ

lemma clip (sub : D ⊆ E) (U V : Finset (Fin n)) (σ : Sym n) (M : ℝ) (p : 0 ≤ M) :
    M*(hits D U σ-hits D V σ)^2 ≤
      hits D U σ^3+hits D V σ^3 + M^3*bit (wins D E U V σ) +
      M^2*((hits E U σ-hits D U σ)+(hits E V σ-hits D V σ)) := by
  have mono (W : Finset (Fin n)) : hits D W σ ≤ hits E W σ :=
    sum_le_sum fun _ _ => bit_mono (fun a => sub a)
  have c := mono U
  have d := mono V
  rcases le_total (hits D V σ) (hits D U σ) with b|b
  · have t := one_side (tally_nn ..) b d p (E:=wins D E U V σ) Or.inl
    linarith only [t,pow_nonneg (tally_nn (fun _ => D) V σ) 3,
      mul_nonneg (sq_nonneg M) (sub_nonneg.mpr c)]
  have t := one_side (tally_nn ..) b c p (E:=wins D E U V σ) Or.inr
  linarith only [t,pow_nonneg (tally_nn (fun _ => D) U σ) 3,
    mul_nonneg (sq_nonneg M) (sub_nonneg.mpr d)]

lemma recover {z e p : ℝ} (low : Q⁻¹ ≤ z) (u : e*Q^3 ≤ 1/10000)
    (w : Q^3*(1/8*z) ≤ 48*Q^2*z + (Q^3)^3*p + (Q^3)^2*(16*e*z)) : gain ≤ p := by
  have a := Q_pos
  have b := Q_large
  have v := (inv_le_iff_one_le_mul₀ a).mp low
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ Q^2*z from
    mul_nonneg (sq_nonneg Q) ((inv_pos.mpr a).le.trans low))
  have d := mul_le_mul_of_nonneg_right u
    (show 0 ≤ Q^3*z from mul_nonneg (pow_nonneg a.le _) ((inv_pos.mpr a).le.trans low))
  have r : (Q^3)^3*gain = Q := by
    unfold gain
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < (Q^3)^3 by positivity)
  rw [r]
  linarith only [w,c,d,mul_le_mul_of_nonneg_left v (sq_nonneg Q),
    mul_le_mul_of_nonneg_left b a.le,a]

lemma chance (h : Sample μ (δ n) 3) (a : Target μ ∅ (fun _ => D) d)
    (u : Target μ ∅ (fun _ => E) d) (sub : D ⊆ E) (half : 100*d ≤ 51*n)
    (eq : V.card = U.card) (b : Balanced U d) (sep : U.card ≤ 4*(U \ V).card) :
    gain ≤ μ.prob (fun w => wins D E U V w.val) := by
  have ev : expected V d = expected U d := by rw [expected,expected,eq]
  have bv : Balanced V d := ⟨by rw [eq];exact b.small,by rw [ev];exact b.low,by rw [ev];exact b.high⟩
  have p := pow_pos Q_pos 3
  have e := μ.mono fun w _ => clip sub U V w.val (Q^3) p.le
  rw [μ.scale,μ.mean_add,μ.mean_add,μ.mean_add,μ.scale,μ.scale,μ.mean_add,
    μ.mean_sub,μ.mean_sub] at e
  have c := (mul_le_mul_of_nonneg_left (full_gap h a half eq b sep) p.le).trans e
  apply recover b.low (error_Q h.tall (by decide))
  apply c.trans
  unfold hits Law.prob
  apply add_le_add
  · apply add_le_add_left
    have r := a.moment h (by simp) bv (by simp)
    rw [ev] at r
    linarith only [r,a.moment h (by simp) b (by simp)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have i (W : Finset (Fin n)) := a.mean_lo h (by simp : ∀ j ∈ W, j ∉ (∅ : Finset (Fin n)))
  have j (W : Finset (Fin n)) := u.mean_hi h (by simp : ∀ j ∈ W, j ∉ (∅ : Finset (Fin n)))
  have l := i V
  have r := j V
  rw [ev] at l r
  linarith only [l,r,i U,j U]

end Diameter250.Initial.Tri
