import Reduction.Prediction

/-! §9. A one-test probability bound retaining the exact denominator of the
ratio of cycle lengths. No exceptional set of guesses is removed. -/
noncomputable section

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Decoder
variable {n u d N : ℕ} {B : Finset (A n)} {W t : ℝ} {g : A n} {x z : Fin n}

lemma residue_product (d e : ℕ) (hd : 0 < d) : e * (d / d.gcd e) = d.lcm e := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left e hd)
  rw [Nat.gcd_mul_lcm, mul_left_comm, mul_comm (d.gcd e),
    Nat.div_mul_cancel (Nat.gcd_dvd_left d e), mul_comm]

/-- The exponent can range over any complete initial interval of length at
least the joint period. Each full block allows at most W hits per z-image.
The cost of the final incomplete block is a factor of at most two. -/
lemma orbit_alarm (hN : (range N).Nonempty) (hx : x ∈ colour g d) (z : Fin n)
    (hm : (period g x).lcm (period g z) ≤ N)
    (T : Fin n → Finset (Fin n)) (hT : ∀ y, ((T y).card:ℝ) ≤ W) :
    (Law.uniform hN).prob (success g x z T) ≤ 2 * W / (↑(d / d.gcd (period g z)) : ℝ) := by
  let e := period g z
  let b := d / d.gcd e
  let L := (period g x).lcm e
  have hd : 0 < d := by rw [← mem_colour.mp hx]; exact period_pos _ _
  have hb : 0 < (b:ℝ) := Nat.cast_pos.mpr
    (Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)) (Nat.gcd_pos_of_pos_left _ hd))
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans (hT z)
  have hL : (e:ℝ) * b = L := by
    rw [← Nat.cast_mul]
    exact congrArg Nat.cast ((residue_product d e hd).trans
      (congrArg (fun i => Nat.lcm i e) (mem_colour.mp hx).symm))
  have ha : ((↑(N/L):ℝ)+1)*L ≤ (N:ℝ)*2 := by
    rw [add_mul,one_mul,← Nat.cast_mul]
    have ht : N/L*L ≤ N := Nat.div_mul_le_self _ _
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr ht, Nat.cast_le (α:=ℝ) |>.mpr
      (show L ≤ N from hm)]
  change ((range N).card:ℝ)⁻¹ * (∑ j ∈ range N, bit (success g x z T j)) ≤ _
  rw [bit_sum _ (success g x z T),inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hN)),
    card_range,← mul_div_assoc,le_div_iff₀ hb]
  refine (mul_le_mul_of_nonneg_right (Decoder.block_count g x z N T hT) hb.le).trans ?_
  calc
    _ = ((↑(N/L):ℝ)+1) * ((e:ℝ)*b) * W := by
      change ((↑(N/L):ℝ)+1) * ((e:ℝ)*W) * b = _
      ring
    _ ≤ (N:ℝ) * (2 * W) := by
      rw [hL, ← mul_assoc (N:ℝ)]
      exact mul_le_mul_of_nonneg_right ha hW

lemma joint_period_le (g : A n) (x z : Fin n) :
    (period g x).lcm (period g z) ≤ n^2 :=
  (Nat.lcm_le_mul (period_pos g x) (period_pos g z)).trans
    (by rw [sq]; exact Nat.mul_le_mul (period_le _ _) (period_le _ _))

/-- One test in the existing decoder. It uses exponents in [0,n²). -/
lemma false_alarm {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}
    (h : Trained hb hf l W t) (hx : x ∈ colour g d) (z : Fin n) :
    (Law.uniform (can_draw hb hf u)).prob (fun v => allows g l v x z) ≤
      2 * W / (↑(d / d.gcd (period g z)) : ℝ) := by
  have hn : (range (n^2)).Nonempty := by
    obtain ⟨v,hv⟩ := can_draw hb hf u
    exact ⟨_,(mem_product.mp hv).2⟩
  rw [Law.prob,Law.uniform_pair (hb.product (pool_ready hf u)) hn]
  exact (Law.uniform _).cap _ _ fun v _ => orbit_alarm hn hx z (joint_period_le g x z)
    (fun y => l v.2 (outcome v) (v.1.val y)) (fun _ => h.1 _ _ _)

/-- The reading version uses exponents beginning with one. -/
lemma shifted_alarm (hN : (range N).Nonempty) (hx : x ∈ colour g d) (z : Fin n)
    (hm : n^2 ≤ N) (T : Fin n → Finset (Fin n)) (hT : ∀ y, ((T y).card:ℝ) ≤ W) :
    (Law.uniform hN).prob (fun j => success g x z T (j+1)) ≤
      2 * W / (↑(d / d.gcd (period g z)) : ℝ) := by
  have hx' : (g^1).val x ∈ colour g d :=
    mem_colour.mpr ((period_shift g x 1).trans (mem_colour.mp hx))
  have a := orbit_alarm hN hx' ((g^1).val z) ((joint_period_le _ _ _).trans hm) T hT
  rw [period_shift] at a
  simp only [success,pow_add]
  exact a

end Babai.Alt.Reading
end

