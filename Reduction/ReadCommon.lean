import Reduction.Conjugates

/-! Section 6. Common fixed points of independent conjugates, both for
the initial product and for the three conjugates used in the orbit step. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Nest Paths Blocks
variable {n t k : ℕ} {B : Finset (A n)} {μ : Law B} {q : ℝ} {g : A n}

/-- As long as the accumulated error is small, independent repetitions
increase the upper relative error by at most twice the number of trials. -/
private lemma common_pow_upper {e : ℝ} (he : 0 ≤ e) (ht : (t:ℝ)*e ≤ 1/2) :
    (1+e)^t ≤ 1+2*(t:ℝ)*e := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ] at ht ⊢
    have prev : (t:ℝ)*e ≤ 1/2 := by linarith only [ht,he]
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih prev) (by positivity : 0 ≤ 1+e)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right prev he]

lemma common_pow (sz : Size n q) (ht : (t:ℝ) ≤ q) :
    1-(q^12)⁻¹ ≤ (1-(q^14)⁻¹)^t ∧ (1+(q^14)⁻¹)^t ≤ 1+(q^12)⁻¹ := by
  have hq := sz.pos
  have b : 2*(t:ℝ)*(q^14)⁻¹ ≤ (q^12)⁻¹ := by
    field_simp
    nlinarith only [ht,sz.big]
  have a : (t:ℝ)*(q^14)⁻¹ ≤ 1/2 := by linarith only [b,sz.small 12]
  constructor
  · rw [sub_eq_add_neg 1 ((q^14)⁻¹)]
    refine le_trans ?_ (one_add_mul_le_pow
      (show -2 ≤ -((q^14)⁻¹) by linarith only [sz.small 14]) t)
    linarith only [b, show 0 ≤ (q^12)⁻¹ by positivity]
  exact (common_pow_upper (by positivity) a).trans (by linarith only [b])

/-- The event is tested independently at all positions of the tape. -/
lemma common_iid (μ : Law B) (g : A n) (t : ℕ) (E : Sym n → Prop) :
    (tapes μ (Blocks.colour g) t).prob (fun Y => ∀ i, E (Y i)) =
      (μ.prob (fun v => E (Blocks.colour g v)))^t := by
  rw [tapes_joint μ (Blocks.colour g) (fun _ => E),prod_const,card_univ,Fintype.card_fin]

/-- The one-letter lower bound and the two-letter upper bound suffice.
Here q is n^(1/1000), leaving room for both logarithmically many trials
and the later application with a fixed number of trials. -/
theorem common_concentration (sz : Size n q) (u : Kernel μ univ q)
    (ht : (t:ℝ) ≤ q) (lo : q^12 ≤ (n:ℝ)*(((fixed g).card:ℝ)/n)^t) :
    (tapes μ (Blocks.colour g) t).prob (fun Y =>
      let M := (n:ℝ)*(((fixed g).card:ℝ)/n)^t
      M/20 ≤ |((common Y).card:ℝ)-M|) ≤ (q^10)⁻¹ := by
  let p := (fixed g).card/((univ : Finset (Fin n)).card:ℝ)
  let P (x : Fin n) (Y : Tape n t) := ∀ i, Y i x = x
  let ν := tapes μ (Blocks.colour g) t
  have hp : 0 ≤ p := by unfold p; positivity
  have hq := sz.pos
  obtain ⟨hlo,hhi⟩ := common_pow sz ht
  have a (x : Fin n) (hx : x ∈ univ) :
      (1-(q^12)⁻¹)*p^t ≤ ν.prob (P x) := by
    rw [show ν.prob (P x) = _ from common_iid μ g t (fun v => v x = x)]
    refine (mul_le_mul_of_nonneg_right hlo (pow_nonneg hp _)).trans ?_
    rw [←mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (sz.small _)) hp)
    exact (u.hits hx (subset_univ (fixed g))).trans
      (μ.prob_mono fun _ _ e => Many.turn_apply.mpr (mem_fixed.mp e))
  have b (x : Fin n) (hx : x ∈ univ) (y : Fin n) (hy : y ∈ univ) (xy : x ≠ y) :
      ν.prob (fun Y => P x Y ∧ P y Y) ≤ (1+(q^12)⁻¹)*(p^t)^2 := by
    refine (ν.prob_mono (Q:=fun Y => ∀ i, Y i x = x ∧ Y i y = y)
      (fun Y _ e i => ⟨e.1 i,e.2 i⟩)).trans ?_
    rw [show ν.prob _ = _ from common_iid μ g t (fun v => v x = x ∧ v y = y)]
    have c : μ.prob (fun v => Blocks.colour g v x = x ∧ Blocks.colour g v y = y) ≤
        (1+(q^14)⁻¹)*p^2 :=
      (μ.prob_mono (fun _ _ e => ⟨mem_fixed.mpr (Many.turn_apply.mp e.1),
        mem_fixed.mpr (Many.turn_apply.mp e.2)⟩)).trans (u.two hx hy xy (fixed g))
    apply (pow_le_pow_left₀ (μ.prob_nonneg _) c t).trans
    rw [mul_pow,←pow_mul,mul_comm (2:ℕ) t,pow_mul]
    exact mul_le_mul_of_nonneg_right hhi (by positivity)
  have hc : 1 ≤ (q^12)⁻¹*((univ : Finset (Fin n)).card*p^t) := by
    apply (one_le_inv_mul₀ (pow_pos hq _)).mpr
    simpa only [p,card_univ,Fintype.card_fin] using lo
  have bound := Law.concentrated (P:=P) (by positivity) (sz.small _)
    (by positivity) hc a b
  have rate : 1600*(q^12)⁻¹ ≤ (q^10)⁻¹ := by
    field_simp
    linarith only [sz.sliver (by decide : 0 < 2)]
  simpa only [ν,common,P,p,card_univ,Fintype.card_fin] using bound.trans rate

/-- In particular the hypothesis may be given directly by the opening law. -/
theorem common_of_mix (sz : Size n q)
    (h : μ.Mixes (Tuples n k) (precision n k)) (hk : k+2 ≤ n) (hk' : 2 ≤ k)
    (ht : (t:ℝ) ≤ q) (lo : q^12 ≤ (n:ℝ)*(((fixed g).card:ℝ)/n)^t) :
    (tapes μ (Blocks.colour g) t).prob (fun Y =>
      let M := (n:ℝ)*(((fixed g).card:ℝ)/n)^t
      M/20 ≤ |((common Y).card:ℝ)-M|) ≤ (q^10)⁻¹ :=
  common_concentration sz (sz.exact_kernel h hk hk') ht lo

/-- Three conjugates of a word fixing at least n^.97 letters have at
least n^.91/2 common fixed points except with probability n^(-.01). -/
theorem common_three (sz : Size n q) (u : Kernel μ univ q)
    (lo : q^970 ≤ ((fixed g).card:ℝ)) :
    (tapes μ (Blocks.colour g) 3).prob (fun Y =>
      ¬ q^910/2 ≤ ((common Y).card:ℝ)) ≤ (q^10)⁻¹ := by
  have hq := sz.pos
  have np := sz.large.pos
  have low : q^910 ≤ (n:ℝ)*(((fixed g).card:ℝ)/n)^3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right lo np.le) 3) np.le)
    rw [← sz.total]
    field_simp
    exact le_of_eq (by ring)
  have ht : ((3:ℕ):ℝ) ≤ q := by push_cast; linarith only [sz.big]
  have b := common_concentration sz u ht
    ((pow_le_pow_right₀ sz.one (by decide : 12 ≤ 910)).trans low)
  refine (Law.prob_mono _ ?_).trans b
  intro Y _ bad
  change _ ≤ |((common Y).card:ℝ)-_|
  apply le_trans _ (neg_le_abs _)
  linarith only [not_le.mp bad,low,pow_pos hq 910]

end Babai.Alt.Reading
end

