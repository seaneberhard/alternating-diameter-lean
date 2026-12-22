import Reduction.ReadSupport
import Reduction.ReadCommon
import Reduction.ReadConjugates
import Reduction.Compression

/-! Section 6. The first crossing of the fixed-point threshold.
The common fixed set gives the lower bound, while additional returns
cost at most twice the number of factors in expectation. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Nest Paths Blocks
variable {n k t : ℕ} {q r : ℝ} {S : Finset (A n)} {g : A n}

set_option maxHeartbeats 800000

/-- The stopping rule in units q = n^(1/1000). -/
theorem first_reduction_time (sz : Size n q) {f : ℝ}
    (lo : q^990 ≤ f) (hi : 4*f ≤ 3*(n:ℝ)) :
    ∃ t : ℕ, t ≤ ⌈log (n:ℝ)⌉₊ ∧ (t:ℝ) ≤ q ∧
      IsLeast {i : ℕ | (f / n)^i ≤ (q^11)⁻¹} t ∧
      q^979 < (n:ℝ)*(f/n)^t ∧ (n:ℝ)*(f/n)^t ≤ q^989 := by
  have hq := sz.pos
  have hn := sz.large.pos
  have hf := (pow_pos hq 990).trans_le lo
  let p := f / n
  let L := ⌈log (n:ℝ)⌉₊
  have hp : 0 < p := div_pos hf hn
  have hp' : p ≤ 3/4 := (div_le_iff₀ hn).mpr (by linarith only [hi])
  have crossed : p^L ≤ (q^11)⁻¹ := by
    refine (pow_le_pow_left₀ hp.le hp' L).trans ?_
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow, Real.log_inv, Real.log_pow]
    have a := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)) (Nat.cast_nonneg (α:=ℝ) L)
    have b : Real.log (n:ℝ) ≤ (L:ℝ) := Nat.le_ceil _
    push_cast
    linarith only [a,b,sz.root,sz.large.plus]
  have existsTime : ∃ i : ℕ, p^i ≤ (q^11)⁻¹ := ⟨L,crossed⟩
  let t := Nat.find existsTime
  have et : p^t ≤ (q^11)⁻¹ := Nat.find_spec existsTime
  have lt : t ≤ L := Nat.find_min' existsTime crossed
  have tl : L ≤ start n := Nat.ceil_mono
    (le_self_pow₀ (show 1 ≤ log (n:ℝ) by linarith only [sz.large.L])
      (by decide : (4:ℕ) ≠ 0))
  have tp : 0 < t := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,pow_zero] at et
    linarith only [et,sz.tiny (by decide : 0 < 11)]
  have prev : (q^11)⁻¹ < p^(t-1) :=
    lt_of_not_ge (Nat.find_min existsTime (show t-1 < t by omega))
  refine ⟨t,lt,(Nat.cast_le.mpr (lt.trans tl)).trans sz.levels,
    ⟨et,by intro i h; exact Nat.find_min' existsTime h⟩,?_,?_⟩
  · change q^979 < (n:ℝ)*p^t
    calc
      q^979 = (q^11)⁻¹ * q^990 := by
        rw [show q^990 = q^11 * q^979 by rw [← pow_add],
          inv_mul_cancel_left₀ (pow_pos hq 11).ne']
      _ ≤ (q^11)⁻¹ * f := mul_le_mul_of_nonneg_left lo (by positivity)
      _ < p^(t-1) * f := mul_lt_mul_of_pos_right prev hf
      _ = (n:ℝ)*p^t := by
        have ep : (n:ℝ)*p = f := mul_div_cancel₀ _ hn.ne'
        rw [← ep, ← mul_assoc, mul_comm (p^(t-1)) (n:ℝ), mul_assoc, ← pow_succ,
          Nat.sub_add_cancel tp]
  · refine (mul_le_mul_of_nonneg_left et hn.le).trans_eq ?_
    rw [← sz.total,show q^1000 = q^989 * q^11 by rw [← pow_add],
      mul_inv_cancel_right₀ (pow_pos hq 11).ne']

private theorem common_fixes_product (Y : Tape n t) {x : Fin n} (hx : x ∈ common Y) :
    tapeProduct Y x = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let Z : Tape n t := fun i => Y i.succ
    have hz : x ∈ common Z := common_mem.mpr fun i => common_mem.mp hx i.succ
    change Y 0 (tapeProduct Z x) = x
    rw [ih Z hz]
    exact common_mem.mp hx 0

/-- The product on a tape of conjugates is an actual alternating word. -/
theorem conjugate_product_word (hr : 0 ≤ r) (hg : g ∈ ball S r)
    (v : Fin t → A n) (hv : ∀ i, v i ∈ ball S r) :
    ∃ h ∈ ball S (3*(t:ℝ)*r), h.val = tapeProduct (produce (Blocks.colour g) v) := by
  induction t with
  | zero => exact ⟨1,one_ball _ _,rfl⟩
  | succ t ih =>
    let w : Fin t → A n := fun i => v i.succ
    obtain ⟨h,hh,e⟩ := ih w (fun i => hv i.succ)
    refine ⟨Blocks.back (v 0) g * h,?_,?_⟩
    · refine ball_mono ?_ (mem_ball_mul (by positivity) (by positivity)
        (Blocks.back_length hr hr (hv 0) hg) hh)
      rw [Nat.cast_succ]
      exact le_of_eq (by ring)
    change (Blocks.back (v 0) g).val * h.val =
      (Blocks.back (v 0) g).val * tapeProduct (produce (Blocks.colour g) w)
    rw [e]

private theorem fixed_split (Y : Tape n t) (e : g.val = tapeProduct Y) :
    ((fixed g).card:ℝ) =
      ((univ.filter fun x => extraFixed x Y).card:ℝ) + (common Y).card := by
  have sub : common Y ⊆ fixed g := by
    intro x hx
    rw [mem_fixed,e]
    exact common_fixes_product Y hx
  have eq : (univ.filter fun x => extraFixed x Y) = fixed g \ common Y := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      have h : extraFixed x Y := (Finset.mem_filter.mp hx).2
      exact Finset.mem_sdiff.mpr ⟨mem_fixed.mpr (by rw [e]; exact h.1),h.2⟩
    · intro hx
      obtain ⟨hf,hc⟩ := Finset.mem_sdiff.mp hx
      have ok : extraFixed x Y := ⟨by rw [← e]; exact mem_fixed.mp hf,hc⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,ok⟩
  rw [eq,← Nat.cast_add,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]

/-- Each factor is the conjugate v⁻¹gv, so the inverses of the sampled
words serve as the conjugators in the forward convention. -/
theorem reduced_word (sz : Size n q) (hr : 0 ≤ r) (level : Level S r k)
    (hk : 2 ≤ k) (hg : g ∈ ball S r) (lo : q^990 ≤ ((fixed g).card:ℝ))
    (hi : 4*((fixed g).card:ℝ) ≤ 3*(n:ℝ)) :
    ∃ t : ℕ, t ≤ ⌈log (n:ℝ)⌉₊ ∧
      IsLeast {i : ℕ | (((fixed g).card:ℝ)/n)^i ≤ (q^11)⁻¹} t ∧
      ∃ h ∈ ball S (3*(t:ℝ)*r),
        q^970 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  obtain ⟨t,ht,hq,first,lower,upper⟩ := first_reduction_time sz lo hi
  obtain ⟨kn,μ,mix⟩ := level
  let M := (n:ℝ)*(((fixed g).card:ℝ)/n)^t
  let ν := tapes μ (Blocks.colour g) t
  let extraCount (Y : Tape n t) := ((univ.filter fun x => extraFixed x Y).card:ℝ)
  have concentration : ν.prob
      (fun Y => M/20 ≤ |((common Y).card:ℝ)-M|) ≤ (q^10)⁻¹ :=
    common_concentration (g:=g) sz (sz.exact_kernel mix kn hk) hq
      ((pow_le_pow_right₀ sz.one (by decide : 12 ≤ 979)).trans lower.le)
  have returns : ν.prob (fun Y => 8*q ≤ extraCount Y) ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*q from mul_pos (by norm_num) sz.pos)
    have mark : 8*q * ν.prob (fun Y => 8*q ≤ extraCount Y) ≤ ν.mean extraCount :=
      ν.markov (fun _ _ => Nat.cast_nonneg _) (fun _ _ h => h)
    exact mark.trans ((extraFixed_of_mix sz mix kn hk g t).trans (by linarith only [hq]))
  obtain ⟨Y,hy,hm,he⟩ := ν.avoid_two concentration returns
    (by linarith only [sz.tiny (by decide : 0 < 10)])
  obtain ⟨v,hv,e⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hy
  obtain ⟨h,hh,prod⟩ := conjugate_product_word hr hg v (pool_mem.mp hv)
  have split : ((fixed h).card:ℝ) = extraCount Y + (common Y).card :=
    fixed_split Y (prod.trans (congrArg tapeProduct e))
  have pos : 0 ≤ extraCount Y := Nat.cast_nonneg _
  have hM : q^979 < M := lower
  have hU : M ≤ q^989 := upper
  obtain ⟨cl,cu⟩ := abs_lt.mp (lt_of_not_ge hm)
  refine ⟨t,ht,first,h,hh,?_,?_⟩
  · linarith only [cl,hM,split,pos,sz.step (by decide : 970 < 979),pow_pos sz.pos 970]
  · have hsmall : q ≤ q^989 := le_self_pow₀ sz.one (by decide)
    linarith only [cu,hU,split,lt_of_not_ge he,hsmall,sz.pos,sz.step (by decide : 989 < 990)]

/-- Reading notation, including the least t and the cost in the original ball. -/
theorem reduced_at_threshold (sz : Size n q) (hr : 0 ≤ r)
    (level : Level S r (start n)) (hg : g ∈ ball S r)
    (lo : (n:ℝ)^(99/100:ℝ) ≤ ((fixed g).card:ℝ))
    (hi : 4*((fixed g).card:ℝ) ≤ 3*(n:ℝ)) :
    ∃ t : ℕ, t ≤ ⌈log (n:ℝ)⌉₊ ∧
      IsLeast {i : ℕ | (((fixed g).card:ℝ)/n)^i ≤ (n:ℝ)^(-(11/1000:ℝ))} t ∧
      ∃ h ∈ ball S (3*(t:ℝ)*r),
        (n:ℝ)^(97/100:ℝ) ≤ ((fixed h).card:ℝ) ∧
        ((fixed h).card:ℝ) ≤ (n:ℝ)^(99/100:ℝ) := by
  have target : (n:ℝ)^(-(11/1000:ℝ)) = (q^11)⁻¹ := by
    rw [rpow_neg sz.large.pos.le,← sz.total,← rpow_natCast_mul sz.pos.le]
    norm_num
  have floorEq : (n:ℝ)^(97/100:ℝ) = q^970 := by
    rw [← sz.total,← rpow_natCast_mul sz.pos.le]
    norm_num
  rw [sz.cap] at lo
  simp only [target,floorEq,sz.cap]
  exact reduced_word sz hr level (le_trans (by decide) sz.large.start_low) hg lo hi

/-- The opening of §6 with the established interface for subsequent orbit steps.
The only alternative is the small-support finish. -/
theorem middle_fixed (sz : Size n q) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Separated S r) :
    diam S ≤ (n:ℝ)^40*r ∨ ∃ h ∈ ball S ((n:ℝ)^8*r),
      q^970 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  unfold Separated at bad
  push Not at bad
  obtain ⟨g,hg,ne,lo⟩ := bad
  rw [sz.cap] at lo
  have r0 := zero_le_one.trans hr
  by_cases small : 4*(moved g).card ≤ n
  · left
    exact (Reading.small_support sz.large.size hS hr hg ne small).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ sz.large.one.le (by decide)) r0)
  have hi : 4*((fixed g).card:ℝ) ≤ 3*(n:ℝ) := by
    exact_mod_cast (show 4*(fixed g).card ≤ 3*n by have := fixed_count g; omega)
  obtain ⟨t,ht,_,h,hh,low,high⟩ := reduced_word sz r0 level
    (le_trans (by decide) sz.large.start_low) hg lo hi
  refine Or.inr ⟨h,ball_mono ?_ hh,low,high⟩
  apply mul_le_mul_of_nonneg_right _ r0
  have tl : t ≤ start n := ht.trans (Nat.ceil_mono
    (le_self_pow₀ (show 1 ≤ log (n:ℝ) by linarith only [sz.large.L])
      (by decide : (4:ℕ) ≠ 0)))
  have ct : 3*(t:ℝ) ≤ n := by
    exact_mod_cast (show 3*t ≤ n from (Nat.mul_le_mul_left _ tl).trans sz.large.spare)
  exact ct.trans (le_self_pow₀ sz.large.one.le (by decide))

end Babai.Alt.Reading
end
