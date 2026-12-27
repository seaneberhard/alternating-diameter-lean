import Five
import BallSizes

/-!
A support exit for words moving at most a quarter of the letters. The
concentration estimate in Improved.Hits is used on the complement of the
support. This lets us impose a crossing of a moved edge without conditioning
on a prescribed image. Even at twice the grid radius the resulting
commutator qualifies for the one-fifth exit in Five.
-/

noncomputable section
open Real Vtlean.NonVN Babai.Alt Equiv Equiv.Perm Finset
namespace Diameter250.Faster.Independent.Quarter

variable {n : ℕ} {S : Finset (A n)} {r s : ℝ} {w u : A n} {x y : Fin n}

private lemma cheap_pair (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    Level S (180*(n:ℝ)^3 * log (n:ℝ)^2) 2 := by
  have lp : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have p := hn.pos
  have rep : (repetitions n 2:ℝ) ≤ 45*log (n:ℝ) := by
    have a : (repetitions n 2:ℝ) < 22*(↑(2:ℕ):ℝ)*log (n:ℝ)+1 :=
      Nat.ceil_lt_add_one (by positivity)
    push_cast at a
    linarith only [lp,a]
  have ord : 2*log (Fintype.card (A n):ℝ)+2 ≤ 4*n*log (n:ℝ) := by
    linarith only [order_log n,one_le_mul_of_one_le_of_one_le hn.one.le lp]
  have law := law_of_transport (by have := hn.size; omega)
    (by positivity) (fixed_transport gen 2)
  apply law.radius
  unfold Babai.mixRadius
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ (n:ℝ)^2))
    (Nat.cast_nonneg (repetitions n 2))).trans
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  exact le_of_eq (by ring)

private lemma count_split (F : Finset (Fin n)) (u : A n) :
    (F ∩ F.map u.val.toEmbedding).card + (hits F Fᶜ 1 u).card = F.card := by
  have e : F ∩ F.map u.val.toEmbedding = (hits F F 1 u).map u.val.toEmbedding := by
    ext z
    rw [mem_inter, mem_map_equiv, mem_map_equiv]
    unfold hits
    constructor
    · rintro ⟨hz,hi⟩
      apply Finset.mem_filter.mpr
      refine ⟨hi, ?_⟩
      change u.val (u.val.symm z) ∈ F
      rwa [Equiv.apply_symm_apply]
    · intro hz
      obtain ⟨hi,hz'⟩ := Finset.mem_filter.mp hz
      change u.val (u.val.symm z) ∈ F at hz'
      rw [Equiv.apply_symm_apply] at hz'
      exact ⟨hz',hi⟩
  rw [e, card_map]
  simpa only [hits, mem_compl] using
    (card_filter_add_card_filter_not (s:=F) (fun z => u.val ((1 : Perm (Fin n)) z) ∈ F))

private lemma complement_mean (hn : Room n) {F : Finset (Fin n)}
    (low : n < 5*F.card) (high : 4*F.card ≤ n) :
    1000000000 ≤ (F.card:ℝ)*Fᶜ.card/n ∧
    3/4*(F.card:ℝ) ≤ (F.card:ℝ)*Fᶜ.card/n := by
  have cc := card_add_card_compl F
  rw [Fintype.card_fin] at cc
  have big : 3*(n:ℝ) ≤ 4*(Fᶜ.card:ℝ) := by exact_mod_cast (show 3*n ≤ 4*Fᶜ.card by omega)
  have mass : (n:ℝ) < 5*(F.card:ℝ) := by exact_mod_cast low
  have keep : 3/4*(F.card:ℝ) ≤ (F.card:ℝ)*Fᶜ.card/n := by
    apply (le_div_iff₀ hn.pos).mpr
    linarith only [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α:=ℝ) F.card)]
  exact ⟨by linarith only [keep,mass,hn.huge], keep⟩

private lemma choose_crossing (hn : Room n) (law : Level S s 2)
    {F : Finset (Fin n)} (low : n < 5*F.card) (high : 4*F.card ≤ n) (hxy : x ≠ y) :
    ∃ u ∈ ball S s, u.val x ∈ F ∧ u.val y ∉ F ∧
      15*(F ∩ F.map u.val.toEmbedding).card ≤ n := by
  obtain ⟨hk, μ, hm⟩ := law
  have hs := spread_of_mix hm hk
  have he : 0 ≤ precision n 2 := by unfold precision; positivity
  have he' : precision n 2 ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ hn.pos (le_self_pow₀ hn.one.le (by decide))
  have small := precision_small (by have := hn.size; omega : 100 ≤ n) (by decide : 1 ≤ 2)
  have lower : 19/100 ≤ μ.prob (fun u => u.val x ∈ F) := by
    apply le_trans _ (hs.hits_lower (by decide) x F)
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hn.pos]
    have mass : (n:ℝ) < 5*(F.card:ℝ) := by exact_mod_cast low
    linarith only [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) F.card),
      mass,hn.pos]
  have upper : μ.prob (fun u => u.val x ∈ F ∧ u.val y ∈ F) ≤ 1/10 := by
    apply (hs.two_upper le_rfl he hxy F).trans
    apply (Diameter250.Code.pair_factor (by linarith only [hn.huge]) he').trans
    have frac : (F.card:ℝ)/n ≤ 1/4 := by
      have top : 4*(F.card:ℝ) ≤ n := by exact_mod_cast high
      exact (div_le_iff₀ hn.pos).mpr (by linarith only [top])
    linarith only [pow_le_pow_left₀ (by positivity) frac 2]
  obtain ⟨big, keep⟩ := complement_mean hn low high
  let bad := fun u : A n =>
    ((hits F Fᶜ 1 u).card:ℝ) ≤ 199/200*((F.card:ℝ)*Fᶜ.card/n)
  have rare : μ.prob bad ≤ 1/100 :=
    Diameter250.Code.lower_tail hs le_rfl he he' hn 1 big
  have witness : ∃ u ∈ ball S s, u.val x ∈ F ∧ u.val y ∉ F ∧ ¬ bad u := by
    by_contra no
    have cover := μ.split_le (T:=fun u => u.val x ∈ F)
      (P:=fun u => u.val x ∈ F ∧ u.val y ∈ F) (Q:=bad)
      (fun u hu hx => by
        by_cases hy : u.val y ∈ F
        · exact .inl ⟨hx,hy⟩
        exact .inr (by by_contra h; exact no ⟨u,hu,hx,hy,h⟩))
    linarith only [cover,lower,upper,rare]
  obtain ⟨u,hu,hx,hy,hgood⟩ := witness
  refine ⟨u,hu,hx,hy,?_⟩
  have counts : ((F ∩ F.map u.val.toEmbedding).card:ℝ) + (hits F Fᶜ 1 u).card =
      (F.card:ℝ) := by exact_mod_cast count_split F u
  have top : 4*(F.card:ℝ) ≤ n := by exact_mod_cast high
  unfold bad at hgood
  exact_mod_cast (show 15*((F ∩ F.map u.val.toEmbedding).card:ℝ) ≤ n by
    linarith only [counts,top,keep,not_le.mp hgood,hn.pos])

private lemma crossing_noncommute (hx : u.val x ∈ moved w)
    (hy : u.val (w.val x) ∉ moved w) :
    w*(u*w*u⁻¹) ≠ u*w*u⁻¹*w := by
  let v := u*w*u⁻¹
  have hv : v.val (u.val x) = u.val (w.val x) := by
    change u.val (w.val (u.val.symm (u.val x))) = _
    rw [Equiv.symm_apply_apply]
  intro he
  have hm : w.val (v.val (u.val x)) = v.val (w.val (u.val x)) :=
    congrArg (fun a : A n => a.val (u.val x)) he
  rw [hv,notMem_support.mp hy] at hm
  exact mem_support.mp hx (v.val.injective (hm.symm.trans hv.symm))

/-- A single use of the pair law turns a support in (n/5,n/4] into one of
size at most n/5. All lengths are in the original generators. -/
theorem lower_support (hn : Room n) (law : Level S s 2) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (low : n < 5*(moved w).card)
    (high : 4*(moved w).card ≤ n) :
    ∃ v ∈ ball S (4*(r+s)), v ≠ 1 ∧ 5*(moved v).card ≤ n := by
  obtain ⟨x,hx⟩ := exists_moved ne
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := choose_crossing hn law low high (mem_support.mp hx).symm
  let a := u*w*u⁻¹
  have ha := conjugate_length hr hs hw hu
  have hsw := switch_length hr (by positivity : 0 ≤ r+2*s) hw ha
  rw [show 2*r+2*(r+2*s) = 4*(r+s) by ring] at hsw
  refine ⟨switch w a,hsw,switch_nontrivial (crossing_noncommute h₁ h₂),?_⟩
  have count : 15*(moved w ∩ moved a).card ≤ n := by
    dsimp only [a]
    rw [moved_conj]
    exact h₃
  have h := switch_support w a
  omega

private lemma budget (hn : Room n) :
    4*(2*BallSizes.radius n + 180*(n:ℝ)^3*log (n:ℝ)^2) ≤
      (n:ℝ)^4/(12800*log (n:ℝ)^2) := by
  have hp := hn.pos
  have lp := hn.plus
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have base : 153600 ≤ log (n:ℝ)^8 :=
    (show 153600 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hl (by decide))
  have scale : 153600*log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    linarith only [mul_le_mul_of_nonneg_right base (sq_nonneg (log (n:ℝ)))]
  have a := hn.power (by norm_num : (7:ℝ)/2 + 1/10^12 ≤ 4)
  rw [rpow_ofNat] at a
  apply le_trans (b:=12 * BallSizes.radius n)
  · linarith only [(BallSizes.radii hn).1]
  apply (le_div_iff₀ (by positivity)).mpr
  unfold BallSizes.radius
  linarith only [a,mul_le_mul_of_nonneg_right scale (rpow_pos_of_pos hp (7/2)).le]

theorem quarter_grid (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hard : ¬ diam S ≤ (n:ℝ)^5) :
    ∀ w ∈ ball S (2*BallSizes.radius n), w ≠ 1 → n < 4*(moved w).card := by
  intro w hw ne
  by_contra! high
  apply hard
  have hr : 0 ≤ 2*BallSizes.radius n := by unfold BallSizes.radius; positivity
  by_cases low : n < 5*(moved w).card
  · obtain ⟨v,hv,ne',few⟩ := lower_support hn (cheap_pair hn gen) hr (by positivity) hw ne low high
    exact small_fifth_five hn gen (ball_mono (budget hn) hv) ne' few
  exact small_fifth_five hn gen (ball_mono (BallSizes.radii hn).2 hw) ne (le_of_not_gt low)

theorem quarter (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hard : ¬ diam S ≤ (n:ℝ)^5) : Diameter250.Later.Far S := by
  intro w hw ne
  apply quarter_grid hn gen hard w _ ne
  apply ball_mono _ hw
  unfold BallSizes.radius
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

end Diameter250.Faster.Independent.Quarter
end
