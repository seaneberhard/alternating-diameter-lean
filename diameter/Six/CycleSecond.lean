import Six.CycleStart
import Improved.Chance

/-!
# Reading the other image

Paper.tex, lines 141–146 and 170. Condition on the second mask V and use
the opening law for W in both estimates. The 12 agreements reduce to
four disjoint arrows by the existing rare_match bound. For the right image
we use the two-point lower tail on the original fixed letters.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250 Diameter250.Code
open Six.CycleInterval Six.CycleList
namespace Six.CycleSecond

variable {n m : ℕ} {B C : Finset (A n)} {μ : Babai.Law B} {u w a c : A n} {x : Fin n}

def Opening (μ : Babai.Law B) : Prop := Spread μ (fun g => g) (start n) (n:ℝ)⁻¹

theorem opening {S : Finset (A n)} {r : ℝ} (hn : Room n) (base : Level S r (start n)) :
    ∃ μ : Babai.Law (ball S r), Opening μ := by
  obtain ⟨hkn,μ,hμ⟩ := base
  have he : precision n (start n) ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by have := hn.pos; positivity)
      (le_self_pow₀ hn.one.le (by have := hn.start_low; omega : 10*start n ≠ 0))
  exact ⟨μ, spread_of_mix (hμ.weaken he) hkn⟩

structure Scale (n m : ℕ) : Prop where
  room : Room n
  lower : n ≤ m^2
  high : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)

namespace Scale
variable (sc : Scale n m)
include sc

lemma root : √(n:ℝ) ≤ (m:ℝ) :=
  Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast sc.lower⟩

lemma mp : 0 < (m:ℝ) := (Real.sqrt_pos_of_pos sc.room.pos).trans_le sc.root

lemma span_bound : window n m ≤ span n m true := by
  have lm := log_le_log (Real.sqrt_pos_of_pos sc.room.pos) sc.root
  rw [log_sqrt sc.room.pos.le] at lm
  have lp : 1 ≤ log (n:ℝ) := by linarith only [sc.room.long]
  have a := Real.rpow_le_self_of_one_le lp (by norm_num : (2:ℝ)/3 ≤ 1)
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num [signalSize]; linarith only [lp,a,lm] :
      log (n:ℝ) ^ (2/3:ℝ) ≤ signalSize true * log (m:ℝ))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

lemma expectation : 10000 ≤ (window n m:ℝ) * m / n := by
  have hl : 10000 ≤ log (n:ℝ) ^ (2/3:ℝ) := by
    have a := rpow_le_rpow (by norm_num : 0 ≤ (10:ℝ)^60) sc.room.long
      (by norm_num : 0 ≤ (2:ℝ)/3)
    rw [← rpow_natCast_mul (by norm_num)] at a
    norm_num at a
    linarith only [a]
  refine hl.trans ((le_div_iff₀ sc.room.pos).mpr ?_)
  exact (div_le_iff₀ sc.mp).mp (Nat.le_ceil _)

lemma graph_chance
    (v : A n) :
    (↑((window n m).choose 4):ℝ) * ((↑(graph v).card:ℝ)^4 *
      ((1+(n:ℝ)⁻¹)*(n.descFactorial (2*4):ℝ)⁻¹)) ≤ 1/(10000*(n:ℝ)) := by
  have hn := sc.room
  have np := hn.pos
  have lp := hn.plus
  have mp := sc.mp
  have tp : 0 < (window n m:ℝ) :=
    (by positivity : 0 < (log (n:ℝ))^(2/3:ℝ) * n / m).trans_le (Nat.le_ceil _)
  have high := sc.high.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (804:ℝ)/1000 ≤ 895/1000))
  have logt := (log_le_log tp (Nat.cast_le.mpr sc.span_bound)).trans
    (time hn sc.root high true).1.small
  refine chance (q := 4) hn (inv_le_one_of_one_le₀ hn.one.le)
    (by decide) (by have := hn.size; omega) (by positivity : 0 < (n:ℝ)/window n m) ?_ ?_
  · rw [show (n:ℝ)/window n m*(11/4*window n m*(graph v).card) =
        11/4*n*(graph v).card by field_simp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (graph_le v)) np.le,
      sq_nonneg (n:ℝ)]
  rw [log_div np.ne' tp.ne']
  push_cast
  linarith only [logt,lp]


lemma four (law : Opening μ) {T : Finset (Fin n)} (ht : T.card = window n m)
    (v : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => ∃ U ⊆ T, U.card = 4 ∧ Uncrossed f g U ∧
      Babai.Alt.matched (fun W : A n => W⁻¹) f g (graph v) U W) ≤ 1/(10000*(n:ℝ)) := by
  classical
  let D := (T.powersetCard 4).filter (Uncrossed f g)
  have hc : (D.card:ℝ) ≤ ((window n m).choose 4:ℝ) := by
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_powersetCard, ht])
  refine le_trans ?_ (sc.graph_chance v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  refine μ.union_bound D (Babai.Alt.matched (fun W : A n => W⁻¹) f g (graph v)) ?_ ?_
  · rintro W _ ⟨U,hU,hc,hu,hm⟩
    exact ⟨U,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hU,hc⟩,hu⟩,hm⟩
  intro U hU
  obtain ⟨hu,hg⟩ := mem_filter.mp hU
  exact (Spread.inverse law).matches (by positivity) (by have := sc.room.start_low; omega)
    (mem_powersetCard.mp hu).2 hg (graph v)

lemma graph_bound (law : Opening μ) {T : Finset (Fin n)} (ht : T.card = window n m)
    (v : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => 12 ≤ (matchesOn T (graph v) f g W⁻¹).card) ≤ 1/(10000*(n:ℝ)) := by
  refine le_trans (μ.prob_mono ?_) (sc.four law ht v f g)
  intro W _ h
  obtain ⟨U,hU,hg,hm⟩ := matches_subset (q := 4) h
  exact ⟨U,(mem_powersetCard.mp hU).1,(mem_powersetCard.mp hU).2,hg,hm⟩

lemma true_bound (law : Opening μ) {T : Finset (Fin n)} (ht : T.card = window n m)
    (hu : (fixed u).card = m) (f : Perm (Fin n)) :
    μ.prob (fun W => (hits T (fixed u) f W⁻¹).card < 12) ≤ 1/100 := by
  have hn := sc.room
  have size : 1000000 ≤ n := by
    exact_mod_cast (show (1000000:ℝ) ≤ n by linarith only [hn.huge])
  have e : 10000 ≤ (T.card:ℝ) * (fixed u).card / n := by
    rw [ht,hu]
    exact sc.expectation
  refine le_trans (μ.prob_mono ?_) ((Spread.inverse law).few_hits
    (by have := hn.start_low; omega) (by positivity) le_rfl size f e)
  intro W _ hw
  have h : ((hits T (fixed u) f W⁻¹).card : ℝ) < 12 := by exact_mod_cast hw
  linarith only [h,e]

end Scale

/-- Exactly one representative is required for each of at most n candidate images. -/
lemma union_images (hn : Room n) (P : Fin n → A n → Prop)
    (per : ∀ y, μ.prob (P y) ≤ 1/(10000*(n:ℝ))) :
    μ.prob (fun W => ∃ y, P y W) ≤ 1/10000 := by
  refine (μ.union_bound univ P (fun _ _ ⟨y,hy⟩ => ⟨y,mem_univ _,hy⟩)
    (fun y _ => per y)).trans ?_
  rw [card_univ,Fintype.card_fin]
  have np := hn.pos
  exact le_of_eq (by field_simp)

def accept (C : Finset (A n)) (w a c u : A n) (m : ℕ) (x y : Fin n) (V W : A n) : Prop :=
  CycleRead.secondTest (view C) w.val (window n m)
    (readLeft (word a c u W V) (V*c)).val x y

lemma false_second (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c u V : A n) :
    μ.prob (fun W => ∃ y, a.val x ≠ y ∧ accept C w a c u m x y V W) ≤ 1/10000 := by
  let T := segment w x (window n m)
  have hT : T.card = window n m := segment_card hx
  refine union_images sc.room (fun y W => a.val x ≠ y ∧ accept C w a c u m x y V W) ?_
  intro y
  by_cases hy : ∃ d ∈ C, d.val x = y ∧ a.val x ≠ y
  · obtain ⟨d,hd,rfl,hne⟩ := hy
    have wrong : ∀ z ∈ T, a.val z ≠ d.val z := by
      intro z hz he
      exact hne ((CycleRead.segment_agree_iff
        (congrArg Subtype.val (comm a ha)) (congrArg Subtype.val (comm d hd))
        (w := w.val) (x := x) (z := z) (T := window n m) hz).mp he)
    refine le_trans (μ.prob_mono ?_) (sc.graph_bound law hT u ((V*c)⁻¹).val
      ((V*c)⁻¹*(a⁻¹*d)).val)
    intro W _ h
    obtain ⟨_,d',hd',he,hs⟩ := h
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd'
    refine hs.trans ((card_le_card ?_).trans (card_le_card
      (left_false (b := c) (u := u) (W := W) (V := V) wrong)))
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans ((CycleRead.segment_agree_iff
      (congrArg Subtype.val (comm e he')) (congrArg Subtype.val (comm d hd))
      (w := w.val) (x := x) (z := z) (T := window n m) hz).mpr he)⟩
  apply μ.cap
  intro W _
  rw [bit_no (by
    rintro ⟨hne,d,hd,he,_⟩
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd
    exact hy ⟨e,he',he,hne⟩)]
  positivity

theorem second (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c : A n) (hu : (fixed u).card = m) (V : A n) :
    19/20 ≤ μ.prob (fun W => ∀ y, accept C w a c u m x y V W ↔ y = a.val x) := by
  let T := segment w x (window n m)
  have hT : T.card = window n m := segment_card hx
  let P (W : A n) := ∀ y, accept C w a c u m x y V W ↔ y = a.val x
  have h : μ.prob (fun W => ¬ P W) ≤ 1/100 + 1/10000 := by
    refine (μ.split_le ?_).trans (add_le_add (sc.true_bound law hT hu ((V*c)⁻¹).val)
      (false_second sc law comm ha hx c u V))
    intro W _ fail
    by_contra! hf
    apply fail
    intro y
    constructor
    · exact fun h => by_contra fun he => hf.2 y (Ne.symm he) h
    rintro rfl
    refine ⟨a.val, mem_image_of_mem _ ha, rfl, ?_⟩
    have hit := hf.1
    rw [← left_true T a c u W V] at hit
    exact hit
  rw [μ.complement] at h
  change 19/20 ≤ μ.prob P
  linarith only [h]

theorem second_pair (sc : Scale n m) (law : Opening μ)
    (comm : ∀ d ∈ C, d*w = w*d) (ha : a ∈ C) (hx : window n m ≤ period w x)
    (c : A n) (hu : (fixed u).card = m) :
    19/20 ≤ (μ.independent μ).prob
      (fun p => ∀ y, accept C w a c u m x y p.2 p.1 ↔ y = a.val x) := by
  rw [Law.independent_swap, Law.independent_prob]
  exact μ.lower _ _ fun V _ => second sc law comm ha hx c hu V

end Six.CycleSecond
end
