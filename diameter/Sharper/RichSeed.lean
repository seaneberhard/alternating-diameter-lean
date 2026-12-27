import OrbitGrow
import SmallTail

/-!
# A dense starting hub and a bound for the remaining small orbits

We add the small-orbit test to the common fixed-set test before applying
Trio.many_endpoints. A tape is good when it satisfies the latter condition
and has a realisation by three short conjugators passing the former test.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.RichSeed
open Classical Babai.Alt.Nest Babai.Alt.Paths Diameter250.XIII
variable {n a b c d : ℕ} {S B : Finset (A n)} {g : A n} {r s R q : ℝ} {μ : Babai.Law B}

private lemma tape_word {Y : Tape n 3} (h : ∀ i, ∃ u ∈ B, u.val = Y i)
    (l : List (Fin 3)) : ∃ u ∈ ball B (l.length:ℝ), u.val = Babai.Alt.Paths.act Y l := by
  induction l with
  | nil => exact ⟨1,one_ball _ _,rfl⟩
  | cons i l ih =>
    obtain ⟨u,hu,eu⟩ := h i
    obtain ⟨v,hv,ev⟩ := ih
    refine ⟨u*v,?_,?_⟩
    · have hb : u ∈ ball B 1 := subset_ball le_rfl hu
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
      exact mem_ball_mul zero_le_one (Nat.cast_nonneg _) hb hv
    · change u.val * v.val = Y i * Babai.Alt.Paths.act Y l
      rw [eu,ev]

private lemma hub_steps (t : Size n q) :
    ∃ L : ℕ, 16*L+4 ≤ Babai.Alt.start n ∧ ((2*L:ℕ):ℝ) ≤ q ∧
      ((2*L:ℕ):ℝ) ≤ pathLength n ∧ (n:ℝ)^10 ≤ 2^L := by
  let l := log (n:ℝ)
  have h : 10000 ≤ l := t.large.L
  let L := ⌈20*l⌉₊
  have a : (L:ℝ) < 20*l+1 := Nat.ceil_lt_add_one (by linarith)
  have v : 16*L+4 ≤ Babai.Alt.start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    refine le_trans ?_ (Babai.Alt.start_sq n)
    linarith only [a,h,mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ l)]
  refine ⟨L,v,le_trans (Nat.cast_le.mpr (by omega)) t.levels,?_,?_⟩
  · change ((2*L:ℕ):ℝ) ≤ 50*l
    push_cast
    linarith only [a,h]
  rw [← Real.log_le_log_iff (pow_pos t.large.pos _) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [Nat.le_ceil (20*l),
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) L)]

/-- The endpoint argument can absorb both failure probabilities. -/
private lemma joint_margin (t : Size n q) {l v : ℝ}
    (hv : (n:ℝ)^2*v ≤ 1+(q^8)⁻¹) (hl : l ≤ (q^10)⁻¹ + (q^11)⁻¹) :
    (1-(q^6)⁻¹)*(n:ℝ)^2*v+l < (1-(q^8)⁻¹)^2 := by
  have h := t.pos
  have first := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (t.small 6))
  have room : 6*(q^8)⁻¹ < (q^6)⁻¹ := by
    field_simp
    linarith only [t.sliver (by decide : 0 < 2)]
  have left := inv_anti₀ (pow_pos h 8) (pow_le_pow_right₀ t.one (by decide : 8 ≤ 10))
  have right := inv_anti₀ (pow_pos h 8) (pow_le_pow_right₀ t.one (by decide : 8 ≤ 11))
  linarith only [first,room,left,right,hl,sq_nonneg ((q^8)⁻¹),
    show 0 < (q^8)⁻¹ by positivity,show 0 ≤ (q^6)⁻¹*(q^8)⁻¹ by positivity]

/-- Keep the original triple of conjugators, so a further test need not
be a function of the induced permutations. -/
private lemma choose_triple (t : Size n q)
    (law : μ.Mixes (Tuples n (Babai.Alt.start n)) (precision n (Babai.Alt.start n)))
    (hc : 411 ≤ c) (hac : c + 2001 ≤ 3*a)
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990)
    (X : Tuples n 2) (Z : (Fin 3 → A n) → Prop)
    (tail : (μ.iid 3).prob (fun w => ¬Z w) ≤ (q^11)⁻¹) :
    ∃ (w : Fin 3 → A n) (L : ℕ), ((2*L:ℕ):ℝ) ≤ pathLength n ∧ (∀ i, w i ∈ B) ∧ Z w ∧
      q^c ≤ ((common (produce (Babai.Alt.Blocks.colour g) w)).card:ℝ) ∧
      (1-(q^6)⁻¹)*(n:ℝ)^2 < ((Trio.endpoints X L (produce (Babai.Alt.Blocks.colour g) w)).card:ℝ) := by
  obtain ⟨L,le,small,short,length⟩ := hub_steps t
  have k := t.large.room (le_refl _)
  have z := t.large.start_low
  have fixedFail := SeedHub.wide_common_size t (t.exact_kernel law k (by omega)) hc hac lo
  let ν := tapes μ (Babai.Alt.Blocks.colour g) 3
  let extra (Y : Tape n 3) := ∃ w : Fin 3 → A n, (∀ i, w i ∈ B) ∧ Z w ∧
    produce (Babai.Alt.Blocks.colour g) w = Y
  have otherFail : ν.prob (fun Y => ¬extra Y) ≤ (q^11)⁻¹ := by
    unfold ν
    rw [tapes_prob]
    refine ((μ.iid 3).prob_mono ?_).trans tail
    intro w hw bad pass
    exact bad ⟨w,pool_mem.mp hw,pass,rfl⟩
  let Good (Y : Tape n 3) := q^c ≤ ((common Y).card:ℝ) ∧ extra Y
  have fail : ν.prob (fun Y => ¬Good Y) ≤ (q^10)⁻¹ + (q^11)⁻¹ := by
    refine (ν.split_le ?_).trans (add_le_add fixedFail otherFail)
    intro Y _ bad
    exact or_iff_not_imp_left.mpr fun ok h => bad ⟨not_not.mp ok,h⟩
  have cmp := three_turn (m:=(2*L+2*L)*2) t (test_law law k) (by omega) g
  have rate := t.first_rate small (t.few hi)
  obtain ⟨f,col⟩ := Trio.pair_estimate (X:=X) (L:=L) (three_model t.large.pos g)
    (t.room small) cmp (by omega) (by simp) le_rfl le_rfl rate.1
  have cost := (mul_le_mul_of_nonneg_left col (sq_nonneg (n:ℝ))).trans (t.second_rate length)
  obtain ⟨Y,_,⟨hm,w,hw,pass,rfl⟩,he⟩ := Trio.many_endpoints (Good:=Good)
    (sub_nonneg.mpr (t.small 8)) (mul_nonneg (sub_nonneg.mpr (t.small 6)) (sq_nonneg _))
    (rate.2.trans f) (joint_margin t cost fail)
  exact ⟨w,L,short,hw,pass,hm,he⟩

private lemma assemble (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {μ : Babai.Law (ball S r)}
    (law : μ.Mixes (Tuples n (Babai.Alt.start n)) (precision n (Babai.Alt.start n)))
    (hg : g ∈ ball S s) (hR : s+2*r ≤ R)
    (hc : 411 ≤ c) (hac : c+2001 ≤ 3*a)
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ)*q^b ≤ (n:ℝ))
    (hb : 20 ≤ b)
    (tail : (μ.iid 3).prob (fun w =>
      ¬ ((bigPart (univ.image fun i => back (w i) g))ᶜ.card:ℝ)*q^d ≤ (n:ℝ)) ≤ (q^11)⁻¹) :
    OrbitGrow.Seed S R q c d := by
  have cap : ((fixed g).card:ℝ) ≤ q^990 := by
    apply le_of_mul_le_mul_right _ (pow_pos t.pos 10)
    rw [←pow_add,show 990+10 = 1000 by decide,t.total]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t.one (by omega : 10 ≤ b))
      (Nat.cast_nonneg _)).trans hi
  have := t.large.size
  let X : Tuples n 2 := Fin.castLEEmb (by omega)
  obtain ⟨w,L,small,hw,loss,hf,he⟩ := choose_triple t law hc hac lo cap X
    (fun w => ((bigPart (univ.image fun i => back (w i) g))ᶜ.card:ℝ)*q^d ≤ (n:ℝ)) tail
  let Y := produce (Babai.Alt.Blocks.colour g) w
  let B := univ.image fun i => back (w i) g
  have xy : X 0 ≠ X 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (X.injective h)
  refine ⟨B,?_,common Y,X 0,X 1,?_,hf,xy,⟨(Trio.endpoints X L Y).map view,?_,?_⟩,loss⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ball_mono hR (back_length hr hs (hw i) hg)
  · intro v hv x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact common_mem.mp hx i
  · rw [card_map]
    exact he
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
  obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
  have m (i : Fin 3) : ∃ u ∈ B, u.val = Y i :=
    ⟨back (w i) g,mem_image_of_mem _ (mem_univ i),rfl⟩
  obtain ⟨u,hu,e⟩ := tape_word m l
  rw [Trio.length_eq hl] at hu
  refine ⟨u,ball_mono small hu,?_⟩
  exact congrArg (fun w : Equiv.Perm (Fin n) => (w (X 0),w (X 1))) e

/-- Start the growth argument with a bound on the complement of the large
orbits from all three independent conjugates. -/
theorem begin_seed (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (Babai.Alt.start n)) (hg : g ∈ ball S s) (hR : s+2*r ≤ R)
    (ha : 804 ≤ a) (hc : 411 ≤ c) (hac : c+2001 ≤ 3*a)
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ)*q^b ≤ (n:ℝ))
    (hb : 20 ≤ b) (hd : d+12 ≤ 3*b) (hconst : SmallPins.constant (10^8) ≤ q) :
    OrbitGrow.Seed S R q c d := by
  obtain ⟨_,μ,law⟩ := level
  have room := t.large.room (le_refl _)
  have minLevel := t.large.start_low
  have u := t.exact_kernel law room (by omega)
  have low : q^804 ≤ ((fixed g).card:ℝ) := (pow_le_pow_right₀ t.one ha).trans lo
  exact assemble t hr hs law hg hR hc hac lo hi hb
    (SmallTail.bound t (test_law law room) u low hi hb hd hconst)

end Diameter250.Faster.Independent.RichSeed
end
