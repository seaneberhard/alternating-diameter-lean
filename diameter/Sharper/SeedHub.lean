import Faster.Fixed

/-!
# Three conjugates with a prescribed number of common fixed points

We adapt Quantitative.Broad and Thirteen.Hub. The reference mean
n (f/n)^3 is at least q^(3*a-2000). We use one power of q
for concentration and impose the resulting bound in Trio.many_endpoints.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.SeedHub
open Classical Babai.Alt.Nest Babai.Alt.Paths Diameter250.XIII
variable {n a c : ℕ} {S B : Finset (A n)} {g : A n} {r s q : ℝ} {μ : Babai.Law B}

/-- A second moment bound for the common fixed set of three conjugates. -/
lemma wide_common_size (t : Size n q) (u : Kernel μ univ q)
    (hc : 411 ≤ c) (hac : c + 2001 ≤ 3*a) (lo : q^a ≤ ((fixed g).card:ℝ)) :
    (tapes μ (Babai.Alt.Blocks.colour g) 3).prob (fun Y => ¬q^c ≤ ((common Y).card:ℝ)) ≤ (q^10)⁻¹ := by
  let p := (fixed g).card/((univ : Finset (Fin n)).card:ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have h := t.pos
  have low : q^(c+1) ≤ (univ : Finset (Fin n)).card*p^3 := by
    unfold p
    rw [card_univ,Fintype.card_fin]
    have np := t.large.pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right lo np.le) 3) np.le)
    rw [← t.total]
    calc
      q^(c+1) ≤ (q^a)^3 / (q^1000)^2 := by
        rw [le_div_iff₀ (by positivity), ← pow_mul, ← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ t.one (by omega)
      _ = q^1000 * (q^a / q^1000)^3 := by field_simp
  let P (x : Fin n) (Y : Tape n 3) := ∀ i, Y i x = x
  let ν := tapes μ (Babai.Alt.Blocks.colour g) 3
  have onePoint (x : Fin n) (hx : x ∈ univ) :
      (1-(q^12)⁻¹)*p^3 ≤ ν.prob (P x) := by
    rw [show ν.prob (P x) = _ from all_three μ g (fun v => v x = x)]
    refine (mul_le_mul_of_nonneg_right (third_power t).1 (pow_nonneg hp _)).trans ?_
    rw [←mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (t.small _)) hp)
    exact (u.hits hx (subset_univ (fixed g))).trans
      (μ.prob_mono fun _ _ e => Many.turn_apply.mpr (mem_fixed.mp e))
  have twoPoints (x : Fin n) (hx : x ∈ univ) (y : Fin n) (hy : y ∈ univ) (xy : x ≠ y) :
      ν.prob (fun Y => P x Y ∧ P y Y) ≤ (1+(q^12)⁻¹)*(p^3)^2 := by
    refine (ν.prob_mono (Q:=fun Y => ∀ i, Y i x = x ∧ Y i y = y)
      (fun Y _ e i => ⟨e.1 i,e.2 i⟩)).trans ?_
    rw [show ν.prob _ = _ from all_three μ g (fun v => v x = x ∧ v y = y)]
    have c : μ.prob (fun v => Babai.Alt.Blocks.colour g v x = x ∧ Babai.Alt.Blocks.colour g v y = y) ≤ (1+(q^14)⁻¹)*p^2 :=
      (μ.prob_mono (fun _ _ e => ⟨mem_fixed.mpr (Many.turn_apply.mp e.1),
        mem_fixed.mpr (Many.turn_apply.mp e.2)⟩)).trans (u.two hx hy xy (fixed g))
    apply (pow_le_pow_left₀ (μ.prob_nonneg _) c 3).trans
    rw [mul_pow,←pow_mul,mul_comm (2:ℕ) 3,pow_mul]
    exact mul_le_mul_of_nonneg_right (third_power t).2 (by positivity)
  have hmean : 1 ≤ (q^12)⁻¹*((univ : Finset (Fin n)).card*p^3) :=
    (one_le_inv_mul₀ (pow_pos h _)).mpr ((pow_le_pow_right₀ t.one (by omega)).trans low)
  refine (ν.prob_mono ?_).trans ((Law.concentrated (P:=P)
    (by positivity) (t.small _) (by positivity) hmean onePoint twoPoints).trans ?_)
  · intro Y _ bad
    change _ ≤ |((common Y).card:ℝ)-_|
    apply le_trans _ (neg_le_abs _)
    linarith only [not_le.mp bad,low,t.step (by omega : c < c+1),pow_pos h c]
  field_simp
  linarith only [t.sliver (by decide : 0 < 2)]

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

/- The hub keeps at least the original 411 powers even if the requested
exponent is smaller. -/
private lemma seed_pair_paths (t : Size n q)
    (law : μ.Mixes (Tuples n (Babai.Alt.start n)) (precision n (Babai.Alt.start n)))
    (ha : 804 ≤ a) (hac : c + 2001 ≤ 3*a)
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) (X : Tuples n 2) :
    ∃ (w : Fin 3 → A n) (L : ℕ), ((2*L:ℕ):ℝ) ≤ pathLength n ∧ (∀ i, w i ∈ B) ∧
      q^(max 411 c) ≤ ((common (produce (Babai.Alt.Blocks.colour g) w)).card:ℝ) ∧
      (1-(q^6)⁻¹)*(n:ℝ)^2 < ((Trio.endpoints X L (produce (Babai.Alt.Blocks.colour g) w)).card:ℝ) := by
  obtain ⟨L,le,small,short,length⟩ := hub_steps t
  have k := t.large.room (le_refl _)
  have z := t.large.start_low
  have room : max 411 c + 2001 ≤ 3*a := by omega
  have fail := SeedHub.wide_common_size t (t.exact_kernel law k (by omega))
    (le_max_left 411 c) room lo
  have cmp := three_turn (m:=(2*L+2*L)*2) t (test_law law k) (by omega) g
  have b := t.first_rate small (t.few hi)
  obtain ⟨f,col⟩ := Trio.pair_estimate (X:=X) (L:=L) (three_model t.large.pos g)
    (t.room small) cmp (by omega) (by simp) le_rfl le_rfl b.1
  have d := (mul_le_mul_of_nonneg_left col (sq_nonneg (n:ℝ))).trans (t.second_rate length)
  obtain ⟨Y,hy,hm,he⟩ := Trio.many_endpoints
    (Good:=fun Y => q^(max 411 c) ≤ ((common Y).card:ℝ))
    (sub_nonneg.mpr (t.small 8)) (mul_nonneg (sub_nonneg.mpr (t.small 6)) (sq_nonneg _))
    (b.2.trans f) (t.margin d fail)
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hy
  exact ⟨w,L,short,pool_mem.mp hw,hm,he⟩

/-- A common fixed set of size at least q^c, with a hub of short pair paths. -/
theorem wide_first_orbit13 (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (Babai.Alt.start n)) (hg : g ∈ ball S s)
    (ha : 804 ≤ a) (hc : 411 ≤ c) (hac : c + 2001 ≤ 3*a)
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B ⊆ ball S (s+2*r), ∃ (F : Finset (Fin n)) (x y : Fin n),
      fixes B F ∧ q^c ≤ (F.card:ℝ) ∧ x ≠ y ∧ ∃ E, Hub B E x y q := by
  obtain ⟨k,μ,law⟩ := level
  have := t.large.size
  let X : Tuples n 2 := Fin.castLEEmb (by omega)
  obtain ⟨w,L,small,hw,hf,he⟩ := seed_pair_paths t law ha hac lo hi X
  rw [max_eq_right hc] at hf
  let Y := produce (Babai.Alt.Blocks.colour g) w
  let B := univ.image fun i => back (w i) g
  have xy : X 0 ≠ X 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (X.injective h)
  refine ⟨B,?_,common Y,X 0,X 1,?_,hf,xy,(Trio.endpoints X L Y).map view,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact back_length hr hs (hw i) hg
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


end Diameter250.Faster.Independent.SeedHub
end
