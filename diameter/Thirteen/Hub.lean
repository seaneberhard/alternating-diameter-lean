import Thirteen.Short

/-! Keep the actual endpoints in the proof of Broad.wide_pair_paths.
The three conjugates reach them in at most 50 log n steps. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.XIII
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ} {S B : Finset (A n)} {g : A n} {r s q : ℝ} {μ : Babai.Law B}

private lemma tape_word13 {Y : Tape n 3} (h : ∀ i, ∃ u ∈ B, u.val = Y i)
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

private lemma short_three_steps13 (t : Size n q) :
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

private lemma short_pair_paths13 (t : Size n q) (law : μ.Mixes (Tuples n (Babai.Alt.start n)) (precision n (Babai.Alt.start n)))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) (X : Tuples n 2) :
    ∃ (w : Fin 3 → A n) (L : ℕ), ((2*L:ℕ):ℝ) ≤ pathLength n ∧ (∀ i, w i ∈ B) ∧
      q^411 ≤ ((common (produce (Babai.Alt.Blocks.colour g) w)).card:ℝ) ∧
      (1-(q^6)⁻¹)*(n:ℝ)^2 < ((Trio.endpoints X L (produce (Babai.Alt.Blocks.colour g) w)).card:ℝ) := by
  obtain ⟨L,le,small,short,length⟩ := short_three_steps13 t
  have k := t.large.room (le_refl _)
  have z := t.large.start_low
  have a := wide_common_size t (t.exact_kernel law k (by omega)) lo
  have cmp := three_turn (m:=(2*L+2*L)*2) t (test_law law k) (by omega) g
  have b := t.first_rate small (t.few hi)
  obtain ⟨f,c⟩ := Trio.pair_estimate (X:=X) (L:=L) (three_model t.large.pos g)
    (t.room small) cmp (by omega) (by simp) le_rfl le_rfl b.1
  have d := (mul_le_mul_of_nonneg_left c (sq_nonneg (n:ℝ))).trans (t.second_rate length)
  obtain ⟨Y,hy,hm,he⟩ := Trio.many_endpoints
    (Good:=fun Y => q^411 ≤ ((common Y).card:ℝ))
    (sub_nonneg.mpr (t.small 8)) (mul_nonneg (sub_nonneg.mpr (t.small 6)) (sq_nonneg _))
    (b.2.trans f) (t.margin d a)
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hy
  exact ⟨w,L,short,pool_mem.mp hw,hm,he⟩

theorem wide_first_orbit13 (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (Babai.Alt.start n)) (hg : g ∈ ball S s)
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B ⊆ ball S (s+2*r), ∃ (F : Finset (Fin n)) (h : A n) (x y : Fin n),
      fixes B F ∧ q^411 ≤ (F.card:ℝ) ∧ h ∈ B ∧ (fixed h).card = (fixed g).card ∧
        x ≠ y ∧ ∃ E, Hub B E x y q := by
  obtain ⟨k,μ,law⟩ := level
  have := t.large.size
  let X : Tuples n 2 := Fin.castLEEmb (by omega)
  obtain ⟨w,L,small,hw,hf,he⟩ := short_pair_paths13 t law lo hi X
  let Y := produce (Babai.Alt.Blocks.colour g) w
  let B := univ.image fun i => back (w i) g
  have xy : X 0 ≠ X 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (X.injective h)
  refine ⟨B,?_,common Y,back (w 0) g,X 0,X 1,?_,hf,mem_image_of_mem _ (mem_univ _),
    back_card _ _,xy,(Trio.endpoints X L Y).map view,?_,?_⟩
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
  obtain ⟨u,hu,e⟩ := tape_word13 m l
  rw [Trio.length_eq hl] at hu
  refine ⟨u,ball_mono small hu,?_⟩
  exact congrArg (fun w : Equiv.Perm (Fin n) => (w (X 0),w (X 1))) e

end Diameter250.XIII
