import Reduction.Queries

/-!
# Two prescribed images and a small commutator

Section 2 works in arbitrary permutation groups. The original word may be
odd, even a transposition. Only the commutator is required to be even.
The two-arrow event is kept in the expectation until its probability has
been bounded strictly away from zero.
-/

noncomputable section
open Equiv Equiv.Perm Vtlean.NonVN
namespace Babai.Alt.Reading
variable {n : ℕ} {B S : Finset (Perm (Fin n))} {r ε : ℝ}
  {x y z : Fin n} {u w : Perm (Fin n)} {μ : Law B}

namespace Small

def pins (x y z : Fin n) (u : Perm (Fin n)) : Prop := u x = x ∧ u y = z

/-- Number of shared letters when the second support is relabelled by u. -/
def shared (F : Finset (Fin n)) (u : Perm (Fin n)) : ℕ :=
  (F ∩ F.map u.toEmbedding).card

private lemma two (hn : 3 ≤ n) (mix : μ.Mixes (Tuples n 3) ε)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    (1-ε) * (n.descFactorial 2 : ℝ)⁻¹ ≤ μ.prob (pins x y z) := by
  let : Nonempty (Tuples n 3) := ⟨Fin.castLEEmb hn⟩
  let : MulAction.IsPretransitive (Perm (Fin n)) (Tuples n 2) :=
    Equiv.Perm.isMultiplyPretransitive (Fin n) 2
  let p := MulActionHom.embMap (Perm (Fin n)) (Fin n) (Fin.castLEEmb (by decide : 2 ≤ 3))
  have mix2 : μ.Mixes (Tuples n 2) ε := mix.quotient p p.map_smul
  have ht := (abs_le.mp (Law.mixes_iff.mp mix2 (pair x y hxy) (pair x z hxz))).1
  have e : (fun g : Perm (Fin n) => if g • pair x y hxy = pair x z hxz then (1:ℝ) else 0) =
      fun g => bit (pins x y z g) := by
    funext g
    have iff : g • pair x y hxy = pair x z hxz ↔ pins x y z g := by
      constructor
      · intro he
        exact ⟨congrArg (fun t : Tuples n 2 => t 0) he,
          congrArg (fun t : Tuples n 2 => t 1) he⟩
      intro he
      apply Function.Embedding.ext
      intro i
      fin_cases i
      · exact he.1
      · exact he.2
    split
    · rename_i h
      exact (bit_yes (iff.mp h)).symm
    · rename_i h
      exact (bit_no (mt iff.mpr h)).symm
  erw [e, tuple_card] at ht
  unfold Law.prob
  linarith only [ht]

private lemma three (mix : μ.Mixes (Tuples n 3) ε) {a b : Fin n}
    (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a)
    (hxz : x ≠ z) (hxb : x ≠ b) (hzb : z ≠ b) :
    μ.prob (fun g => pins x y z g ∧ g a = b) ≤ (1+ε) * (n.descFactorial 3 : ℝ)⁻¹ := by
  let X := Babai.Alt.triple x y a hxy hxa hya
  let Y := Babai.Alt.triple x z b hxz hxb hzb
  have ht := (abs_le.mp (Law.mixes_iff.mp mix X Y)).2
  have e : (fun g : Perm (Fin n) => if g • X = Y then (1:ℝ) else 0) =
      fun g => bit (pins x y z g ∧ g a = b) := by
    funext g
    have iff : g • X = Y ↔ pins x y z g ∧ g a = b := by
      constructor
      · intro he
        exact ⟨⟨congrArg (fun t : Tuples n 3 => t 0) he,
          congrArg (fun t : Tuples n 3 => t 1) he⟩,
          congrArg (fun t : Tuples n 3 => t 2) he⟩
      intro he
      apply Function.Embedding.ext
      intro i
      fin_cases i
      · exact he.1.1
      · exact he.1.2
      · exact he.2
    split
    · rename_i h
      exact (bit_yes (iff.mp h)).symm
    · rename_i h
      exact (bit_no (mt iff.mpr h)).symm
  erw [e, tuple_card] at ht
  unfold Law.prob
  linarith only [ht]

/-- The known hit is x. The source y has a known miss, and the remaining
sources cannot hit x because u is injective. -/
private lemma shared_count {F : Finset (Fin n)} (hz : z ∉ F) (h : pins x y z u) :
    shared F u ≤ 1 + (((F.erase x).erase y).filter (fun t => u t ∈ F.erase x)).card := by
  let V := ((F.erase x).erase y).filter (fun t => u t ∈ F.erase x)
  have sub : F ∩ F.map u.toEmbedding ⊆ insert x (V.map u.toEmbedding) := by
    intro a ha
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hb
    change u t ∈ F at ha
    by_cases same : t = x
    · subst t
      exact Finset.mem_insert.mpr (.inl h.1)
    have miss : t ≠ y := by
      intro e
      rw [e, h.2] at ha
      exact hz ha
    refine Finset.mem_insert.mpr (.inr (Finset.mem_map.mpr ⟨t, ?_, rfl⟩))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨miss, Finset.mem_erase.mpr ⟨same, ht⟩⟩,
       Finset.mem_erase.mpr ⟨fun e => same (u.injective (e.trans h.1.symm)), ha⟩⟩
  have cnt := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_map, Nat.add_comm] at cnt
  exact cnt

/-- Exact conditional bound with relative error ε and no replacement of
the factors m-2 and m-1 by m. The numerator includes the two-arrow event. -/
theorem conditional_overlap {F : Finset (Fin n)} (hn : 3 ≤ n) (mix : μ.Mixes (Tuples n 3) ε)
    (he : 0 ≤ ε) (he' : ε < 1) (hx : x ∈ F) (hy : y ∈ F) (hz : z ∉ F) (hxy : x ≠ y) :
    0 < μ.prob (pins x y z) ∧
      μ.mean (fun g => bit (pins x y z g) * (shared F g : ℝ)) / μ.prob (pins x y z) ≤
        1 + ((1+ε)/(1-ε)) * (((F.card : ℝ)-2) * ((F.card : ℝ)-1)) / ((n : ℝ)-2) := by
  classical
  let U := F.erase x
  let T := U.erase y
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hyU : y ∈ U := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hU : (U.card : ℝ) = F.card - 1 := by
    have h := Finset.card_erase_add_one hx
    change U.card + 1 = F.card at h
    have h' : (U.card : ℝ) + 1 = F.card := by exact_mod_cast h
    linarith
  have hT : (T.card : ℝ) = F.card - 2 := by
    have h := Finset.card_erase_add_one hyU
    change T.card + 1 = U.card at h
    have h' : (T.card : ℝ) + 1 = U.card := by exact_mod_cast h
    linarith
  have hp := two hn mix hxy hxz
  have hc : 0 < (n.descFactorial 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hε : 0 < 1-ε := sub_pos.mpr he'
  have pos : 0 < μ.prob (pins x y z) := lt_of_lt_of_le (by positivity) hp
  refine ⟨pos, ?_⟩
  let Q (t : Fin n) (g : Perm (Fin n)) := pins x y z g ∧ g t ∈ U
  have upper (t : Fin n) (ht : t ∈ T) :
      μ.prob (Q t) ≤ U.card * ((1+ε) * (n.descFactorial 3 : ℝ)⁻¹) := by
    obtain ⟨hty, htu⟩ := Finset.mem_erase.mp ht
    have htx := (Finset.mem_erase.mp htu).1
    apply μ.union_bound U (fun b g => pins x y z g ∧ g t = b)
    · exact fun g _ h => ⟨g t, h.2, h.1, rfl⟩
    intro b hb
    obtain ⟨hbx, hbf⟩ := Finset.mem_erase.mp hb
    exact three mix hxy htx.symm hty.symm hxz hbx.symm (fun eq => hz (eq.symm ▸ hbf))
  have count : μ.mean (fun g => ((T.filter (fun t => Q t g)).card : ℝ)) ≤
      T.card * (U.card * ((1+ε) * (n.descFactorial 3 : ℝ)⁻¹)) := by
    rw [μ.mean_count T Q]
    exact (Finset.sum_le_sum upper).trans (by simp)
  have sq : (n.descFactorial 3 : ℝ) = ((n : ℝ)-2) * n.descFactorial 2 := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
    norm_num
  have den : 0 < (n : ℝ)-2 := by
    have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ pos, add_mul, one_mul, ← hT, ← hU]
  apply le_trans (b := μ.prob (pins x y z) +
    μ.mean (fun g => ((T.filter (fun t => Q t g)).card : ℝ)))
  · rw [Law.prob, ← μ.mean_add]
    apply μ.mono
    intro g _
    by_cases h : pins x y z g
    · rw [bit_yes h, one_mul]
      simp only [Q, h, true_and]
      exact_mod_cast shared_count hz h
    rw [bit_no h, zero_mul, zero_add]
    positivity
  apply add_le_add (le_refl _)
  apply count.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [sq]
  apply le_of_eq
  field_simp

private lemma margin {N m : ℝ} (hn : 10000 ≤ N) (hm : 2 ≤ m) (hs : 4*m ≤ N)
    (he : ε ≤ 1/100) :
    1 + ((1+ε)/(1-ε)) * ((m-2)*(m-1)) / (N-2) <
      if m < 24 then 2 else 3/10*m := by
  have den : 0 < N-2 := by linarith
  have ratio : (1+ε)/(1-ε) ≤ 101/99 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-ε)]
    linarith
  have prod : 0 ≤ (m-2)*(m-1) := mul_nonneg (by linarith) (by linarith)
  apply lt_of_le_of_lt (add_le_add (le_refl (1:ℝ))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ratio prod) den.le))
  split
  · rename_i hsmall
    have h : (m-2)*(m-1) ≤ (22:ℝ)*23 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    field_simp
    linarith only [hn, h]
  · rename_i hlarge
    have h : (4*(m-2))*(m-1) ≤ (N-2)*(m-1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have f : 1 + 101/396*(m-1) < 3/10*m := by linarith
    field_simp
    linarith only [h, mul_lt_mul_of_pos_right f den]

/-- One relabelling really attains the required bound on the conditional
sample space, including the case of an original transposition. -/
theorem choose_conjugator (hn : 10000 ≤ n) (mix : μ.Mixes (Tuples n 3) (precision n 3))
    (hne : w ≠ 1) (hs : 4*w.support.card ≤ n) :
    ∃ u ∈ B, w * (u*w*u⁻¹) ≠ (u*w*u⁻¹)*w ∧
      (shared w.support u : ℝ) < if (w.support.card : ℝ) < 24 then 2 else
        3/10*(w.support.card : ℝ) := by
  have hm := two_le_card_support_of_ne_one hne
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < w.support.card by omega)
  have hb := apply_mem_support.mpr ha
  obtain ⟨z,hz⟩ : ∃ z, z ∉ w.support := by
    by_contra! h
    have hle := Finset.card_le_card (show Finset.univ ⊆ w.support from fun t _ => h t)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have he : precision n 3 ≤ 1/100 := precision_small (by omega) (by decide)
  obtain ⟨hp,hmean⟩ := conditional_overlap (by omega : 3 ≤ n) mix
    (by unfold precision; positivity) (by linarith) ha hb hz (mem_support.mp ha).symm
  have mgn := margin (by exact_mod_cast hn : 10000 ≤ (n:ℝ))
    (by exact_mod_cast hm : 2 ≤ (w.support.card : ℝ))
    (by exact_mod_cast hs : 4*(w.support.card : ℝ) ≤ n) he
  let C : ℝ := if (w.support.card : ℝ) < 24 then 2 else 3/10*w.support.card
  have good : ∃ u ∈ B, pins a (w a) z u ∧ (shared w.support u : ℝ) < C := by
    by_contra! bad
    apply ((div_lt_iff₀ hp).mp (hmean.trans_lt mgn)).not_ge
    rw [Law.prob, ← μ.scale]
    apply μ.mono
    intro g hg
    by_cases h : pins a (w a) z g
    · rw [bit_yes h, mul_one, one_mul]
      exact bad g hg h
    rw [bit_no h, mul_zero, zero_mul]
  obtain ⟨u,hu,pinned,sml⟩ := good
  refine ⟨u, hu, ?_, sml⟩
  let v := u*w*u⁻¹
  have hv : v a = z := by
    change u (w (u.symm a)) = z
    rw [show u.symm a = a from u.symm_apply_eq.mpr pinned.1.symm, pinned.2]
  intro eq
  have e : w (v a) = v (w a) := congrArg (fun t : Perm (Fin n) => t a) eq
  rw [hv, notMem_support.mp hz] at e
  exact mem_support.mp ha (v.injective (e.symm.trans hv.symm))

/-- Outside the intersection and its two inverse images the two products agree. -/
private lemma commutator_count (w v : Perm (Fin n)) :
    ((v*w)⁻¹ * (w*v)).support.card ≤ 3*(w.support ∩ v.support).card := by
  let I := w.support ∩ v.support
  have sub : ((v*w)⁻¹ * (w*v)).support ⊆
      I ∪ I.map w.symm.toEmbedding ∪ I.map v.symm.toEmbedding := by
    intro t ht
    have ne : w (v t) ≠ v (w t) := by
      intro e
      apply mem_support.mp ht
      change (v*w).symm (w (v t)) = t
      exact (v*w).symm_apply_eq.mpr e
    simp only [Finset.mem_union, Finset.mem_map_equiv, Equiv.symm_symm]
    by_cases hw : t ∈ w.support
    · by_cases hv : t ∈ v.support
      · exact .inl (.inl (Finset.mem_inter.mpr ⟨hw,hv⟩))
      rw [notMem_support.mp hv] at ne
      exact .inl (.inr (Finset.mem_inter.mpr
        ⟨apply_mem_support.mpr hw, mem_support.mpr (Ne.symm ne)⟩))
    · rw [notMem_support.mp hw] at ne
      by_cases hv : t ∈ v.support
      · exact .inr (Finset.mem_inter.mpr ⟨mem_support.mpr ne, apply_mem_support.mpr hv⟩)
      rw [notMem_support.mp hv] at ne
      exact (ne (notMem_support.mp hw)).elim
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans
  rw [Finset.card_map, Finset.card_map]
  change I.card + I.card + I.card ≤ 3*I.card
  omega

end Small

/-- The one-step reduction of Lemma 2.2. At support below 24 it gives
a three-cycle immediately. At larger support the decrease is strict. -/
theorem small_step_sharp (hn : 10000 ≤ n) (hr : 0 ≤ r)
    (μ : Law (ball S r)) (mix : μ.Mixes (Tuples n 3) (precision n 3))
    (hw : w ∈ ball S r) (hne : w ≠ 1) (hs : 4*w.support.card ≤ n) :
    ∃ v ∈ ball S (8*r), v ≠ 1 ∧
      (w.support.card < 24 → v.support.card = 3) ∧
      (24 ≤ w.support.card → 10*v.support.card < 9*w.support.card) := by
  obtain ⟨u,hu,ne,sml⟩ := Small.choose_conjugator hn mix hne hs
  let a := u*w*u⁻¹
  let v := (a*w)⁻¹ * (w*a)
  have vn : v ≠ 1 := fun h => ne (inv_mul_eq_one.mp h).symm
  have ha : a ∈ ball S (3*r) := by
    rw [show 3*r = r+r+r by ring]
    exact mem_ball_mul (by positivity) hr (mem_ball_mul hr hr hu hw) (mem_ball_inv hu)
  have hv : v ∈ ball S (8*r) := by
    rw [show 8*r = (3*r+r)+(r+3*r) by ring]
    exact mem_ball_mul (by positivity) (by positivity)
      (mem_ball_inv (mem_ball_mul (by positivity) hr ha hw))
      (mem_ball_mul hr (by positivity) hw ha)
  have count : v.support.card ≤ 3*Small.shared w.support u := by
    have h := Small.commutator_count w a
    rw [show a.support = w.support.map u.toEmbedding from support_conj] at h
    exact h
  refine ⟨v, hv, vn, ?_, ?_⟩
  · intro low
    rw [ite_eq_left (by exact_mod_cast low : (w.support.card : ℝ) < 24)] at sml
    have hi : Small.shared w.support u < 2 := by exact_mod_cast sml
    have even : v ∈ alternatingGroup (Fin n) := by
      apply mem_alternatingGroup.mpr
      change sign ((a*w)⁻¹ * (w*a)) = 1
      rw [map_mul, map_inv, inv_mul_eq_one]
      exact (map_mul sign a w).trans ((mul_comm _ _).trans (map_mul sign w a).symm)
    have lo : 3 ≤ v.support.card := nontrivial_support (w := ⟨v, even⟩)
      (fun eq => vn (congrArg Subtype.val eq))
    omega
  · intro high
    rw [ite_eq_right (not_lt.mpr (by exact_mod_cast high : 24 ≤ (w.support.card : ℝ)))] at sml
    have hi : 10 * Small.shared w.support u < 3*w.support.card := by
      have h : 10*(Small.shared w.support u : ℝ) < 3*(w.support.card : ℝ) := by
        linarith only [sml]
      exact_mod_cast h
    omega

theorem small_step (hn : 10000 ≤ n) (hr : 0 ≤ r)
    (μ : Law (ball S r)) (mix : μ.Mixes (Tuples n 3) (precision n 3))
    (hw : w ∈ ball S r) (hne : w ≠ 1) (hs : 4*w.support.card ≤ n) :
    ∃ v ∈ ball S (8*r), v.support.card = 3 ∨ (v ≠ 1 ∧ 10*v.support.card ≤ 9*w.support.card) := by
  obtain ⟨v,hv,vn,lo,hi⟩ := small_step_sharp hn hr μ mix hw hne hs
  refine ⟨v,hv,?_⟩
  rcases lt_or_ge w.support.card 24 with m|m
  · exact .inl (lo m)
  exact .inr ⟨vn,(hi m).le⟩

#print axioms small_step_sharp
end Babai.Alt.Reading
end
