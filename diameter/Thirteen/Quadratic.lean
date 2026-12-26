import Improved.Local

/-! The quadratic small-support estimate from Section 2. -/
noncomputable section
open Real Vtlean.NonVN Babai.Alt Equiv Equiv.Perm
namespace Diameter250.XIII
variable {n : ℕ} {S : Finset (A n)} {r s : ℝ} {w : A n} {x y z : Fin n}

private lemma quadratic_margin {N m P : ℝ} (hn : 10000 ≤ N) (hm : 0 < m) (hp : 0 < P) :
    m * (m * ((1+1/100) * ((N-2)*P)⁻¹)) <
      (103/100*m^2/N) * ((1-1/100) * P⁻¹) := by
  have hN : 0 < N := by linarith
  have h' : 0 < N-2 := by linarith
  have hc : (1+1/100) * ((N-2)*P)⁻¹ < (103/100/N) * ((1-1/100) * P⁻¹) := by
    field_simp
    linarith only [hn]
  calc
    _ < m * (m * ((103/100/N) * ((1-1/100) * P⁻¹))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hc hm) hm
    _ = _ := by ring

private lemma quadratic_match {F : Finset (Fin n)} (hn : 10000 ≤ n) (hl : Level S r 3)
    (hx : x ∈ F) (hz : z ∉ F) (hxy : x ≠ y) :
    ∃ u ∈ ball S r, u.val x = x ∧ u.val y = z ∧
      extra ((F.erase x).erase y) (F.erase x) x y z u < (103/100:ℝ)*(F.card:ℝ)^2/n := by
  let U := F.erase x
  let T := U.erase y
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hT : ∀ t ∈ T, x ≠ t ∧ y ≠ t := by
    intro t ht
    have h := Finset.mem_erase.mp ht
    exact ⟨(Finset.mem_erase.mp h.2).1.symm,h.1.symm⟩
  have hU : ∀ t ∈ U, x ≠ t ∧ z ≠ t := by
    intro t ht
    have h := Finset.mem_erase.mp ht
    exact ⟨h.1.symm,fun e => hz (e.symm ▸ h.2)⟩
  obtain ⟨hk,μ,hμ⟩ := hl
  have h3 := hμ.weaken (precision_small (by omega) (by decide))
  have h2 := marginal h3 hk (by decide : 2 ≤ 3)
  have hp := pair_lower h2 hxy hxz
  have hu := extra_bound h3 hxy hxz hT hU
  have htu : (U.card:ℝ) ≤ F.card := Nat.cast_le.mpr
    (Finset.card_le_card (Finset.erase_subset _ _))
  have htt : (T.card:ℝ) ≤ F.card :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) htu
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,hx⟩)
  have hc : (0:ℝ) < n.descFactorial 2 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have he : (n.descFactorial 3:ℝ) = ((n:ℝ)-2)*n.descFactorial 2 := by
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
  have hlt : μ.mean (extra T U x y z) < ((103/100:ℝ)*(F.card:ℝ)^2/n)*μ.mean (event₂ x y x z) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hp (by positivity))
    apply lt_of_le_of_lt hu
    rw [he]
    have hpos : 0 < (n:ℝ)-2 := by linarith
    exact lt_of_le_of_lt (mul_le_mul htt (mul_le_mul_of_nonneg_right htu (by positivity))
      (by positivity) (by positivity)) (quadratic_margin hn' hm' hc)
  by_contra! bad
  apply hlt.not_ge
  rw [←smul_eq_mul,←map_smul]
  apply μ.mono
  intro g hg
  rw [Pi.smul_apply,smul_eq_mul,event₂]
  split
  · rename_i h
    rw [mul_one]
    exact bad g hg h.1 h.2
  · rw [mul_zero]
    exact extra_nonneg _ _ _

theorem quadratic_word (hn : 10000 ≤ n) (law : Level S s 3) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (few : 4*(moved w).card ≤ n) :
    ∃ v ∈ ball S (4*(r+s)), v ≠ 1 ∧
      ((moved v).card:ℝ) < 3 + (309/100:ℝ)*((moved w).card:ℝ)^2/n := by
  obtain ⟨x,hx⟩ := exists_moved ne
  obtain ⟨z,hz⟩ : ∃ z, z ∉ moved w := by
    by_contra! h
    have hu := Finset.card_le_card (show Finset.univ ⊆ moved w from fun z _ => h z)
    rw [Finset.card_univ,Fintype.card_fin] at hu
    omega
  obtain ⟨u,hu,hx',hy',he⟩ := quadratic_match hn law hx hz (mem_support.mp hx).symm
  let a := u*w*u⁻¹
  have ha := conjugate_length hr hs hw hu
  have hsw := switch_length hr (by positivity : 0 ≤ r+2*s) hw ha
  rw [show 2*r+2*(r+2*s) = 4*(r+s) by ring] at hsw
  refine ⟨switch w a,hsw,switch_nontrivial (noncommuting_conjugate hx hz hx' hy'),?_⟩
  have hI : ((moved w ∩ moved a).card:ℝ) < 1 + (103/100:ℝ)*((moved w).card:ℝ)^2/n := by
    dsimp only [a]
    rw [moved_conj]
    have hcount := overlap_count hz hx' hy'
    linarith only [hcount,he]
  calc
    _ ≤ 3*((moved w ∩ moved a).card:ℝ) := by exact_mod_cast switch_support w a
    _ < 3*(1 + (103/100:ℝ)*((moved w).card:ℝ)^2/n) :=
      mul_lt_mul_of_pos_left hI (by norm_num)
    _ = _ := by ring

end Diameter250.XIII
