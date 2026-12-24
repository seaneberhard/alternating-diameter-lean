import Improved.Exit

/-!
# An inexpensive reduction to a 3-cycle

The 9/10 decrease in support was chosen to handle every support size,
including very small ones. Above 100, the very same calculation gives
81/100. We only use the older estimate for the last bounded range.
-/
noncomputable section
open Real Vtlean.NonVN Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Local
variable {n : ℕ} {S : Finset (A n)} {r s : ℝ} {w : A n} {x y z : Fin n}

lemma margin {N m P : ℝ} (hn : 10000 ≤ N) (hm : 100 ≤ m) (hs : 4*m ≤ N) (hp : 0 < P) :
    m * (m * ((1+1/100) * ((N-2)*P)⁻¹)) <
      (27/100*m-1) * ((1-1/100) * P⁻¹) := by
  have haux : 101*m^2 < (27/100*m-1) * (99*(N-2)) := by
    have ha : 26/100*m ≤ 27/100*m-1 := by linarith
    have hb : 395*m ≤ 99*(N-2) := by linarith
    nlinarith only [mul_le_mul ha hb (by linarith) (by linarith),sq_pos_of_pos (by linarith : 0 < m)]
  have h' : 0 < N-2 := by linarith
  field_simp
  linarith only [haux]

lemma match_two {F : Finset (Fin n)} (hn : 10000 ≤ n) (hm : 100 ≤ F.card)
    (hs : 4*F.card ≤ n) (hl : Level S r 3)
    (hx : x ∈ F) (hz : z ∉ F) (hxy : x ≠ y) :
    ∃ u ∈ ball S r, u.val x = x ∧ u.val y = z ∧
      extra ((F.erase x).erase y) (F.erase x) x y z u < 27/100*F.card-1 := by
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
  have hm' : (100:ℝ) ≤ F.card := by exact_mod_cast hm
  have hs' : 4*(F.card:ℝ) ≤ n := by exact_mod_cast hs
  have hc : (0:ℝ) < n.descFactorial 2 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have he : (n.descFactorial 3:ℝ) = ((n:ℝ)-2)*n.descFactorial 2 := by
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
  have hlt : μ.mean (extra T U x y z) < (27/100*F.card-1)*μ.mean (event₂ x y x z) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hp (by linarith))
    apply lt_of_le_of_lt hu
    rw [he]
    have hpos : 0 < (n:ℝ)-2 := by linarith
    exact lt_of_le_of_lt (mul_le_mul htt (mul_le_mul_of_nonneg_right htu (by positivity))
      (by positivity) (by positivity)) (margin hn' hm' hs' hc)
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

theorem tiny_overlap (hn : 10000 ≤ n) (hm : 100 ≤ (moved w).card)
    (hs : 4*(moved w).card ≤ n) (hl : Level S r 3) :
    ∃ u ∈ ball S r, w*(u*w*u⁻¹) ≠ u*w*u⁻¹*w ∧
      100*(moved w ∩ moved (u*w*u⁻¹)).card < 27*(moved w).card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (moved w).card by omega)
  obtain ⟨z,hz⟩ : ∃ z, z ∉ moved w := by
    by_contra! h
    have hu := Finset.card_le_card (show Finset.univ ⊆ moved w from fun z _ => h z)
    rw [Finset.card_univ,Fintype.card_fin] at hu
    omega
  obtain ⟨u,hu,hx',hy',he⟩ := match_two hn hm hs hl hx hz (mem_support.mp hx).symm
  refine ⟨u,hu,noncommuting_conjugate hx hz hx' hy',?_⟩
  rw [moved_conj]
  have hcount := overlap_count hz hx' hy'
  have hlt : 100*((moved w ∩ (moved w).map u.val.toEmbedding).card:ℝ) <
      27*((moved w).card:ℝ) := by linarith only [hcount,he]
  exact_mod_cast hlt


lemma tiny_word (hn : 10000 ≤ n) (hm : 100 ≤ (moved w).card)
    (hs : 4*(moved w).card ≤ n) (hl : Level S s 3)
    (hr : 0 ≤ r) (hs0 : 0 ≤ s) (hw : w ∈ ball S r) :
    ∃ v ∈ ball S (4*(r+s)), v ≠ 1 ∧ 100*(moved v).card < 81*(moved w).card := by
  obtain ⟨u,hu,hne,hcount⟩ := tiny_overlap hn hm hs hl
  let a := u*w*u⁻¹
  have ha := conjugate_length hr hs0 hw hu
  have hsw := switch_length hr (by positivity : 0 ≤ r+2*s) hw ha
  rw [show 2*r+2*(r+2*s) = 4*(r+s) by ring] at hsw
  refine ⟨switch w a,hsw,switch_nontrivial hne,?_⟩
  linarith only [switch_support w a,hcount]

lemma tiny_price {m m' : ℕ} (hm : 100*m' < 81*m) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (m':ℝ)^7*(4*(r+s)+2*s) ≤ (m:ℝ)^7*(r+2*s) := by
  have hm' : 100*(m':ℝ) < 81*(m:ℝ) := by exact_mod_cast hm
  have hp : (m':ℝ) ≤ (81/100:ℝ)*m := by linarith
  have h7 : 4*(m':ℝ)^7 ≤ (m:ℝ)^7 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m') hp 7
    rw [mul_pow] at h
    linarith only [h, show (0:ℝ) ≤ (m:ℝ)^7 by positivity]
  calc
    _ ≤ (m':ℝ)^7*(4*(r+2*s)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4*(m':ℝ)^7*(r+2*s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 (by positivity)

theorem fast_cycle (hn : 10000 ≤ n) (hl : Level S s 3) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1) (hsmall : 4*(moved w).card ≤ n) :
    ∃ v ∈ ball S (100^9*((moved w).card ^ 7 * (r+2*s))), (moved v).card = 3 := by
  induction w using WellFounded.induction (measure (fun v : A n => (moved v).card)).wf
      generalizing r with
  | h w ih =>
    rcases le_total (moved w).card 100 with done | hm
    · obtain ⟨v,hv,h3⟩ := cycle_of_small hn hl hs hr hw hne hsmall
      refine ⟨v,ball_mono ?_ hv,h3⟩
      rw [show (16:ℕ)=9+7 by decide,pow_add,mul_assoc]
      have e : ((moved w).card:ℝ) ≤ 100 := by exact_mod_cast done
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 9) (by positivity)
    obtain ⟨u,hu,hu',hc⟩ := tiny_word hn hm hsmall hl hr hs hw
    have hlt : (moved u).card < (moved w).card := by omega
    obtain ⟨v,hv,hc'⟩ := ih u hlt (by positivity) hu hu' (by omega)
    exact ⟨v,ball_mono (mul_le_mul_of_nonneg_left (tiny_price hc hr hs) (by positivity)) hv,hc'⟩

end Diameter250.Local
