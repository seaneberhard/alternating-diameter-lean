import Improved.Budget

/-!
# Covering all short cycles by powers of size at most n^50

The double-prime case follows the argument of
`Babai.Lengths.Data.serve_double` with membership in the double part recorded.
-/
noncomputable section
open Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {n t N H p q z a u : ℕ} {D : Finset ℕ}

lemma double_serve (d : Data H) (hu : u ∣ d.Q) (hp : p.Prime) (hq : q.Prime) (hlo : H < p)
    (hpq : p ≤ q) (hz : 0 < z) (hr : ∀ r, r.Prime → r ∣ z → q ≤ r) (hi : p*q*z ≤ N) :
    ∃ b ∈ d.double N, 0 < b ∧ u*(p*q*z) ∣ b ∧ b ≤ 2^(12*H)*N := by
  have hv : 0 < p*q*z := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hz
  have hq' := (Nat.le_of_dvd hv
    (dvd_mul_of_dvd_left (dvd_mul_left q p) z)).trans hi
  have hz' := (Nat.le_of_dvd hv (dvd_mul_left z _)).trans hi
  obtain ⟨P,hP,hP1,hP2⟩ := scale_of_prime d.dyadic hlo (hpq.trans hq')
  obtain ⟨S,hS,hS1,hS2⟩ := scale_of_prime d.dyadic (hlo.trans_le hpq) hq'
  obtain ⟨b,hb,hb0,hpb,hb'⟩ := d.cover P (in_scales.mp hP).1 p hp hP1 hP2
  obtain ⟨c,hc,hc0,hqc,hc'⟩ := d.cover S (in_scales.mp hS).1 q hq hS1 hS2
  have hps := scale_order (in_scales.mp hP).2.2 (in_scales.mp hS).2.2 hP1 hS2 hpq
  have ht : (P,z) ∈ pairs N H S := in_pairs.mpr
    ⟨hP,⟨hz,hz'⟩,hps,fun r h hd => hS1.trans_le (hr r h hd),
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hP1.le hS1.le)).trans hi⟩
  have he : d.Q*z*b*c ∈ d.double N := mem_biUnion.mpr
    ⟨S,hS,mem_biUnion.mpr ⟨(P,z),ht,mem_image.mpr
      ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,rfl⟩⟩⟩
  refine ⟨_,he,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos d.Qpos hz) hb0) hc0,?_,?_⟩
  · rw [show d.Q*z*b*c = d.Q*(b*c*z) by ring]
    exact mul_dvd_mul hu (mul_dvd_mul (mul_dvd_mul hpb hqc) dvd_rfl)
  · refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right z d.Qle) hb') hc').trans ?_
    apply le_trans _ (Nat.mul_le_mul_left _ hi)
    rw [show 12*H=8*H+2*H+2*H by ring,pow_add,pow_add]
    exact le_of_eq (by ring)

def allModuli (d : Data H) (D : Finset ℕ) (t : ℕ) :=
  insert d.Q ((bad t H ∪ D.image (fun b => d.Q*b)) ∪ d.double t)

lemma serve (hn : Room n) (ht : Range n t) (hh : Cut n H) (d : Data H)
    (hd : Single n t D) (ha : 0 < a) (hN : a ≤ t) :
    ∃ b ∈ allModuli d D t, 0 < b ∧ a ∣ b ∧ b ≤ n^50 := by
  have hpos : 0 < n := by have := hn.size; omega
  obtain ⟨c1,c2⟩ := hh.cost hn
  obtain ⟨u,v,hu,hv,hs,hr,he⟩ := smooth_rough H ha
  have hlo : v ≤ t := (Nat.le_mul_of_pos_left v hu).trans (he.le.trans hN)
  by_cases hbad : ¬ u ∣ d.Q
  · obtain ⟨p,hp,hp',hd⟩ := bad_dvd d.powers d.pos hu hs hbad
    have ht' : badPower H p ∣ a := he ▸ dvd_mul_of_dvd_left hd v
    have hl := bad_mem hh.big hp hp' ht' ha hN
    exact ⟨a,mem_insert_of_mem (mem_union_left _ (mem_union_left _ hl)),
      ha,dvd_rfl,(hN.trans ht.le).trans (le_self_pow₀ hpos (by decide))⟩
  have hu' := not_not.mp hbad
  rw [←he]
  by_cases h1 : v=1
  · rw [h1,mul_one]
    exact ⟨_,mem_insert_self _ _,d.Qpos,hu',
      (d.Qle.trans c1).trans (Nat.pow_le_pow_right hpos (by decide))⟩
  by_cases h2 : v.Prime
  · obtain ⟨b,hb,hb0,hb1,hb2⟩ := hd v h2 hlo
    have hi : d.Q * b ∈ D.image (fun b => d.Q*b) := mem_image_of_mem _ hb
    refine ⟨_,mem_insert_of_mem (mem_union_left _ (mem_union_right _ hi)),
      Nat.mul_pos d.Qpos hb0,mul_dvd_mul hu' hb1,?_⟩
    apply le_trans (Nat.mul_le_mul (d.Qle.trans c1)
      (hb2.trans (Nat.mul_le_mul_left _ (hlo.trans ht.le))))
    rw [←pow_succ,←pow_add]
    exact Nat.pow_le_pow_right hpos (by decide)
  obtain ⟨p,q,z,hp,hq,hH,hpq,hz,hr',hz'⟩ := two_primes hv h1 h2 hr
  rw [←hz']
  obtain ⟨b,hb,hb0,hb1,hb2⟩ := double_serve d hu' hp hq hH hpq hz hr' (hz'.le.trans hlo)
  refine ⟨_,mem_insert_of_mem (mem_union_right _ hb),hb0,hb1,hb2.trans ?_⟩
  rw [show (50:ℕ)=49+1 by decide,pow_succ]
  exact Nat.mul_le_mul c2 ht.le

lemma count (hn : Room n) (ht : Range n t) (hh : Cut n H) {d : Data H}
    (hd : Efficient d) (hD : log (n:ℝ)*D.card ≤ log (n:ℝ)+94/1000*t) :
    log (n:ℝ)*(allModuli d D t).card ≤ 31/100 * t := by
  have hc : (allModuli d D t).card ≤
      (bad t H).card + D.card + (d.double t).card + 1 := by
    unfold allModuli
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_left card_image_le _
  have hc' : ((allModuli d D t).card:ℝ) ≤
      (bad t H).card + (D.card:ℝ) + (d.double t).card + 1 := by exact_mod_cast hc
  have hl : 200*log (n:ℝ) ≤ t := by nlinarith only [hn.L, ht.big,hn.plus]
  linarith only [mul_le_mul_of_nonneg_left hc' hn.plus.le,
    hl,hD,bad_budget hh t,double_budget hn ht hh hd,Nat.cast_nonneg (α:=ℝ) t]

theorem cover (hn : Room n) (ht : Range n t) :
    ∃ U : Finset ℕ, log (n:ℝ)*U.card ≤ 31/100 * t ∧
      (∀ b ∈ U, 0 < b ∧ b ≤ n^50) ∧
      ∀ a, 0 < a → a ≤ t → ∃ b ∈ U, a ∣ b := by
  obtain ⟨H,hh⟩ := cut_exists hn
  obtain ⟨d,hd⟩ := efficient_data hh.dyadic
  obtain ⟨D,hD,hb⟩ := single_batch hn t
  refine ⟨(allModuli d D t).filter (fun b => 0 < b ∧ b ≤ n^50),?_,
    fun _ h => (mem_filter.mp h).2,?_⟩
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) hn.plus.le).trans
      (count hn ht hh hd hD)
  · intro a ha ha'
    obtain ⟨b,hb,hb0,hb1,hb2⟩ := serve hn ht hh d hb ha ha'
    exact ⟨b,mem_filter.mpr ⟨hb,hb0,hb2⟩,hb1⟩

end Diameter250.Cover
