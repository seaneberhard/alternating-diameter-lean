import Improved.SlotPrice

/-!
# Covering every short period by powers after the preliminary power

The prime factors up to H are absorbed in a common modulus, except
for very high valuations. For the remaining part one or two consecutive
batches suffice, with the cofactor included in the latter case.
-/
noncomputable section
open Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {n t H A p q z a d B N : ℕ}

lemma serve (hn : Room n) (ht : Range n t) (hh : Cut n H A)
    (bp : 0 < B) (hprice : (B:ℝ)*t ≤ (n:ℝ)^(805/1000:ℝ))
    (hcap : capN n / B ≤ N) (room : n ≤ N)
    (dp : 0 < d) (ds : d ≤ 2^(2*H)) (dv : CoversPowers H d)
    (ha : 0 < a) (hN : a ≤ t) :
    ∃ b ∈ moduli (d^4) H A t, 0 < b ∧ a ∣ b ∧ b ≤ N := by
  have cap := hh.cost hn ht bp hprice hcap
  have ap := hh.pos hn
  have qp : 0 < d^4 := by positivity
  have qs : d^4 ≤ 2^(8*H) := by
    apply (Nat.pow_le_pow_left ds 4).trans
    rw [←pow_mul,show 2*H*4=8*H by ring]
  obtain ⟨u,v,hu,hv,hs,hr,he⟩ := smooth_rough H ha
  have hlo : v ≤ t := (Nat.le_mul_of_pos_left v hu).trans (he.le.trans hN)
  by_cases hbad : ¬ u ∣ d^4
  · obtain ⟨p,hp,hp',hd⟩ := bad_dvd dv dp hu hs hbad
    have ht' : badPower H p ∣ a := he ▸ dvd_mul_of_dvd_left hd v
    have hl := bad_mem hh.big hp hp' ht' ha hN
    exact ⟨a,mem_insert_of_mem (mem_union_left _ (mem_union_left _ hl)),
      ha,dvd_rfl,(hN.trans ht.le).trans room⟩
  have hu' := not_not.mp hbad
  rw [←he]
  by_cases h1 : v=1
  · rw [h1,mul_one]
    exact ⟨_,mem_insert_self _ _,qp,hu',qs.trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 4^(2*fee A))).trans
        ((Nat.le_mul_of_pos_right _ ht.pos).trans cap))⟩
  by_cases h2 : v.Prime
  · have pa : 0 < 2*A := by positivity
    obtain ⟨bp,bd,bs⟩ := serve_batch pa h2 hlo
    have inS : d^4 * batch (2*A) t (slot (2*A) v) ∈ solo (d^4) A t :=
      mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (slot_small pa hv hlo)),rfl⟩
    refine ⟨_,mem_insert_of_mem (mem_union_left _ (mem_union_right _ inS)),
      Nat.mul_pos qp bp,mul_dvd_mul hu' bd,?_⟩
    apply le_trans _ cap
    rw [mul_assoc]
    exact Nat.mul_le_mul qs (bs.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (fee_twice A)) hlo))
  obtain ⟨p,q,z,hp,hq,hH,hpq,hz,hr',hz'⟩ := two_primes hv h1 h2 hr
  rw [←hz']
  have size := hz'.le.trans hlo
  have pq : p*q ≤ t := (Nat.le_mul_of_pos_right _ hz).trans size
  obtain ⟨pb,pd,ps⟩ := serve_batch ap hp ((Nat.le_mul_of_pos_right _ hq.pos).trans pq)
  obtain ⟨qb,qd,qs'⟩ := serve_batch ap hq ((Nat.le_mul_of_pos_left _ hp.pos).trans pq)
  have served := slot_case (Q:=d^4) hh.dyadic.pos ap hH hpq hz hr' size
  refine ⟨_,mem_insert_of_mem (mem_union_right _ served),?_,?_,?_⟩
  · exact Nat.mul_pos qp (Nat.mul_pos (Nat.mul_pos pb qb) hz)
  · exact mul_dvd_mul hu' (mul_dvd_mul (mul_dvd_mul pd qd) dvd_rfl)
  apply (Nat.mul_le_mul qs (Nat.mul_le_mul_right z (Nat.mul_le_mul ps qs'))).trans
  apply le_trans _ cap
  apply le_trans _ (Nat.mul_le_mul_left _ size)
  rw [show 2*fee A=fee A+fee A by omega,pow_add]
  exact le_of_eq (by ring)

theorem cover (hn : Room n) (e : Enough n) (ht : Range n t)
    (bp : 0 < B) (hprice : (B:ℝ)*t ≤ (n:ℝ)^(805/1000:ℝ))
    (hcap : capN n / B ≤ N) (room : n ≤ N) :
    ∃ U : Finset ℕ, log (n:ℝ)^2*U.card ≤
      956/1000*t*log n + 359/100*t*(1+log (t:ℝ)) ∧
      (∀ b ∈ U, 0 < b ∧ b ≤ N) ∧
      ∀ a, 0 < a → a ≤ t → ∃ b ∈ U, a ∣ b := by
  obtain ⟨H,A,hh⟩ := cut_exists hn e
  obtain ⟨d,dp,ds,dv⟩ := cover_exists hh.dyadic
  refine ⟨(moduli (d^4) H A t).filter (fun b => 0 < b ∧ b ≤ N),?_,
    fun _ h => (mem_filter.mp h).2,?_⟩
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg _)).trans
      (count hn ht hh _)
  · intro a ha ha'
    obtain ⟨b,hb,hb0,hb1,hb2⟩ := serve hn ht hh bp hprice hcap room dp ds dv ha ha'
    exact ⟨b,mem_filter.mpr ⟨hb,hb0,hb2⟩,hb1⟩

end Diameter250.Cover
