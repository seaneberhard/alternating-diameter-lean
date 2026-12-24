import Quantitative.Narrow
import Improved.Scale

/-!
# The exception for a small prime with a high valuation

An integer whose smooth part escapes the fourth power of the least
common multiple is divisible by a prime power larger than H^(5/2).
-/
noncomputable section
open Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {n t H P S p a : ℕ}

lemma bad_power (big : 1000000000000 ≤ H) (hp : p.Prime) (hle : p ≤ H) :
    1000000*(H*H) ≤ badPower H p := by
  have he : 1 ≤ Nat.log p H := Nat.le_log_of_pow_le hp.one_lt (by simpa)
  have h := Nat.lt_pow_succ_log_self hp.one_lt H
  have w : H^5 ≤ (badPower H p)^2 := by
    apply (Nat.pow_le_pow_left h.le 5).trans
    unfold badPower
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have v : (1000000*(H*H))^2 ≤ (badPower H p)^2 := by
    apply le_trans _ w
    nlinarith only [Nat.mul_le_mul_right (H^4) big]
  exact le_of_not_gt (fun hr => v.not_gt (Nat.pow_lt_pow_left hr (by decide : (2:ℕ)≠0)))

def bad (t H : ℕ) : Finset ℕ :=
  (Ioc 0 H ×ˢ Ioc 0 (t/(1000000*(H*H)))).image (fun x => badPower H x.1 * x.2)

lemma bad_count (t H : ℕ) : 1000000*H*(bad t H).card ≤ t := by
  unfold bad
  apply le_trans (Nat.mul_le_mul_left _ card_image_le)
  rw [card_product,Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.sub_zero,
    ← mul_assoc, mul_assoc 1000000 H H]
  exact Nat.mul_div_le _ _

lemma bad_mem (big : 1000000000000 ≤ H) (hp : p.Prime) (hp' : p ≤ H)
    (hd : badPower H p ∣ a) (ha : 0 < a) (ht : a ≤ t) : a ∈ bad t H := by
  obtain ⟨b,rfl⟩ := hd
  have hb : 0 < b := Nat.pos_of_mul_pos_left ha
  have h : b ≤ t/(1000000*(H*H)) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (Nat.mul_le_mul_right _ (bad_power big hp hp')).trans ht
  exact mem_image.mpr ⟨(p,b),mem_product.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hp'⟩,
    mem_Ioc.mpr ⟨hb,h⟩⟩,rfl⟩

end Diameter250.Cover
