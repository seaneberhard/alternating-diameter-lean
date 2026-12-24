import Improved.BackPrice

/-!
# Few matches with overlapping endpoints

Only returns to the entire first list could create overlaps. The bound
for returns of prescribed positions is paid before the second random
permutation is sampled.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
open Classical
variable {n k q j m t : ℕ} {u : A n} {T D U : Finset (Fin n)}
  {B : Finset (A n)} {μ : Babai.Law B} {R : Finset (Fin n × Fin n)}

lemma overlap_price (hn : Room n) (size : (t:ℝ)*j ≤ 5*log (n:ℝ)*(n:ℝ)^2) :
    (t:ℝ)^32 * (((n:ℝ)^(3/2:ℝ))⁻¹ *
      ((j:ℝ)^32 * ((1+(n:ℝ)⁻¹) * (n.descFactorial 64:ℝ)⁻¹))) ≤ 1/(10000*n) := by
  have p := hn.pos
  have lp := hn.plus
  have l := hn.long
  have gap : 200*32 ≤ n := by have := hn.size;omega
  have f := falling (q:=32) gap
  have pos : 0 < (n.descFactorial 64:ℝ) := lt_of_lt_of_le (by positivity) f
  have small : 20000*(6*log (n:ℝ))^32 ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [mul_pow,←mul_assoc]
    calc
      _ ≤ (log (n:ℝ))^8 * (log (n:ℝ))^32 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by linarith only [l] : 20000 * (6:ℝ)^32 ≤ log (n:ℝ)).trans
          (le_self_pow₀ (by linarith only [l]) (by decide))
      _ ≤ _ := by
        rw [←pow_add,show (8:ℕ)+32=10*4 by decide,pow_mul]
        apply (pow_le_pow_left₀ (by positivity) hn.spare 4).trans
        rw [←rpow_mul_natCast p.le]
        exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have big : ((t:ℝ)*j)^32 ≤ (6*log (n:ℝ))^32*(n.descFactorial 64:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left f (by positivity))
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact size.trans (by linarith only [mul_nonneg lp.le (sq_nonneg (n:ℝ))])
  rw [mul_pow] at big
  have y : 0 < (n:ℝ)^(3/2:ℝ) := by positivity
  have d : 20000*((6*log (n:ℝ))^32)*(n:ℝ) ≤ (n:ℝ)^(3/2:ℝ) := by
    apply (mul_le_mul_of_nonneg_right small p.le).trans
    rw [←rpow_add_one p.ne']
    norm_num
  rw [le_div_iff₀ (by positivity)]
  have a : 1+(n:ℝ)⁻¹ ≤ 2 := by linarith only [inv_le_one_of_one_le₀ hn.one.le]
  refine le_trans (b := (10000*(1+(n:ℝ)⁻¹) * (t:ℝ)^32 * (j:ℝ)^32 * n) /
      ((n:ℝ)^(3/2:ℝ)*(n.descFactorial 64:ℝ))) ?_ ?_
  · exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)
  rw [div_le_one (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a
      (show 0 ≤ (t:ℝ)^32 * j^32 * n by positivity),
    mul_le_mul_of_nonneg_right big p.le,mul_le_mul_of_nonneg_right d pos.le]

namespace Draw

def overlap (T : Finset (Fin n)) (R : Finset (Fin n × Fin n)) (f : Perm (Fin n))
    (b u : A n) (W V : A n) :=
  (matchesOn T R f (b*signal u W).val V).filter fun z =>
       (b*signal u W).val z ∈ T.map f.toEmbedding

variable (h : Draw μ m t q)
include h

lemma rare_overlap (ht : T.card = t) (hm : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ))
    (hu : (fixed u).card = m) (f : Perm (Fin n)) (b : A n)
    (size : (t:ℝ)*R.card ≤ 5*log (n:ℝ)*(n:ℝ)^2) :
    (μ.independent μ).prob (fun p => 3*32 ≤ (overlap T R f b u p.1 p.2).card)
      ≤ 1/(10000*(n:ℝ)) := by
  let D := (T.map f.toEmbedding).map b.val.symm.toEmbedding
  have hd : D.card = t := by simp [D,ht]
  let F := fun (I : Finset (Fin n)) (p : A n × A n) =>
    returnsTo u I D p.1 ∧ Uncrossed f (b*signal u p.1).val I ∧
      matched (fun V : A n => V) f (b*signal u p.1).val R I p.2
  have c : ((T.powersetCard 32).card:ℝ) ≤ (t:ℝ)^32 := by
    rw [card_powersetCard,ht]
    exact_mod_cast Nat.choose_le_pow t 32
  apply le_trans _ (overlap_price h.trial.room size)
  apply le_trans _ (mul_le_mul_of_nonneg_right c (by positivity))
  refine (μ.independent μ).union_bound _ F ?_ ?_
  · rintro ⟨W,V⟩ _ e
    have no (x) (hx : x ∈ overlap T R f b u W V) :
        f x ≠ (b*signal u W).val x := (mem_filter.mp (mem_filter.mp hx).1).2.1
    obtain ⟨I,hi,ic,unc⟩ := uncross no e
    have sub : I ⊆ matchesOn T R f (b*signal u W).val V := hi.trans (filter_subset _ _)
    refine ⟨I,mem_powersetCard.mpr ⟨sub.trans (filter_subset _ _),ic⟩,?_,unc,
      fun x hx => (mem_filter.mp (sub hx)).2.2⟩
    intro x hx
    exact mem_map.mpr ⟨_,(mem_filter.mp (hi hx)).2,b.val.symm_apply_apply _⟩
  intro I hi
  have ic := (mem_powersetCard.mp hi).2
  let M := (R.card:ℝ)^32 * ((1+(n:ℝ)⁻¹) * (n.descFactorial 64:ℝ)⁻¹)
  have mp : 0 ≤ M := by unfold M;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.return_small hm hu ic hd) mp)
  rw [Babai.Law.independent_prob,mul_comm _ M,Babai.Law.prob,←μ.scale]
  apply μ.mono
  intro W _
  have z : ∀ (P : A n → Prop), (∀ v, ¬ P v) → μ.prob P ≤ 0 := by
    intro P hp
    exact μ.cap _ _ (fun v _ => (bit_no (hp v)).le)
  by_cases e : returnsTo u I D W
  · rw [bit_yes e,mul_one]
    by_cases c : Uncrossed f (b*signal u W).val I
    · have r := h.trial.repeats
      exact le_trans (μ.prob_mono fun _ _ a => a.2.2)
        (h.spread.matches (by positivity) (by omega) ic c R)
    exact (z _ (fun _ a => c a.2.1)).trans mp
  rw [bit_no e,mul_zero]
  exact z _ (fun _ a => e a.1)

end Draw
end Diameter250.Code
