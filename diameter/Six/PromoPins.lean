import Six.MomentTraining
import Faster.Batch

/-! Two independent masks and the first-block success event, paper.tex
781–798 and 3076. -/

noncomputable section
namespace Six.PromoPins

open Real Finset Babai Babai.Alt Babai.Alt.Reading.Thirteen
open Six.MomentTrace Six.MomentTraining Six.MomentCheapRow
open scoped Classical

set_option maxHeartbeats 200000

variable {n i j k h q : ℕ} {F : Finset (Fin n)} {E : Finset (A n)}
  {ν : Babai.Law E}


private theorem eps_quarter (s : MomentRates.Scale n F.card i k h q) :
    eps n k ≤ 1/4 := by
  have bk : (200000:ℝ) ≤ k := by exact_mod_cast s.big
  have n4 : (4:ℝ) ≤ n := by
    exact_mod_cast (show 4 ≤ n by have := s.big; have := s.room; omega)
  calc
    _ ≤ (n:ℝ)^(-(1:ℝ)) := rpow_le_rpow_of_exponent_le s.one (by linarith only [bk])
    _ ≤ _ := by rw [rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) n4

private theorem enough (s : MomentRates.Scale n F.card i k h q) :
    4 * (i:ℝ)^2 * C₁ ≤ F.card := by
  have hi : (i:ℝ) ≤ (n:ℝ)^(162/10000:ℝ) := (Nat.cast_le.mpr s.i_le).trans s.small
  calc
    _ ≤ ((n:ℝ)^(162/10000:ℝ))^2 * ((n:ℝ)^(1/100000:ℝ))^121 := by
      rw [mul_comm 4, mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi 2)
        ((by norm_num [C₁] : (4:ℝ)* C₁ ≤ 10^121).trans
          (pow_le_pow_left₀ (by norm_num) s.huge 121)) (by unfold C₁; positivity) (by positivity)
    _ ≤ _ := by
      rw [← rpow_mul_natCast s.pos.le, ← rpow_mul_natCast s.pos.le, ← rpow_add s.pos]
      exact (rpow_le_rpow_of_exponent_le s.one (by norm_num)).trans s.many

private theorem three {N : ℕ} (hp : 0 < (N:ℝ)) (hd : 4 * (i:ℝ)^2 ≤ N) :
    3/4 * (N:ℝ)^i ≤ slots N i := by
  have h : 4 * i^2 ≤ N := by exact_mod_cast hd
  refine le_trans ?_ (falling_lower hp (by nlinarith : i ≤ N))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hf : (i:ℝ)^2 / N ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith only [hd])
  linarith only [hf]

theorem lower_pin (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (Y : Tuples n i)
    (G : Finset (Fin n)) (hd : (F.card:ℝ) ≤ G.card * C₁) :
    ((F.card:ℝ)/n)^i / (2 * C₁^i) ≤ ν.prob (pin Y G) := by
  have big := s.big
  have room := s.room
  have ii := s.i_le
  have cp : 0 < C₁ := by norm_num [C₁]
  have gp : (0:ℝ) < G.card :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr s.fpos).trans_le hd) cp.le
  have allow : 4 * (i:ℝ)^2 ≤ G.card := le_of_mul_le_mul_right ((enough s).trans hd) cp
  have keep := three gp allow
  have sp := slots_pos (show i ≤ n by omega)
  have he := eps_quarter s
  refine le_trans ?_ (pin_cost Y G (Babai.Alt.marginal hm (by omega) (by omega))).1
  have hp := s.pos
  calc
    _ ≤ (1/2:ℝ) * ((G.card:ℝ)^i * (slots n i)⁻¹) := by
      rw [div_pow, show ((F.card:ℝ)^i / (n:ℝ)^i) / (2 * C₁^i) =
          1/2 * ((F.card:ℝ)^i / C₁^i * ((n:ℝ)^i)⁻¹) by field_simp]
      have h := pow_le_pow_left₀ (by positivity) hd i
      rw [mul_pow] at h
      have hf : (F.card:ℝ)^i / C₁^i ≤ (G.card:ℝ)^i := (div_le_iff₀ (by positivity)).mpr h
      have lo := mul_le_mul hf (inv_anti₀ sp (slots_le n i)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left lo (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (show (1/2:ℝ)*(G.card:ℝ)^i ≤ slots G.card i * (1-eps n k) from ?_) (inv_nonneg.mpr sp.le)
        |>.trans_eq (mul_assoc _ _ _))
      · exact le_rfl
      · refine le_trans ?_ (mul_le_mul keep (show (3:ℝ)/4 ≤ 1-eps n k by linarith only [he])
          (by norm_num) (by unfold slots; positivity))
        linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) G.card) i]

theorem upper_pin (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (Y : Tuples n i) :
    ν.prob (pin Y F) ≤ 2 * ((F.card:ℝ)/n)^i := by
  have big := s.big
  have room := s.room
  have ii := s.i_le
  have hf : 4*(i:ℝ)^2 ≤ F.card := le_trans (le_mul_of_one_le_right
    (by positivity) (by norm_num [C₁] : 1 ≤ C₁)) (enough s)
  have keep := three s.pos (hf.trans (Nat.cast_le.mpr s.fit))
  have sp := slots_pos (show i ≤ n by omega)
  have he := eps_quarter s
  have hp := s.pos
  refine (pin_cost Y F (Babai.Alt.marginal hm (by omega) (by omega))).2.trans ?_
  rw [← mul_assoc, ← div_eq_mul_inv, div_pow, ← mul_div_assoc, div_le_div_iff₀ sp (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (slots_le F.card i) (show 1 + eps n k ≤ 5/4 by linarith only [he])
      (by unfold eps; positivity) (by positivity)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left keep (by positivity))
  linarith only [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) F.card) i)
    (pow_nonneg hp.le i)]

abbrev Mask (n j : ℕ) := A n × Tuples n j

def pass (G : Finset (Fin n)) (P : Tuples n (i+j)) (z : Mask n j) (v : A n) :=
  pin (v⁻¹ • (cut i j P).1) G z.1 ∧ v⁻¹ • (cut i j P).2 = z.2

lemma pass_iff (G : Finset (Fin n)) (P : Tuples n (i+j)) (z : Mask n j) (v : A n) :
    pass G P z v ↔ v⁻¹ • P ∈ MomentTrace.event G z.1 z.2 i := by
  simp only [pass, MomentTrace.event, mem_filter, mem_univ, true_and,
    MomentMarkers.labels, mem_map, forall_exists_index]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h',fun x l hl => ?_⟩
    rw [← hl]
    exact h l
  · rintro ⟨h,h'⟩
    exact ⟨fun l => h' _ l rfl, h⟩

variable (ν : Babai.Law E) (hj : j ≤ n)

def second (hj : j ≤ n) : Babai.Law (univ : Finset (Tuples n j)) :=
  Babai.Law.uniform ⟨Fin.castLEEmb hj,mem_univ _⟩

def masks (hj : j ≤ n) : Babai.Law (E ×ˢ (univ : Finset (Tuples n j))) :=
  ν.independent (second hj)

theorem project (f : A n → Tuples n j → ℝ) :
    (masks ν hj).mean (fun z => f z.1 z.2) =
      (∑ R : Tuples n j, ∑ v ∈ E, ν.weight v * f v R) / (n.descFactorial j:ℝ) := by
  refine (ν.swap (second hj) f).trans ?_
  simp_rw [ν.weighted]
  rw [div_eq_inv_mul, ← tuple_card]
  rfl

theorem pass_prob (P : Tuples n (i+j)) (G : Finset (Fin n)) (v : A n) :
    (masks ν hj).prob (fun z => pass G P z v) =
      ν.prob (pin (v⁻¹ • (cut i j P).1) G) / (n.descFactorial j:ℝ) := by
  rw [Babai.Law.prob, project ν hj (fun V R => bit (pass G P (V,R) v)), sum_comm,
    Babai.Law.prob, ν.weighted]
  refine congrArg (· / (n.descFactorial j:ℝ)) (sum_congr rfl fun V _ => ?_)
  rw [← mul_sum, sum_eq_single_of_mem (v⁻¹ • (cut i j P).2) (mem_univ _)]
  · simp [pass]
  · intro b _ hb
    simp [pass,Ne.symm hb,bit]

theorem lower_masks (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (P : Tuples n (i+j))
    {δ : Type} {G : Finset δ} (ready : G.Nonempty) (good : δ → Finset (Fin n))
    (often : 1 / C₁ ≤ (Babai.Law.uniform ready).prob
      (fun d => (F.card:ℝ) ≤ (good d).card * C₁)) (v : A n) :
    lower n F.card i j ≤
      (masks ν hj).mean (fun z => (Babai.Law.uniform ready).prob (fun d => pass (good d) P z v)) := by
  let dlaw := Babai.Law.uniform ready
  let f (d : δ) := (masks ν hj).prob (fun z => pass (good d) P z v)
  let a := ((F.card:ℝ)/n)^i / (2 * C₁^i) / (n.descFactorial j)
  have low (d) (_ : d ∈ G) (hd : (F.card:ℝ) ≤ (good d).card * C₁) : a ≤ f d := by
    dsimp only [f,a]
    rw [pass_prob]
    exact div_le_div_of_nonneg_right (lower_pin s hm _ _ hd) (by positivity)
  have ht := dlaw.markov (f:=f) (fun _ _ => (masks ν hj).prob_nonneg _) low
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left often
    (show 0 ≤ a by unfold a C₁; positivity)).trans (ht.trans_eq ?_))
  · unfold lower base a
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  · exact dlaw.swap (masks ν hj) (fun d z => bit (pass (good d) P z v))

theorem upper_masks (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (P : Tuples n (i+j)) (v : A n) :
    (masks ν hj).prob (fun z => pass F P z v) ≤ upper n F.card i j := by
  rw [pass_prob, upper,base, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (upper_pin s hm _) (by positivity)

#print axioms lower_masks
#print axioms upper_masks

/-- Restrict the successful draws to short masks, retaining the original
distribution for the event. -/
def Condition (ν : Babai.Law E) (i : ℕ) (usable : A n → Prop) : Prop :=
  ∀ Y T : Tuples n i, 0.001 * ν.prob (fun V => V • T = Y) ≤
    ν.prob (fun V => V • T = Y ∧ usable V)

lemma pin_short {usable : A n → Prop} (cond : Condition ν i usable)
    (Y : Tuples n i) (G : Finset (Fin n)) :
    0.001 * ν.prob (pin Y G) ≤ ν.prob (fun V => pin Y G V ∧ usable V) := by
  have eq (V : A n) : bit (pin Y G V ∧ usable V) =
      ∑ T ∈ trays i G, bit (V • T = Y ∧ usable V) := by
    by_cases hv : usable V
    · simpa only [hv,and_true] using bit_pin Y G V
    · simp [hv,bit]
  rw [Babai.Law.prob,Babai.Law.prob,ν.congr (fun V _ => eq V),
    ν.congr (fun V _ => bit_pin Y G V),
    ν.linear_sum _ (fun T V => bit (V • T = Y)),
    ν.linear_sum _ (fun T V => bit (V • T = Y ∧ usable V)), mul_sum]
  exact sum_le_sum fun T _ => cond Y T

theorem pass_short {usable : A n → Prop} (cond : Condition ν i usable)
    (P : Tuples n (i+j)) (G : Finset (Fin n)) (v : A n) :
    0.001 * (masks ν hj).prob (fun z => pass G P z v) ≤
      (masks ν hj).prob (fun z => pass G P z v ∧ usable z.1) := by
  conv_rhs => rw [Babai.Law.prob]
  rw [pass_prob,project ν hj (fun V R => bit (pass G P (V,R) v ∧ usable V)),sum_comm,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((pin_short ν cond _ _).trans_eq ?_) (by positivity)
  rw [Babai.Law.prob,ν.weighted]
  refine sum_congr rfl fun V _ => ?_
  rw [← mul_sum, sum_eq_single_of_mem (v⁻¹ • (cut i j P).2) (mem_univ _)]
  · simp [pass]
  · intro b _ hb
    simp [pass,Ne.symm hb,bit]

theorem lower_short (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (P : Tuples n (i+j))
    {usable : A n → Prop} (cond : Condition ν i usable)
    {δ : Type} {G : Finset δ} (ready : G.Nonempty) (good : δ → Finset (Fin n))
    (often : 1000 / C₁ ≤ (Babai.Law.uniform ready).prob
      (fun d => (F.card:ℝ) ≤ (good d).card * C₁)) (v : A n) :
    lower n F.card i j ≤
      (masks ν hj).mean (fun z => (Babai.Law.uniform ready).prob (fun d => pass (good d) P z v ∧ usable z.1)) := by
  let dlaw := Babai.Law.uniform ready
  let f (d : δ) := (masks ν hj).prob (fun z => pass (good d) P z v ∧ usable z.1)
  let a := 0.001 * (((F.card:ℝ)/n)^i / (2 * C₁^i) / (n.descFactorial j))
  have low (d) (_ : d ∈ G) (hd : (F.card:ℝ) ≤ (good d).card * C₁) : a ≤ f d := by
    dsimp only [f,a]
    refine le_trans ?_ (pass_short ν hj cond P (good d) v)
    rw [pass_prob]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_right (lower_pin s hm _ _ hd) (by positivity)
  have ht := dlaw.markov (f:=f) (fun _ _ => (masks ν hj).prob_nonneg _) low
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left often
    (show 0 ≤ a by unfold a C₁; positivity)).trans (ht.trans_eq ?_))
  · unfold lower base a
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  · exact dlaw.swap (masks ν hj) (fun d z => bit (pass (good d) P z v ∧ usable z.1))


#print axioms lower_short

end Six.PromoPins
