import EdgeMain
import SoftBase

/-! One batch at relative error n^(-k). In the joint event we test the
union of the two prefixes, which has at most 2p ≤ k distinct labels.
The estimates follow Reduction.OverlapPins and Faster.Batch. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Thirteen
open Classical Overlap

variable {n k p : ℕ} {B : Finset (A n)} {μ : Law B}
    {F : Finset (Fin n)} {s w : ℝ}

private lemma pin_cover_soft (F : Finset (Fin n)) (P : Tuples n p) (V : A n)
    (h : pin P F V) (x : Fin n) (hx : x ∈ labels P) :
    (V⁻¹).val x ∈ F := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact h i

private lemma union_price_soft (hn : 1 ≤ (n:ℝ)) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (P : Tuples n p) (v w : A n)
    {m : ℕ} (size : m + Overlap.hits P v w = p * 2) :
    chargePins n F.card m ≤ (chargePins n F.card p)^2 * wt P (53/100) v w := by
  have pos := zero_lt_one.trans_le hn
  let a := 2*(F.card:ℝ)/n
  have ha : 1 ≤ a * (n:ℝ)^(53/100:ℝ) := by
    unfold a
    rw [div_mul_eq_mul_div,le_div_iff₀ pos,one_mul]
    have bound := mul_le_mul_of_nonneg_right hf
      (by positivity : 0 ≤ (n:ℝ)^(53/100:ℝ))
    rw [← Real.rpow_add pos,show (47/100:ℝ)+53/100 = 1 by norm_num,
      Real.rpow_one] at bound
    linarith only [pos, bound]
  have h := le_mul_of_one_le_right
    (by unfold a; positivity : 0 ≤ a^m) (one_le_pow₀ (n:=Overlap.hits P v w) ha)
  rw [mul_pow,← mul_assoc,← pow_add,size,pow_mul] at h
  unfold wt
  rw [Real.rpow_mul_natCast pos.le]
  exact h

private theorem pin_twice_soft (hk : k+2 ≤ n) (large : 2*k ≤ n) (len : 2*p ≤ k)
    (hm : μ.Mixes (Tuples n k) (softError n k)) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (P : Tuples n p) (v w : A n) :
    μ.prob (fun V => pin P (movedSet V F) v ∧ pin P (movedSet V F) w) ≤
      2 * (chargePins n F.card p)^2 * wt P (53/100) v w := by
  let U := labels (v⁻¹ • P) ∪ labels (w⁻¹ • P)
  let T : Tuples n U.card := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have size : U.card + Overlap.hits P v w = p * 2 := by
    unfold U Overlap.hits
    rw [card_union_add_card_inter]
    simp [labels, mul_two]
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have he : softError n k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
  rw [mul_assoc]
  refine (μ.prob_mono (Q:=pin T F) ?_).trans
    ((pin_upper (by omega) (by omega) T F (marginal hm hk (by omega)) he).trans
      (mul_le_mul_of_nonneg_left (union_price_soft one F hf P v w size) (by norm_num)))
  intro V _ e i
  have hi : T i ∈ U := (U.equivFin.symm i).property
  rcases mem_union.mp hi with h|h
  · exact pin_cover_soft F _ V ((moved_pin V v F P).mp e.1) _ h
  · exact pin_cover_soft F _ V ((moved_pin V w F P).mp e.2) _ h

/-- A subset of at least a 4096th of F costs a factor of 4096^p.
The block probability includes the full relative error of the k-law. -/
private lemma good_pin_soft (hk : k+2 ≤ n) (hk1 : 100000 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hi : 2*p ≤ k) (hm : μ.Mixes (Tuples n k) (softError n k))
    (P : Tuples n p) (G : Finset (Fin n)) (hd : F.card ≤ 4096*G.card) :
    (1/2:ℝ)*((F.card:ℝ)/(4096*n))^p ≤ μ.prob (pin P G) := by
  have kn : 100000 ≤ (k:ℝ) := by exact_mod_cast hk1
  have pk : (p:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  have fraction : (F.card:ℝ) ≤ 4096*G.card := by exact_mod_cast hd
  have cube : (k:ℝ)^3 ≤ F.card := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) small 3).trans (le_trans ?_ hf)
    rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have budget : 4*(p:ℝ)^2 ≤ G.card := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) pk 2,fraction,cube,
      mul_le_mul_of_nonneg_right (show 16384 ≤ (k:ℝ) by linarith only [kn]) (sq_nonneg (k:ℝ))]
  have gp : 0 < (G.card:ℝ) := by
    linarith only [fraction,cube,pow_pos (show 0 < (k:ℝ) by linarith only [kn]) 3]
  have pg : p ≤ G.card := by
    have b : 4*p^2 ≤ G.card := by exact_mod_cast budget
    nlinarith
  have keep : (3/4:ℝ)*(G.card:ℝ)^p ≤ slots G.card p := by
    refine le_trans ?_ (falling_lower gp pg)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have cost : (p:ℝ)^2/G.card ≤ 1/4 := (div_le_iff₀ gp).mpr (by linarith only [budget])
    linarith only [cost]
  have sp := slots_pos (show p ≤ n by omega)
  have he : softError n k ≤ 1/100 := soft_small (by omega) (by omega)
  have low : ((F.card:ℝ)/(4096*n))^p ≤ (G.card:ℝ)^p * (slots n p)⁻¹ := by
    rw [← div_div,div_pow,div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [fraction]) p)
      (inv_anti₀ sp (slots_le n p)) (by positivity) (by positivity)
  refine le_trans ?_ (pin_cost P G (marginal hm hk (by omega))).1
  rw [mul_left_comm (slots G.card p)]
  refine (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right keep (inv_nonneg.mpr sp.le))
    (show 0 ≤ 1-softError n k by linarith only [he]))
  rw [mul_assoc (3/4:ℝ),← mul_assoc (1-softError n k)]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

/-- The event concerns only the fresh auxiliary data at each fixed v. -/
private theorem lower_one_soft (r : Forecast13 B F s (B.card:ℝ) w) (P : Tuples n p)
    (hk : k+2 ≤ n) (hk1 : 100000 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (hi : 2*p ≤ k)
    (hm : μ.Mixes (Tuples n k) (softError n k)) (v : A n) :
    (1/8192:ℝ)*((F.card:ℝ)/(4096*n))^p ≤
      μ.mean (fun V => (Law.uniform r.ready).prob (r.ok V P v)) := by
  let law := Law.uniform r.ready
  let t (d : r.Aux) := μ.prob (pin (v⁻¹ • P) (r.good d))
  let a := (1/2:ℝ)*((F.card:ℝ)/(4096*n))^p
  have lower (d : r.Aux) (_ : d ∈ r.pool) (hd : F.card ≤ 4096*(r.good d).card) : a ≤ t d :=
    good_pin_soft hk hk1 small hf hi hm _ _ hd
  have avg := law.markov (f:=t) (fun _ _ => μ.prob_nonneg _) lower
  refine le_trans ?_
    ((mul_le_mul_of_nonneg_left r.often (by positivity)).trans (avg.trans_eq ?_))
  · unfold a; exact le_of_eq (by ring)
  exact law.swap μ (fun d V => bit (pin (v⁻¹ • P) (r.good d) V))

/-- Keep the law and event accessible by definition, also after merging. -/
def oneBatchSoft (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk1 : 100000 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hm : μ.Mixes (Tuples n k) (softError n k))
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (_lf : 4*k ≤ F.card)
    (r : Forecast13 B F s (B.card:ℝ) w) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hi : 2*p ≤ k) (P : Tuples n p) :
    Batch B P ((1/8192:ℝ)*((F.card:ℝ)/(4096*n))^p)
      (2*chargePins n F.card p) (2*(chargePins n F.card p)^2) s (w^p) where
  Index := A n
  D := B
  law := μ
  E V v := pin P (movedSet V F) v
  Aux := r.Aux
  Symbol := r.Symbol
  pool := r.pool
  ready := r.ready
  ok V := r.ok V P
  code := r.code
  lower := lower_one_soft r P hk hk1 small hf hi hm
  upper v := by
    have eq : (fun V => pin P (movedSet V F) v) = pin (v⁻¹ • P) F :=
      funext fun V => propext (moved_pin V v F P)
    rw [eq]
    exact pin_upper (by omega) (by omega) _ _ (marginal hm hk (by omega))
      (by linarith [soft_small (n:=n) (k:=k) (by omega) (by omega)])
  joint := by
    have many : (n:ℝ)^(47/100:ℝ) ≤ F.card :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ n))
        (by norm_num : (47/100:ℝ) ≤ 499/1000)).trans hf
    exact pin_twice_soft hk large hi hm F many P
  valid V _ v d hd ok := (moved_pin V v F P).mpr fun z => r.sub d hd (ok z)
  reports _ hV := r.reports P hV
  pos := by
    unfold chargePins
    exact ⟨by positivity,by positivity,by positivity,hs,by positivity⟩

end Babai.Alt.Reading.Thirteen
end
