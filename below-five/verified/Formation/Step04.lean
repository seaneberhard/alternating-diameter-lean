import Formation.Step03
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Prod
import Reduction.Covariance
import Reduction.Increase

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/MomentTrace.lean -/
/-!
# The inverse two-block event in the trace comparison

Paper, lines 773–796 and 840–865. The second block is recorded exactly and
only the first block contributes to the choice of a tuple in the peak set.
-/

noncomputable section
open Finset Real Babai Babai.Alt
open Six.MomentGram Six.MomentSharp
open scoped Classical

namespace Six.MomentTrace
variable {n i j k q h : ℕ} {κ ι : Type} {B C E : Finset (A n)}
  {μ : Law B} {ν : Law C}

/-- The possible inverse prefixes for fixed masks. -/
def event (F : Finset (Fin n)) (V : A n) (ρ : Tuples n j) (i : ℕ) :=
  univ.filter fun R : Tuples n (i+j) => (cut i j R).2 = ρ ∧
    ∀ x ∈ MomentMarkers.labels (cut i j R).1, V.val.symm x ∈ F

def base (n f i j : ℕ) : ℝ := ((f:ℝ)/n)^i / n.descFactorial j

def uniform (n : ℕ) := Law.uniform (univ_nonempty (α:=A n))

theorem event_card (F : Finset (Fin n)) (V : A n) (ρ : Tuples n j) :
    ((event F V ρ i).card:ℝ) ≤ (F.card:ℝ)^i := by
  let t (R : Tuples n (i+j)) := V⁻¹ • (cut i j R).1
  have count : (event F V ρ i).card ≤ (trays i F).card := by
    refine card_le_card_of_injOn t ?_ ?_
    · intro R hR
      exact (mem_trays _).mpr (fun a => (mem_filter.mp hR).2.2 _
        (mem_map.mpr ⟨a,mem_univ _,rfl⟩))
    · intro R hR R' hR' eq
      apply cut_inj i j
      exact Prod.ext (MulAction.injective V⁻¹ eq)
        ((mem_filter.mp hR).2.1.trans (mem_filter.mp hR').2.1.symm)
  refine (Nat.cast_le.mpr count).trans ?_
  rw [trays_card]
  exact slots_le _ _

theorem mass_exact {b : ℕ} (P : Tuples n b) (H : Finset (Tuples n b))
    (mix : ν.Mixes (Tuples n b) 0) :
    (∑ v with move v.val⁻¹ P ∈ H, ν.weight v) = H.card * (slots n b)⁻¹ := by
  have eq (v : A n) :
      (if move v.val⁻¹ P ∈ H then ν.weight v else 0) =
        ∑ R ∈ H, if move v.val⁻¹ P = R then ν.weight v else 0 := by
    rw [sum_ite_eq]
  rw [sum_filter]
  simp_rw [eq]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun R _ => ?_
  rw [← sum_filter, ← comparison_prob]
  have a := mix_point mix R P
  rwa [slots_card,zero_mul,abs_nonpos_iff,sub_eq_zero] at a

theorem mass_bound (F : Finset (Fin n)) (V : A n) (ρ : Tuples n j)
    (P : Tuples n (i+j)) (mix : ν.Mixes (Tuples n (i+j)) 0)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) :
    (∑ v with move v.val⁻¹ P ∈ event F V ρ i, ν.weight v) ≤ 4 * base n F.card i j := by
  have size := scale hn large (p:=0) (by simp; positivity) hp (Nat.zero_le _)
  have den : (n:ℝ)^(i+j) / 2 ≤ slots n (i+j) := by
    simpa using MomentArrow.slot_bound size (show i+j ≤ 4*(i+j-0) by omega)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hj : j ≤ n := by
    exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.cast_le.mpr (Nat.le_add_left j i)).trans
      (hp.trans (rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn) (by norm_num))))
  rw [mass_exact P _ mix,← div_eq_mul_inv]
  refine (div_le_div₀ (by positivity) (event_card F V ρ) (by positivity) den).trans ?_
  rw [show (F.card:ℝ)^i / ((n:ℝ)^(i+j) / 2) =
      2 * (((F.card:ℝ)/n)^i/(n:ℝ)^j) by rw [pow_add,div_pow]; ring]
  unfold base
  have sj := slots_pos hj
  have s := slots_le n j
  unfold slots at sj s
  nlinarith only [div_le_div_of_nonneg_left (by positivity : 0 ≤ ((F.card:ℝ)/n)^i) sj s,
    show 0 ≤ ((F.card:ℝ)/n)^i/(n:ℝ)^j by positivity]


/-- The marginal of the two masks under the joint law of records and first draws. -/
def Projects (s : Finset κ) (p : κ → ℝ) (V : κ → A n) (ρ : κ → Tuples n j)
    (mask : Law E) : Prop :=
  ∀ f : A n → Tuples n j → ℝ, (∑ t ∈ s, p t * f (V t) (ρ t)) =
    (∑ R : Tuples n j, ∑ v ∈ E, mask.weight v * f v R) / (n.descFactorial j:ℝ)

theorem Projects.total (s : Finset κ) (p : κ → ℝ) (V : κ → A n) (ρ : κ → Tuples n j)
    (mask : Law E) (proj : Projects s p V ρ mask) (hj : j ≤ n) : ∑ t ∈ s, p t = 1 := by
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.descFactorial_pos.mpr hj)
  simpa only [mul_one,mask.sum_weight,sum_const,card_univ,nsmul_eq_mul,tuple_card,
    div_self pos.ne'] using proj (fun _ _ => 1)

def entry (P : Tuples n (i+j)) (F : Finset (Fin n)) (u : Tuples n q → ℝ)
    (μ : Law B) (ν : Law C) (V : A n) (ρ : Tuples n j) :=
  ∑ z, MomentMarkers.delta (fun v : A n =>
    if v⁻¹ • (cut i j P).2 = ρ then
      (μ.weight v - ν.weight v) *
      MomentMarkers.hit F (MomentMarkers.labels (v⁻¹ • (cut i j P).1)) V.val
    else 0) (fun v w => u (v • w)) z ^ 2

theorem event_entry (P : Tuples n (i+j)) (F : Finset (Fin n)) (u : Tuples n q → ℝ)
    (μ : Law B) (ν : Law C) (V : A n) (ρ : Tuples n j) :
    (∑ z, delta (fun v => if move v.val⁻¹ P ∈ event F V ρ i
      then μ.weight v - ν.weight v else 0)
      (fun v w => u (move v.val w)) z ^ 2) = entry P F u μ ν V ρ := by
  have eq (v : A n) :
      (if move v.val⁻¹ P ∈ event F V ρ i then μ.weight v - ν.weight v else 0) =
      (if v⁻¹ • (cut i j P).2 = ρ then (μ.weight v - ν.weight v) *
      MomentMarkers.hit F (MomentMarkers.labels (v⁻¹ • (cut i j P).1)) V.val else 0) := by
    change (if v⁻¹ • P ∈ event F V ρ i then _ else _) = _
    simp only [event,mem_filter,mem_univ,true_and,cut_action,MomentMarkers.hit]
    split_ifs <;> simp_all
  simp_rw [eq]
  rfl

theorem project_entry (P : Tuples n (i+j)) (F : Finset (Fin n)) (u : Tuples n q → ℝ)
    (μ : Law B) (ν : Law C)
    (s : Finset κ) (p : κ → ℝ) (V : κ → A n) (ρ : κ → Tuples n j)
    (mask : Law E) (proj : Projects s p V ρ mask) :
    (∑ t ∈ s, p t * ∑ z, delta (fun v => if move v.val⁻¹ P ∈ event F (V t) (ρ t) i
      then μ.weight v - ν.weight v else 0)
      (fun v w => u (move v.val w)) z ^ 2) =
    (∑ R : Tuples n j, ∑ v ∈ E, mask.weight v * entry P F u μ ν v R) /
      (n.descFactorial j:ℝ) := by
  simp_rw [event_entry]
  exact proj _


/-- The comparison before evaluating the marker energy. The uniform mass and
conditional fourth moment have been discharged for the actual alternating law. -/
theorem trace_of_entry
    (F : Finset (Fin n)) (sc : MomentMarkers.Scale n F.card i k h q) (hj : h+j = k)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hlow : 11112 ≤ (q : ℝ)) (hhigh : (q : ℝ) ≤ 0.097 * (k:ℝ))
    (μ : Law B) (mask : Law E)
    (s : Finset κ) (p : κ → ℝ) (V : κ → A n) (ρ : κ → Tuples n j)
    (hp : ∀ t ∈ s, 0 ≤ p t) (proj : Projects s p V ρ mask)
    (J : κ → Finset ι) (Y : ι → Equiv.Perm (Fin n)) (x : κ → ι)
    (hx : ∀ t ∈ s, x t ∈ J t)
    (hsep : ∀ t ∈ s, ∀ y ∈ J t, ∀ y' ∈ J t, y ≠ y' →
      (MomentGram.fixed ((Y y')⁻¹ * Y y) : ℝ) ≤ (n : ℝ) ^ (0.677 : ℝ))
    (hrecip : ∑ t ∈ s, p t * ((J t).card : ℝ)⁻¹ ≤ (n : ℝ) ^ (-0.094 * (k:ℝ)))
    (est : ((∑ R : Tuples n j, ∑ v ∈ E, mask.weight v * entry P F u μ (uniform n) v R) /
      (n.descFactorial j:ℝ)) ≤ (base n F.card i j)^2 * (n:ℝ)^(-2*(q:ℝ)-k/2000)) :
    (∑ t ∈ s, p t * ((∑ y ∈ J t, ∑ v : A n with v⁻¹ • P ∈ event F (V t) (ρ t) i,
      μ.weight v * (∑ z, u (v • (Y (x t) • z)) *
        u (v • (Y y • z))) ^ 2) / ((J t).card : ℝ))) ≤
      base n F.card i j * (n : ℝ) ^ (-0.3229 * (q : ℝ)) := by
  have hn : 1 ≤ n := Nat.one_le_cast.mp sc.one
  have large : 10 ≤ (n:ℝ)^(1/100:ℝ) := by
    have e := mul_le_mul sc.huge sc.huge (by norm_num) (by positivity)
    rw [← rpow_add sc.pos] at e
    exact le_trans (by norm_num : (10:ℝ) ≤ 8*8)
      (e.trans (rpow_le_rpow_of_exponent_le sc.one (by norm_num)))
  have hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ) :=
    (show (q:ℝ) ≤ k by linarith only [hhigh,Nat.cast_nonneg (α:=ℝ) k]).trans sc.small
  have hr : 2*k+2 ≤ n := by
    have h : 10 * (k:ℝ) ≤ n := by
      refine (mul_le_mul large sc.small (by positivity) (by positivity)).trans ?_
      rw [← rpow_add sc.pos]
      exact rpow_le_self_of_one_le sc.one (by norm_num)
    have hh : 10*k ≤ n := by exact_mod_cast h
    have := sc.big
    omega
  have hn' : 14 ≤ (n:ℝ) := by
    have := sc.big
    exact_mod_cast (show 14 ≤ n by omega)
  have mix : (uniform n).Mixes (Tuples n (i+j)) 0 :=
    exact_unif hr _ (by have := sc.i_le; omega)
  have comp := sharp_uniform hn large hpref hq P hu norm off
  have energy_est := (project_entry P F u μ (uniform n) s p V ρ mask proj).trans_le est
  rw [show (k:ℝ)/2000 = 0.0005*(k:ℝ) by ring] at energy_est
  exact trace_bound s p J Y x μ.weight (uniform n).weight (fun v => v.val) P
    (fun t => event F (V t) (ρ t) i) u hn' (by unfold base; positivity) hlow hhigh hp
    (Projects.total s p V ρ mask proj (by omega)) hx hsep hrecip energy_est
    (uniform n).weight_nonneg norm
    (fun t _ => mass_bound F (V t) (ρ t) P mix hn large hpref) comp

end Six.MomentTrace
end
end

section
/- Six/MomentRow.lean -/
/-!
# Comparing the two laws after a fixed inverse prescription

Paper lines 810–824. Every prescription of the second block and selected
first-block positions is one ordinary tuple event. Tensor coordinates use
at most four more tuples, even when their letters overlap. The square test
uses the signed two-factor cancellation in `Reduction.ReadPlainSigned`.
-/
noncomputable section
open Finset Babai Babai.Alt
open scoped Classical
namespace Six.MomentRow

open Six.MomentMarkers
variable {n p i j k q h b : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}

private abbrev eps (n k : ℕ) := Six.MomentMarkers.precision n k

structure Laws (μ : Law B) (ν : Law C) (k : ℕ) : Prop where
  large : 4*k ≤ n
  room : 2*k+2 ≤ n
  approx : μ.Mixes (Tuples n k) (Six.MomentMarkers.precision n k)
  exactLaw : ν.Mixes (Tuples n (2*k)) 0

variable (l : Laws μ ν k)

private lemma mean_full (μ : Law B) (f : A n → ℝ) :
    μ.mean f = ∑ v, μ.weight v * f v := by
  rw [μ.weighted]
  exact sum_subset (subset_univ B) fun v _ hv => by rw [μ.weight_off hv, zero_mul]

theorem accurate_of_mixes (hy : μ.Mixes (Tuples n (2*i)) (Six.MomentMarkers.precision n k))
    (hi : 2*i+2 ≤ n) :
    Accurate k i B μ.weight (fun v : A n => v.val) := by
  intro D hD y
  let e := D.equivFin.symm
  let X : Tuples n D.card := e.toEmbedding.trans y
  let Y : Tuples n D.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  have eq (v : A n) : assignment D y v.val = bit (v • X = Y) := by
    have test : (∀ x : D, v.val.symm x = y x) ↔ v • X = Y := by
      constructor
      · intro h
        refine Function.Embedding.ext fun a => ?_
        exact (v.val.symm_apply_eq.mp (h (e a))).symm
      intro h x
      obtain ⟨a,rfl⟩ := e.surjective x
      exact v.val.symm_apply_eq.mpr (DFunLike.congr_fun h a).symm
    by_cases h : v • X = Y <;> simp only [assignment,bit,test,h,↓reduceIte]
  have a := mix_point (marginal hy hi hD) X Y
  rw [tuple_card,Law.prob,μ.weighted] at a
  simpa only [eq] using! a

include l

private theorem exacts : ∀ m ≤ 2*k, ν.Mixes (Tuples n m) 0 :=
  fun _ hm => marginal l.exactLaw l.room hm

private theorem prob (P R : Tuples n p) (hp : p ≤ k) :
    ν.prob (fun v => v • R = P) = (slots n p)⁻¹ := by
  have e := mix_point (exacts l p (by omega)) R P
  rwa [slots_card, zero_mul, abs_nonpos_iff, sub_eq_zero] at e

private theorem compare_pos {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
    (hf : Queries D f) (pos : ∀ g, 0 ≤ f g) :
    |μ.mean (fun g => f g.val) - ν.mean (fun g => f g.val)| ≤
      eps n k * ν.mean (fun g => f g.val) := by
  have hk := l.room
  have e := query_diff l.exactLaw hk (show D.card ≤ 2*k by omega) hf pos
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at e
  rw [e]
  exact query_diff l.approx (by omega) hd hf pos

private theorem compare {D : Finset (Fin n)} {f : Sym n → ℝ} (hd : D.card ≤ k)
    (hf : Queries D f) :
    |μ.mean (fun g => f g.val) - ν.mean (fun g => f g.val)| ≤
      eps n k * ν.mean (fun g => |f g.val|) := by
  have a := compare_pos l (f := fun g => |f g| + f g) hd
    (fun u v h => by simp only [hf u v h]) (fun g => by linarith only [neg_le_abs (f g)])
  have b := compare_pos l (f := fun g => |f g| - f g) hd
    (fun u v h => by simp only [hf u v h]) (fun g => sub_nonneg.mpr (le_abs_self _))
  rw [μ.mean_add,ν.mean_add] at a
  rw [μ.mean_sub,ν.mean_sub] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

omit l in
private lemma same (U : Finset (Fin n)) (z : Tuples n q)
    (hz : labels z ⊆ U) (v w : Sym n) (e : ∀ x ∈ U, v x = w x) :
    v • z = w • z := by
  refine Function.Embedding.ext fun i => ?_
  exact e _ (hz (mem_map.mpr ⟨i,mem_univ _,rfl⟩))

omit l in
private lemma lab (z : Tuples n q) : (labels z).card = q := by simp [labels]

private theorem compare_pin (P R : Tuples n p) {D : Finset (Fin n)} {f : Sym n → ℝ}
    (hd : p+D.card ≤ k) (hf : Queries D f) :
    |μ.mean (fun g => bit (g • R = P) * f g.val) -
      ν.mean (fun g => bit (g • R = P) * f g.val)| ≤
        eps n k * ν.mean (fun g => bit (g • R = P) * |f g.val|) := by
  have a := compare l (D := labels R ∪ D) (f := fun g => bit (g • R = P) * f g)
    ((card_union_le _ _).trans (by rw [lab]; exact hd))
    (fun v w e => by
      simp only [same _ R subset_union_left v w e, hf v w (fun x hx => e _ (mem_union_right _ hx))])
  simp only [abs_mul,abs_of_nonneg (bit_pos _)] at a
  exact a

abbrev Quad (n q : ℕ) := (Tuples n q × Tuples n q) × (Tuples n q × Tuples n q)

def moved (u : Tuples n q → ℝ) (v : A n) (z : Tuples n q) : ℝ := u (v • z)

variable {u : Tuples n q → ℝ}

private theorem fourth_entry (P R : Tuples n p) (z : Quad n q) (room : p+4*q ≤ k) :
    |μ.mean (fun v => bit (v • R = P) * fourth (moved u v) z) -
      ν.mean (fun v => bit (v • R = P) * fourth (moved u v) z)| ≤
        eps n k * ν.mean (fun v => bit (v • R = P) * |fourth (moved u v) z|) := by
  let D (x : Tuples n q × Tuples n q) := labels x.1 ∪ labels x.2
  have size (x : Tuples n q × Tuples n q) : (D x).card ≤ 2*q :=
    (card_union_le _ _).trans (by rw [lab, lab]; omega)
  apply compare_pin l P R (D := D z.1 ∪ D z.2) (f := fun v => fourth (fun y => u (v • y)) z)
    (by have := card_union_le (D z.1) (D z.2); have := size z.1; have := size z.2; omega)
  intro v w e
  simp only [fourth, same _ z.1.1 (subset_union_left.trans subset_union_left) v w e,
    same _ z.1.2 (subset_union_right.trans subset_union_left) v w e,
    same _ z.2.1 (subset_union_left.trans subset_union_right) v w e,
    same _ z.2.2 (subset_union_right.trans subset_union_right) v w e]

omit l in
private theorem fourth_abs (norm : energy u ≤ 1) (v w : A n) :
    (∑ z, |fourth (moved u v) z| * |fourth (moved u w) z|) ≤ 1 := by
  have e (v : A n) : energy (fun x => |moved u v x|) ≤ 1 := by
    simpa only [energy,sq_abs,moved] using! (energy_action u v).trans_le norm
  have b := (pairing_sq (fun x => |moved u v x|) (fun x => |moved u w x|)).trans
    ((mul_le_of_le_one_left (energy_nonneg _) (e v)).trans (e w))
  have h := pow_le_pow_left₀ (sq_nonneg _) b 2
  rw [← pow_mul, one_pow, pairing, ← gram_four] at h
  simpa only [fourth,abs_mul] using h

private theorem direct (P R : Tuples n p) (g : A n) (room : p+4*q ≤ k)
    (norm : energy u ≤ 1) :
    |μ.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^4) -
      ν.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^4)| ≤
        eps n k * (slots n p)⁻¹ := by
  let F (v : A n) (z : Quad n q) := fourth (moved u v) z
  have eq {A₀ : Finset (A n)} (η : Law A₀) :
      η.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^4) =
      ∑ z, F g z * η.mean (fun v => bit (v • R = P) * F v z) := by
    rw [mean_full]
    simp_rw [pairing, ← gram_four, mean_full, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun v _ => by unfold F; ring
  rw [eq μ,eq ν, ← sum_sub_distrib]
  have ep : 0 ≤ eps n k := by unfold eps Six.MomentMarkers.precision; positivity
  calc
    _ ≤ ∑ z, |F g z| * (eps n k * ν.mean (fun v => bit (v • R = P) * |F v z|)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (fourth_entry l P R z room) (abs_nonneg _)
    _ = eps n k * ν.mean (fun v => bit (v • R = P) * ∑ z, |F v z| * |F g z|) := by
      simp_rw [mean_full,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring
    _ ≤ _ := by
      rw [← prob l P R (by omega)]
      exact mul_le_mul_of_nonneg_left
        (ν.mono fun v _ => mul_le_of_le_one_right (bit_pos _) (fourth_abs norm v g)) ep

omit l in
private theorem pair_signed {s : Shape q b} (hs : Full s) (hu : Harmonic u) (norm : energy u ≤ 1) :
    |∑ z, tensor s u z| ≤ (b.factorial:ℝ) := by
  let a (j : Bool) (m : Fin q) := if j then s.1 m else s.2 m
  have cov : Incidence.covers a := by
    intro x
    rcases hs x with ⟨m,t⟩ | ⟨m,t⟩
    · exact ⟨true,(Incidence.mem_letters _ _ _).mpr ⟨m,t⟩⟩
    · exact ⟨false,(Incidence.mem_letters _ _ _).mpr ⟨m,t⟩⟩
  have e (z : Tuples n b) : tensor s u z = Incidence.form a u z := by
    rw [Incidence.form,Fintype.prod_bool]
    unfold tensor
    simp_rw [← padded_at u]
    rfl
  simp_rw [e]
  simpa only [Fintype.card_fin] using Reading.Plain.signed a hu norm cov

private def loss (q : ℕ) := ((2*q).factorial:ℝ)*2^(2*q)

omit l in
private theorem count_loss (hq : 1 ≤ q) :
    countShapes q * loss q ≤ (8*(q:ℝ))^(4*q+2) := by
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have fac : ((2*q).factorial:ℝ) ≤ (2*(q:ℝ))^(2*q) := by exact_mod_cast Nat.factorial_le_pow _
  have cost : loss q ≤ (8*(q:ℝ))^(2*q+1) := by
    refine (mul_le_mul_of_nonneg_right fac (by positivity : 0 ≤ (2:ℝ)^(2*q))).trans ?_
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 2*(q:ℝ)*2 ≤ 8*q) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  rw [show 4*q+2 = (2*q+1)+(2*q+1) by omega, pow_add]
  exact mul_le_mul (Rates.count_price le_rfl le_rfl (by linarith)) cost
    (by unfold loss; positivity) (by positivity)

private theorem shape_cost (room : p+b ≤ k) (hb : b ≤ 2*q) :
    eps n k ≤ (b.factorial:ℝ) / slots (n-p) b ∧
    (b.factorial:ℝ) / slots (n-p) b ≤ loss q * (slots n b)⁻¹ := by
  have big := l.large
  have hk := l.room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have lo := slots_pos (show b ≤ n-p by omega)
  have hi := slots_pos (show b ≤ n by omega)
  have fac : 1 ≤ (b.factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  constructor
  · unfold eps Six.MomentMarkers.precision
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_div_iff₀ lo,
        inv_mul_le_iff₀ (by positivity)]
    refine (slots_le _ _).trans ?_
    have sub : ((n-p:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
    exact ((pow_le_pow_left₀ (by positivity) sub _).trans
      (pow_le_pow_right₀ one (by omega : b ≤ k))).trans (le_mul_of_one_le_right (by positivity) fac)
  have ratio : slots n b ≤ 2^(2*q) * slots (n-p) b := by
    refine (slots_le n b).trans ?_
    have lower : ((n:ℝ)/2)^b ≤ slots (n-p) b := by
      refine le_trans ?_ (Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial (n-p) b))
      rw [Nat.cast_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      exact_mod_cast (show n ≤ (n-p+1-b)*2 by omega)
    refine le_trans ?_ (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb) lower
      (by positivity) (by positivity))
    rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← div_eq_mul_inv, div_le_div_iff₀ lo hi,loss,mul_assoc]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hb)) ratio hi.le (by positivity)

private theorem pair_entry {s : Shape q b} (hs : Full s) (P R : Tuples n p)
    (room : p+2*q ≤ k) (hb : b ≤ 2*q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) (z : Tuples n b) :
    |μ.mean (fun v => bit (v • R = P) * tensor s u (v • z)) +
      ν.mean (fun v => bit (v • R = P) * tensor s u (v • z))| ≤
        (3 * (slots n p)⁻¹ * loss q) * (slots n b)⁻¹ := by
  have hp := slots_pos (show p ≤ n by have := l.large; omega)
  have c := shape_cost l (p:=p) (by omega) hb
  have e := prob l P R (by omega)
  have diff := compare_pin l P R (D:=labels z) (f:=fun v => tensor s u (v • z))
    (by rw [lab]; omega) (fun v w h => congrArg (tensor s u) (same _ z (Subset.refl _) v w h))
  have mn : ν.mean (fun v => bit (v • R = P) * |tensor s u (v • z)|) ≤ (slots n p)⁻¹ := by
    rw [← e]
    exact ν.mono fun v _ => mul_le_of_le_one_right (bit_pos _) (tensor_unit norm s _)
  have x := diff.trans (mul_le_mul c.1 mn
    (ν.lower _ 0 fun _ _ => mul_nonneg (bit_pos _) (abs_nonneg _))
    (by have := c.1; exact (show 0 ≤ eps n k by unfold eps Six.MomentMarkers.precision; positivity).trans this))
  have y := Reading.Arrow.uniform (exacts l) l.large P R z (tensor s u) (off.tensor hs) (by omega)
  rw [e] at y
  have y' := y.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pair_signed hs hu norm)
    (slots_pos (show b ≤ n-p by have := l.large; omega)).le) (by positivity))
  have a := mul_le_mul_of_nonneg_left c.2 (inv_nonneg.mpr hp.le)
  change |μ.mean (fun v => bit (v • R = P) * tensor s u (v • z)) -
      ν.mean (fun v => bit (v • R = P) * tensor s u (v • z))| ≤ _ at x
  rw [abs_le] at x y' ⊢
  constructor <;> linarith only [x.1,x.2,y'.1,y'.2,a]

private theorem square (P R : Tuples n p) (g : A n) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    μ.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^2) +
    ν.mean (fun v => bit (v • R = P) * pairing (moved u v) (moved u g)^2) ≤
      3 * (slots n p)⁻¹ * ((8*(q:ℝ))^(4*q+2) / slots (n-p) q) := by
  have big := l.large
  have hp := slots_pos (show p ≤ n by omega)
  have qpos := slots_pos (show q ≤ n by omega)
  have gn : energy (moved u g) ≤ 1 := (energy_action u g).trans_le norm
  let K (x : Tuples n q × Tuples n q) :=
    μ.mean (fun v => bit (v • R = P) * squareVec (moved u v) x) +
    ν.mean (fun v => bit (v • R = P) * squareVec (moved u v) x)
  let c := 3 * (slots n p)⁻¹ * loss q
  have nn : 0 ≤ c := by unfold c loss; positivity
  rw [weighted_square, weighted_square]
  have key : pairing K (squareVec (moved u g)) =
      pairing (fun z => μ.mean (fun v => bit (v • R = P) * squareVec (moved u v) z)) (squareVec (moved u g)) +
      pairing (fun z => ν.mean (fun v => bit (v • R = P) * squareVec (moved u v) z)) (squareVec (moved u g)) := by
    simp only [K,pairing,add_mul,sum_add_distrib]
  rw [← key]
  refine (pairing_abs K _).trans ?_
  refine le_trans (b:=countShapes q * (c * (slots n q)⁻¹)) ?_ ?_
  · refine shape_sum _ (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity) ?_
    intro b _ hb t ht
    have slot := slots_pos (show b ≤ n by omega)
    have ent (z : Tuples n b) : |K (pairAt t z)| ≤ c * (slots n b)⁻¹ :=
      pair_entry l ht P R room hb hu norm off z
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ent z)
      (abs_nonneg (squareVec (moved u g) (pairAt t z)))).trans ?_
    rw [← mul_sum,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ nn
    exact (inv_mul_le_iff₀ slot).mpr ((pair_energy (by omega) t (moved u g)).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) gn) slot.le))
  · have sl : slots (n-p) q ≤ slots n q := Nat.cast_le.mpr (Nat.descFactorial_le q (Nat.sub_le _ _))
    have nonneg : 0 ≤ (8*(q:ℝ))^(4*q+2) := by positivity
    calc
      _ = 3 * (slots n p)⁻¹ * ((countShapes q * loss q) / slots n q) := by
        unfold c
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div₀ nonneg (count_loss hq) (slots_pos (by omega)) sl) (by positivity)

/-! ### A single prescription -/

def diff (μ : Law B) (ν : Law C) (v : A n) : ℝ := μ.weight v - ν.weight v

omit l in
private theorem prescribed (P R : Tuples n p) (μ : Law B) (f : A n → ℝ) :
    (∑ v with v⁻¹ • P = R, μ.weight v * f v) =
      μ.mean (fun v => bit (v • R = P) * f v) := by
  rw [mean_full, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  have eq : v⁻¹ • P = R ↔ v • R = P := eq_comm.trans eq_inv_smul_iff
  by_cases h : v • R = P <;> simp only [eq,h,bit,↓reduceIte,zero_mul,one_mul,mul_zero]

private theorem prescribed_mass (P R : Tuples n p) (hp : p ≤ k) :
    (∑ v with v⁻¹ • P = R, |diff μ ν v|) ≤ 3 * (slots n p)⁻¹ := by
  have hk := l.room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he : Six.MomentMarkers.precision n k ≤ 1 := by
    unfold Six.MomentMarkers.precision
    exact Real.rpow_le_one_of_one_le_of_nonpos one (by simp)
  have pos := slots_pos (show p ≤ n by omega)
  have u := mix_point (marginal l.approx (by omega) hp) R P
  rw [slots_card] at u
  calc
    _ ≤ ∑ v with v⁻¹ • P = R, (μ.weight v * 1 + ν.weight v * 1) :=
      sum_le_sum fun v _ => by
        simpa only [mul_one, abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)]
          using! abs_sub (μ.weight v) (ν.weight v)
    _ = μ.prob (fun v => v • R = P) + ν.prob (fun v => v • R = P) := by
      rw [sum_add_distrib,prescribed,prescribed]
      simp only [mul_one,Law.prob]
    _ ≤ _ := by
      rw [prob l P R hp]
      have cmp := (abs_le.mp u).2.trans (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr pos.le))
      rw [one_mul] at cmp
      exact (add_le_add_left (sub_le_iff_le_add.mp cmp) _).trans_eq (by ring)

omit l in
private theorem corr_le (norm : energy u ≤ 1) (v w : A n) :
    pairing (moved u v) (moved u w)^2 ≤ 1 := by
  have a (x) : energy (moved u x) ≤ 1 := (energy_action u x).trans_le norm
  exact (pairing_sq _ _).trans ((mul_le_of_le_one_left (energy_nonneg _) (a v)).trans (a w))

private theorem prescribed_direct (P R : Tuples n p) (g : A n) (room : p+4*q ≤ k)
    (norm : energy u ≤ 1) :
    |∑ v with v⁻¹ • P = R, diff μ ν v * pairing (moved u v) (moved u g)^4| ≤
      eps n k * (slots n p)⁻¹ := by
  simp only [diff, sub_mul, sum_sub_distrib, prescribed]
  exact direct l P R g room norm

private theorem prescribed_square (P R : Tuples n p) (g : A n) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (∑ v with v⁻¹ • P = R, |diff μ ν v * pairing (moved u v) (moved u g)^4|) ≤
      3 * (slots n p)⁻¹ * ((8*(q:ℝ))^(4*q+2) / slots (n-p) q) := by
  refine le_trans ?_ (square l P R g room hq hu norm off)
  rw [← prescribed, ← prescribed, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [abs_mul, show 4 = 2*2 by decide, pow_mul, abs_of_nonneg (sq_nonneg (pairing (moved u v) (moved u g)^2)), ← add_mul]
  have a : |diff μ ν v| ≤ μ.weight v + ν.weight v := by
    simpa only [abs_of_nonneg (μ.weight_nonneg v), abs_of_nonneg (ν.weight_nonneg v)]
      using! abs_sub (μ.weight v) (ν.weight v)
  exact mul_le_mul a (by rw [sq]; exact mul_le_of_le_one_right (sq_nonneg _) (corr_le norm v g))
    (sq_nonneg _) (add_nonneg (μ.weight_nonneg _) (ν.weight_nonneg _))

/-! ### Selecting the first-block marks and retaining the full second block -/

omit l

private def idx (M : Finset (Fin i)) : Fin M.card ↪ Fin i :=
  M.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private def pick (j : ℕ) (M : Finset (Fin i)) : Fin (M.card+j) ↪ Fin (i+j) :=
  (finSumFinEquiv.symm.toEmbedding.trans
    ((idx M).sumMap (Function.Embedding.refl (Fin j)))).trans finSumFinEquiv.toEmbedding

private theorem cut_pick (P : Tuples n (i+j)) (M : Finset (Fin i)) :
    cut M.card j (face (pick j M) P) = (face (idx M) (cut i j P).1, (cut i j P).2) := by
  apply Prod.ext <;> apply Function.Embedding.ext <;> intro a <;> simp [cut,face,pick]

private def choices (G : Finset (Fin n)) (ρ : Tuples n j) (b : ℕ) :
    Finset (Tuples n (b+j)) :=
  univ.filter fun R => inside (cut b j R).1 G ∧ (cut b j R).2 = ρ

private theorem choices_card (G : Finset (Fin n)) (ρ : Tuples n j) (b : ℕ) :
    ((choices G ρ b).card:ℝ) ≤ (G.card:ℝ)^b := by
  refine le_trans ?_ (slots_le G.card b)
  rw [← trays_card b G]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun R => (cut b j R).1) ?_ ?_
  · exact fun R hR => (mem_trays _).mpr (mem_filter.mp hR).2.1
  intro R hR S hS e
  exact cut_inj _ _ (Prod.ext e ((mem_filter.mp hR).2.2.trans (mem_filter.mp hS).2.2.symm))

private theorem event (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
    (M : Finset (Fin i)) (v : A n) :
    (M ⊆ shared (v⁻¹ • (cut i j P).1) Y ∧ v⁻¹ • (cut i j P).2 = ρ) ↔
      v⁻¹ • face (pick j M) P ∈ choices (labels Y) ρ M.card := by
  simp only [choices,mem_filter,mem_univ,true_and,cut_action,cut_pick,Prod.smul_mk]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h a
    exact (mem_filter.mp (h (show idx M a ∈ M from (M.equivFin.symm a).property))).2
  intro h a ha
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have eq : idx M (M.equivFin ⟨a,ha⟩) = a := congrArg Subtype.val (M.equivFin.symm_apply_apply ⟨a,ha⟩)
  rw [← eq]
  exact h _

private theorem combine (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
    (M : Finset (Fin i)) (d f : A n → ℝ) :
    (∑ v with M ⊆ shared (v⁻¹ • (cut i j P).1) Y,
        Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ d v * f v) =
      slots n j * ∑ R ∈ choices (labels Y) ρ M.card,
        ∑ v with v⁻¹ • face (pick j M) P = R, d v * f v := by
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  have e := event P ρ Y M v
  by_cases a : M ⊆ shared (v⁻¹ • (cut i j P).1) Y <;>
    by_cases b : v⁻¹ • (cut i j P).2 = ρ <;>
    simp only [Six.MomentMarkers.restrict, ← e,a,b,↓reduceIte,true_and,false_and,
      slots,mul_zero,zero_mul,mul_assoc]

private theorem combine_abs (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i)
    (M : Finset (Fin i)) (d f : A n → ℝ) :
    (∑ v with M ⊆ shared (v⁻¹ • (cut i j P).1) Y,
        |Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ d v * f v|) =
      slots n j * ∑ R ∈ choices (labels Y) ρ M.card,
        ∑ v with v⁻¹ • face (pick j M) P = R, |d v * f v| := by
  simp_rw [abs_mul]
  rw [← combine P ρ Y M (fun v => |d v|) (fun v => |f v|)]
  refine sum_congr rfl fun v _ => ?_
  unfold Six.MomentMarkers.restrict
  split <;> simp [abs_mul]

private theorem split_slots (n j b : ℕ) :
    slots n (b+j) = slots n j * slots (n-j) b := by
  rw [Nat.add_comm]
  unfold slots
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
      Nat.cast_mul,Nat.cast_mul,ih,Nat.sub_sub]
    ring

private theorem choices_cost (ρ : Tuples n j) (Y : Tuples n i)
    (room : 2*(b+j) ≤ n) :
    slots n j * ((choices (labels Y) ρ b).card * (slots n (b+j))⁻¹) ≤ (2*(i:ℝ)/n)^b := by
  have jp := slots_pos (show j ≤ n by omega)
  by_cases zero : n = 0
  · have : b = 0 := by omega
    have low := choices_card (labels Y) ρ b
    rw [this] at low ⊢
    simpa [slots,show j = 0 by omega] using low
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have lo : ((n:ℝ)/2)^b ≤ slots (n-j) b := by
    refine le_trans ?_ (Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_sub_le_descFactorial (n-j) b))
    rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show n ≤ (n-j+1-b)*2 by omega)
  have h := choices_card (labels Y) ρ b
  rw [lab] at h
  rw [split_slots, mul_inv, mul_left_comm, ← mul_assoc (slots n j), mul_inv_cancel₀ jp.ne',
    one_mul, ← div_eq_mul_inv]
  refine (div_le_div₀ (by positivity) h (by positivity) lo).trans_eq ?_
  rw [← div_pow, div_div_eq_mul_div, mul_comm]

private theorem pack (ρ : Tuples n j) (Y : Tuples n i) (room : 2*(b+j) ≤ n)
    (f : Tuples n (b+j) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ R, f R ≤ (slots n (b+j))⁻¹ * c) :
    slots n j * (∑ R ∈ choices (labels Y) ρ b, f R) ≤ (2*(i:ℝ)/n)^b * c := by
  have jp := slots_pos (show j ≤ n by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (choices_cost ρ Y room) hc)
  rw [mul_assoc,mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun R _ => bound R) jp.le

include l

private theorem mass (P : Tuples n j) (ρ : Tuples n j) (hj : j ≤ k) :
    (∑ v, |Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • P) ρ (diff μ ν) v|) ≤ 3 := by
  have jp := slots_pos (show j ≤ n by have := l.large; omega)
  calc
    _ = slots n j * ∑ v with v⁻¹ • P = ρ, |diff μ ν v| := by
      rw [sum_filter,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : v⁻¹ • P = ρ <;> simp [Six.MomentMarkers.restrict,h,slots,abs_mul]
    _ ≤ slots n j * (3 * (slots n j)⁻¹) :=
      mul_le_mul_of_nonneg_left (prescribed_mass l P ρ hj) jp.le
    _ = _ := by rw [mul_left_comm, mul_inv_cancel₀ jp.ne',mul_one]

/-- Direct, square and pin estimates for the same marked first-block event. -/
theorem row (P : Tuples n (i+j)) (ρ : Tuples n j) (Y : Tuples n i) (g : A n)
    (hj : h+j = k) (hi : i ≤ k) (hq : 1 ≤ q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    Row n k h q (fun v : A n => shared (v⁻¹ • (cut i j P).1) Y)
      (fun v => Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ
        (diff μ ν) v * pairing (moved u v) (moved u g)^4) := by
  have large := l.large
  have jp := slots_pos (show j ≤ n by omega)
  have ep : 0 ≤ eps n k := by unfold eps Six.MomentMarkers.precision; positivity
  let Q (M : Finset (Fin i)) := face (pick j M) P
  constructor
  · intro M hM
    rw [combine,abs_mul,abs_of_pos jp]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) jp.le).trans ?_
    have ratio : (2*(i:ℝ)/n)^M.card ≤ 1 := by
      have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := l.room; omega)
      apply pow_le_one₀ (by positivity)
      rw [div_le_iff₀ np, one_mul]
      exact_mod_cast (show 2*i ≤ n by omega)
    refine le_trans ?_ (mul_le_of_le_one_left ep ratio)
    refine pack ρ Y (by omega) _ ep fun R => ?_
    rw [mul_comm]
    exact prescribed_direct l (Q M) R g (by omega) norm
  · intro M _ hM
    rw [combine_abs]
    let L := (8*(q:ℝ))^(4*q+2) / slots (n-(M.card+j)) q
    have nn : 0 ≤ L := by unfold L slots; positivity
    have e : n-(k-h)-M.card = n-(M.card+j) := by omega
    rw [e]
    calc
      _ ≤ (2*(i:ℝ)/n)^M.card * (3 * L) := by
        refine pack ρ Y (by omega) _ (by positivity) fun R => ?_
        rw [mul_left_comm, ← mul_assoc]
        exact prescribed_square l (Q M) R g (by omega) hq hu norm (off.fewer _)
      _ ≤ _ := by
        rw [mul_left_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ep) (by positivity)
  · intro M hM
    rw [combine_abs, mul_comm (3:ℝ)]
    refine pack ρ Y (by omega) _ (by norm_num) fun R => ?_
    rw [mul_comm]
    refine le_trans ?_ (prescribed_mass l (Q M) R (by omega))
    refine sum_le_sum fun v _ => ?_
    rw [abs_mul, show 4 = 2*2 by decide, pow_mul,
      abs_of_nonneg (sq_nonneg (pairing (moved u v) (moved u g)^2))]
    have b := corr_le norm v g
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (sq_nonneg _) b)

/-- The joint marker bound of paper lines 802–839. The only distributional
inputs are ordinary mixing of the original, reference and mask laws.
No conditional probability law or harmonic moment estimate is assumed. -/
theorem markers_of_laws (F : Finset (Fin n)) (s : Scale n F.card i k h q)
    (hj : h+j = k) (P : Tuples n (i+j))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    {E : Finset (A n)} (mask : Law E)
    (hm : mask.Mixes (Tuples n (2*i)) (Six.MomentMarkers.precision n k)) :
    ((∑ ρ : Tuples n j, ∑ t ∈ E, mask.weight t * ∑ z,
      delta (fun v : A n => if v⁻¹ • (cut i j P).2 = ρ then
        (μ.weight v - ν.weight v) * hit F (labels (v⁻¹ • (cut i j P).1)) t.val else 0)
        (moved u) z ^ 2) / (n.descFactorial j : ℝ)) ≤
      (((F.card:ℝ)/n)^i / n.descFactorial j)^2 * (n:ℝ)^(-2*(q:ℝ)-k/2000) := by
  have hi := s.i_le
  have hk := l.room
  have hq : 1 ≤ q := by
    have : 1 ≤ (q:ℝ) := by linarith only [s.q_bounds.1]
    exact_mod_cast this
  exact markers F s hj E mask.weight (fun v : A n => v.val)
    (fun v : A n => v⁻¹ • (cut i j P).1) (fun v : A n => v⁻¹ • (cut i j P).2)
    (diff μ ν) (moved u) (accurate_of_mixes hm (by omega))
    (fun ρ => mass l _ ρ (by omega))
    (fun ρ w => row l P ρ (w⁻¹ • (cut i j P).1) w hj hi hq hu norm off)

end Six.MomentRow
end
end

section
/- Six/PromoFibre.lean -/
/-! Occupied records and the reciprocal fibre estimate, paper.tex 781–798,
1515, 2011 and 3076. The auxiliary set G of retained draws depends only
on the masks. A failed draw has the full word fibre. -/

noncomputable section

namespace Six.PromoFibre
open Finset

variable {ι δ κ V R : Type*} [DecidableEq ι] [DecidableEq δ] [DecidableEq κ]
variable (W : Finset ι) (D G : Finset δ) (r : ι × δ → κ)

/-- For each fixed word a retained record recovers the auxiliary draw. -/
def Recovers (W : Finset ι) (G : Finset δ) (r : ι × δ → κ) : Prop :=
  ∀ w ∈ W, Set.InjOn (fun d => r (w,d)) G

def cell (b : κ) := (W ×ˢ G).filter fun x => r x = b

def words (b : κ) := (cell W G r b).image Prod.fst

def fibre (x : ι × δ) : Finset ι := if x.2 ∈ G then words W G r (r x) else W

theorem mem_fibre (x : ι × δ) (hx : x.1 ∈ W) : x.1 ∈ fibre W G r x := by
  unfold fibre
  split
  · exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_product.mpr ⟨hx, ‹_›⟩, rfl⟩, rfl⟩
  · exact hx

theorem fibre_sub (x : ι × δ) : fibre W G r x ⊆ W := by
  unfold fibre
  split
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact (mem_product.mp (mem_filter.mp hy).1).1
  · exact Subset.rfl

omit [DecidableEq ι] [DecidableEq δ] in
theorem unique (hr : Recovers W G r) (b : κ) :
    Set.InjOn Prod.fst (cell W G r b : Set (ι × δ)) := by
  rintro ⟨w,d⟩ hx ⟨w',d'⟩ hy (he : w = w')
  subst w'
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hy,hb'⟩ := mem_filter.mp hy
  have h := hr w (mem_product.mp hx).1 (mem_product.mp hx).2 (mem_product.mp hy).2
    (hb.trans hb'.symm)
  exact Prod.ext rfl h

omit [DecidableEq δ] in
/-- Conditioning on a retained record gives a uniform sum over words. -/
theorem uniform (hr : Recovers W G r) (b : κ) (f : ι → ℝ) :
    ∑ x ∈ cell W G r b, f x.1 = ∑ w ∈ words W G r b, f w :=
  (sum_image (unique W G r hr b)).symm

theorem reciprocal_good (hr : Recovers W G r) :
    ∑ x ∈ W ×ˢ G, ((fibre W G r x).card : ℝ)⁻¹ = (((W ×ˢ G).image r).card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem r hx)
      (fun x => ((fibre W G r x).card : ℝ)⁻¹)]
  suffices ∀ b ∈ (W ×ˢ G).image r, ∑ x ∈ cell W G r b, ((fibre W G r x).card : ℝ)⁻¹ = 1 by
    simpa [cell] using (sum_congr rfl this)
  intro b hb
  obtain ⟨x,hx,hb⟩ := mem_image.mp hb
  have hp : 0 < ((cell W G r b).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,hb⟩⟩)
  calc
    _ = ∑ _ ∈ cell W G r b, ((words W G r b).card : ℝ)⁻¹ := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      simp only [fibre, (mem_product.mp hy).2, ite_true, he]
    _ = 1 := by
      rw [sum_const, nsmul_eq_mul, words, card_image_of_injOn (unique W G r hr b),
        mul_inv_cancel₀ hp.ne']

/-- Exact cost before conditioning, including the abandoned draws. -/
theorem reciprocal_sum (hW : W.Nonempty) (hG : G ⊆ D) (hr : Recovers W G r) :
    ∑ x ∈ W ×ˢ D, ((fibre W G r x).card : ℝ)⁻¹ =
      (((W ×ˢ G).image r).card : ℝ) + (D \ G).card := by
  have hw : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hW)
  have ht : (W ×ˢ G) ⊆ W ×ˢ D := fun _ hx =>
    mem_product.mpr ⟨(mem_product.mp hx).1, hG (mem_product.mp hx).2⟩
  have he : (W ×ˢ D) \ (W ×ˢ G) = W ×ˢ (D \ G) := by
    ext x; simp; tauto
  rw [← sum_sdiff ht, he, reciprocal_good W G r hr, add_comm]
  congr 1
  calc
    _ = ∑ _ ∈ W ×ˢ (D \ G), (W.card : ℝ)⁻¹ := by
      exact sum_congr rfl fun x hx => by simp only [fibre, (mem_sdiff.mp (mem_product.mp hx).2).2, ite_false]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, mul_comm (_:ℝ) (_:ℝ),
        inv_mul_cancel_left₀ hw.ne']

abbrev Trial (R V ι δ : Type*) := R × V × ι × δ

variable [Fintype R]

def trials (T : Type*) [Fintype T] (E : Finset V) (W : Finset ι) (D : Finset δ) :
    Finset (Trial T V ι δ) := univ ×ˢ (E ×ˢ (W ×ˢ D))

def mass (p : V → ℝ) (W : Finset ι) (D : Finset δ) (z : Trial R V ι δ) : ℝ :=
  (p z.2.1 / Fintype.card R) / ((W.card:ℝ) * D.card)

omit [DecidableEq ι] [DecidableEq δ] in
/-- Projecting away all the record data preserves the unrestricted mask law,
including the independent uniform second tuple. -/
theorem project (E : Finset V) (p : V → ℝ) (hW : W.Nonempty) (hD : D.Nonempty)
    (f : V → R → ℝ) :
    ∑ z ∈ trials R E W D, mass p W D z * f z.2.1 z.1 =
      (∑ t : R, ∑ v ∈ E, p v * f v t) / Fintype.card R := by
  have hw : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hW)
  have hd : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hD)
  simp only [trials, sum_product, mass, sum_div]
  refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    ← mul_assoc, mul_div_cancel₀ _ (mul_pos hw hd).ne', div_mul_eq_mul_div]

def J (G : R → V → Finset δ) (r : R → V → ι × δ → κ) (z : Trial R V ι δ) : Finset ι :=
  fibre W (G z.1 z.2.1) (r z.1 z.2.1) z.2.2

/-- Unrestricted reciprocal estimate. The allowance b is an arbitrary target,
for instance n^(-.094 k) in line 796 or n^(-.99 q) in line 1338. -/
theorem reciprocal [Nonempty R] (E : Finset V) (p : V → ℝ)
    (hp : ∀ v ∈ E, 0 ≤ p v) (htotal : ∑ v ∈ E, p v = 1)
    (hW : W.Nonempty) (hD : D.Nonempty)
    (keep : R → V → Finset δ) (code : R → V → ι × δ → κ)
    (hkeep : ∀ t v, v ∈ E → keep t v ⊆ D)
    (hrec : ∀ t v, v ∈ E → Recovers W (keep t v) (code t v))
    {b : ℝ}
    (hcount : ∀ t v, v ∈ E →
      (((W ×ˢ keep t v).image (code t v)).card : ℝ) + (D \ keep t v).card ≤
        b * (W.card * (D.card : ℝ))) :
    ∑ z ∈ trials R E W D, mass p W D z * ((J W keep code z).card : ℝ)⁻¹ ≤ b := by
  have hw : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr hW)
  have hd : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hD)
  have ht : (0:ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  rw [trials, sum_product]
  calc
    _ ≤ ∑ _t : R, ∑ v ∈ E, p v / Fintype.card R * b := by
      refine sum_le_sum fun t _ => ?_
      rw [sum_product]
      refine sum_le_sum fun v hv => ?_
      dsimp only [mass, J]
      rw [← mul_sum, reciprocal_sum W D _ _ hW (hkeep t v hv) (hrec t v hv)]
      have hnn := div_nonneg (div_nonneg (hp v hv) ht.le) (mul_pos hw hd).le
      refine (mul_le_mul_of_nonneg_left (hcount t v hv) hnn).trans_eq ?_
      rw [mul_comm b, ← mul_assoc, div_mul_cancel₀ _ (mul_pos hw hd).ne']
    _ = b := by
      rw [← sum_mul, ← sum_div, htotal, sum_const, card_univ, nsmul_eq_mul,
        ← mul_assoc, mul_div_cancel₀ _ ht.ne', one_mul]

end Six.PromoFibre
end
end

section
/- Six/MomentFinish.lean -/
/-!
# Conditional correlations after recording both blocks

Paper lines 773–867. Use the actual tuple laws on the alternating group, the
uniform second tuple and the complete record fibre, including failed draws.
-/

noncomputable section
open Finset Real Babai Babai.Alt
open Six.MomentGram Six.MomentTrace Six.PromoFibre
open scoped Classical
namespace Six.MomentFinish

variable {n i j k q h : ℕ} {δ γ : Type} {B E : Finset (A n)} {μ : Law B}

theorem projection (W : Finset (A n)) (D : Finset δ)
    (mask : Law E) (hW : W.Nonempty) (hD : D.Nonempty) :
    Projects (trials (Tuples n j) E W D) (mass mask.weight W D)
      (fun t => t.2.1) Prod.fst mask := by
  intro f
  have e := PromoFibre.project W D E mask.weight hW hD f
  rwa [tuple_card] at e

theorem law_conditions (F : Finset (Fin n)) (sc : MomentMarkers.Scale n F.card i k h q)
    (mix : μ.Mixes (Tuples n k) (MomentMarkers.precision n k)) :
    MomentRow.Laws μ (MomentTrace.uniform n) k := by
  have hr : 8*k ≤ n := by
    have h : 8 * (k:ℝ) ≤ n := by
      refine (mul_le_mul sc.huge sc.small (by positivity) (by positivity)).trans ?_
      rw [← rpow_add sc.pos]
      exact rpow_le_self_of_one_le sc.one (by norm_num)
    exact_mod_cast h
  have hk := sc.big
  have room : 2*k+2 ≤ n := by omega
  exact ⟨by omega,room,mix,MomentSharp.exact_unif room _ le_rfl⟩

variable [DecidableEq δ] [DecidableEq γ]

/-- The left side of the joint estimate, after revealing a first word X and
its record. Given these data, Y is uniform on the fibre. -/
def meanSquare (F : Finset (Fin n)) (P : Tuples n (i+j)) (u : Tuples n q → ℝ)
    (μ : Law B) (mask : Law E) (W : Finset (A n)) (D : Finset δ)
    (keep : Tuples n j → A n → Finset δ)
    (code : Tuples n j → A n → A n × δ → γ) : ℝ :=
  ∑ t ∈ trials (Tuples n j) E W D, mass mask.weight W D t *
    ((∑ y ∈ J W keep code t, ∑ v : A n with v⁻¹ • P ∈ event F t.2.1 t.1 i,
      μ.weight v * (∑ z, u (v • (t.2.2.1 • z)) * u (v • (y • z))) ^ 2) /
        ((J W keep code t).card:ℝ))

/-- Paper lines 840–865. From the two mixing estimates and the combinatorial
record and separation hypotheses, the correlation is small on average. -/
theorem joint_estimate
    (F : Finset (Fin n)) (sc : MomentMarkers.Scale n F.card i k h q) (hj : h+j = k)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hlow : 11112 ≤ (q : ℝ)) (hhigh : (q : ℝ) ≤ 0.097 * (k:ℝ))
    (μ : Law B) (mask : Law E) (W : Finset (A n)) (D : Finset δ)
    (hW : W.Nonempty) (hD : D.Nonempty)
    (keep : Tuples n j → A n → Finset δ)
    (code : Tuples n j → A n → A n × δ → γ)
    (hkeep : ∀ t v, v ∈ E → keep t v ⊆ D)
    (hrec : ∀ t v, v ∈ E → Recovers W (keep t v) (code t v))
    (hcount : ∀ t v, v ∈ E →
      (((W ×ˢ keep t v).image (code t v)).card : ℝ) + (D \ keep t v).card ≤
        (n:ℝ)^(-0.094*(k:ℝ)) * (W.card * (D.card : ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.677 : ℝ))
    (mix : μ.Mixes (Tuples n k) (MomentMarkers.precision n k))
    (hm : mask.Mixes (Tuples n (2*i)) (MomentMarkers.precision n k)) :
    meanSquare F P u μ mask W D keep code ≤
      base n F.card i j * (n:ℝ)^(-0.3229*(q:ℝ)) := by
  have room : j ≤ n := by have := sc.room; omega
  have : Nonempty (Tuples n j) := ⟨Fin.castLEEmb room⟩
  have proj := projection (j:=j) W D mask hW hD
  have recip := PromoFibre.reciprocal W D E mask.weight (fun v _ => mask.weight_nonneg v)
    mask.sum_weight hW hD keep code hkeep hrec hcount
  refine trace_of_entry F sc hj P hu norm off hpref hlow hhigh μ mask
    (trials (Tuples n j) E W D) (mass mask.weight W D) (fun t => t.2.1) Prod.fst
    ?_ proj (J W keep code) (fun y => y.val) (fun t => t.2.2.1) ?_ ?_ recip ?_
  · intro t _
    exact div_nonneg (div_nonneg (mask.weight_nonneg _) (by positivity)) (by positivity)
  · intro t ht
    exact mem_fibre W (keep t.1 t.2.1) (code t.1 t.2.1) t.2.2
      (mem_product.mp (mem_product.mp (mem_product.mp ht).2).2).1
  · intro t _ y hy y' hy' diff
    have sub : J W keep code t ⊆ W :=
      fibre_sub W (keep t.1 t.2.1) (code t.1 t.2.1) t.2.2
    exact hsep y (sub hy) y' (sub hy') diff
  · exact MomentRow.markers_of_laws (law_conditions F sc mix) F sc hj P hu norm off mask hm

#print axioms joint_estimate
#print axioms Six.MomentSharp.sharp_uniform

end Six.MomentFinish
end
end

section
/- Reduction/OverlapBase.lean -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p h q : ℕ} {T : Type} {D : Finset T} {B : Finset (A n)}

def labels (P : Tuples n p) : Finset (Fin n) := univ.map P
def hits (P : Tuples n p) (v w : A n) :=
  (labels (v⁻¹ • P) ∩ labels (w⁻¹ • P)).card
def wt (P : Tuples n p) (a : ℝ) (v w : A n) : ℝ :=
  (n:ℝ)^(a * (hits P v w:ℝ))

def Joint (π₀ : Law D) (E : T → A n → Prop) (P : Tuples n p) (U : ℝ) : Prop :=
  ∀ v w : A n, π₀.prob (fun t => E t v ∧ E t w) ≤ U * wt P (53/100) v w

def Window (μ : Law B) (P : Tuples n p) (q : ℕ) (J : ℝ) : Prop :=
  ∀ {h : ℕ}, h ≤ 2*q → ∀ x : Tuples n h, Apart P x → ∀ w : A n,
  μ.mean (fun v => wt P (64/100) v w * bit (v⁻¹ • x = w⁻¹ • x)) ≤ J * (slots n h)⁻¹

def corr (μ : Law B) (E : A n → Prop) {X : Type} (Z : A n → X → ℝ) (x : X) : ℝ :=
  μ.mean (fun v => bit (E v) * Z v x)

def mark (x : Tuples n h) (v : A n) (z : Tuples n h) : ℝ := bit (v⁻¹ • x = z)
def moved (u : Tuples n q → ℝ) (v : A n) (z : Tuples n q) : ℝ := u (v • z)

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapLight.lean -/
/-! A light transition column is a quadratic form on the suffix. Bounding
the weighted mean square of this form needs only the suffix second moment. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap

variable {n q h : ℕ} {B C : Finset (A n)} {X : Type} [Fintype X]

private lemma row_cs (f : X → ℝ) (a : X × X → ℝ) (hf : energy f ≤ 1) :
    pairing a (squareVec f) ^ 2 ≤ ∑ i, pairing f (fun j => a (i,j)) ^ 2 := by
  let b (i : X) := pairing f (fun j => a (i,j))
  have e : pairing a (squareVec f) = pairing f b := by
    unfold pairing
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [b,pairing,mul_sum,squareVec]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  exact (pairing_sq f b).trans (mul_le_of_le_one_left (energy_nonneg _) hf)

private lemma column (μ : Law B) (E : A n → Prop) (Z : A n → X → ℝ)
    (hz : ∀ v, energy (Z v) ≤ 1) (a : X × X → ℝ) :
    μ.mean (fun v => bit (E v) * pairing a (squareVec (Z v)) ^ 2) ≤
      energy a * √(energy (corr μ E (fun v => squareVec (Z v)))) := by
  let M := corr μ E (fun v => squareVec (Z v))
  have bound (t : X → ℝ) :
      μ.mean (fun v => bit (E v) * pairing (Z v) t ^ 2) ≤ energy t * √(energy M) := by
    rw [weighted_square μ (fun v => bit (E v)) Z t,mul_comm (energy t)]
    have h := Real.sqrt_le_sqrt (pairing_sq M (squareVec t))
    rw [Real.sqrt_sq_eq_abs,square_energy,Real.sqrt_mul (energy_nonneg _),
      Real.sqrt_sq (energy_nonneg _)] at h
    exact (le_abs_self _).trans h
  refine le_trans (μ.mono (fun v _ => mul_le_mul_of_nonneg_left
    (row_cs (Z v) a (hz v)) (bit_pos (E v)))) ?_
  simp_rw [mul_sum]
  rw [μ.linear_sum univ (fun i v => bit (E v) * pairing (Z v) (fun j => a (i,j)) ^ 2),
    energy_rows a,sum_mul]
  exact sum_le_sum fun i _ => bound (fun j => a (i,j))

theorem light_bound (μ : Law B) (E : A n → Prop) (ν : Law C) {τ : ℝ} (ht : 0 ≤ τ)
    {u : Tuples n q → ℝ} (norm : energy u ≤ 1) (s : Shape q h) (hs : Full s) :
    μ.mean (fun v => bit (E v) * energy (signedTerm ν τ s u v)) ≤
      (slots n h * τ) * √(energy (corr μ E (fun v => squareVec (moved u v)))) := by
  let a (y : Tuples n h) := Babai.marginal (pairAt s) (fun z => ν.light τ z y)
  have small (y : Tuples n h) : energy (a y) ≤ τ :=
    (energy_marginal hs.inj _).trans_le (ν.light_energy ht y)
  have form (v : A n) (y : Tuples n h) :
      signedTerm ν τ s u v y = pairing (a y) (squareVec (moved u v)) := by
    unfold a
    rw [marginal_test]
    exact sum_congr rfl fun z _ => mul_comm _ _
  have hz (v : A n) : energy (moved u v) ≤ 1 := (energy_action u v).trans_le norm
  change μ.mean (fun v => bit (E v) * ∑ y, signedTerm ν τ s u v y ^ 2) ≤ _
  simp_rw [form,mul_sum]
  rw [μ.linear_sum univ (fun y v => bit (E v) * pairing (a y) (squareVec (moved u v)) ^ 2),
    ← slots_card,mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun y _ => (column μ E (moved u) hz (a y)).trans
    (mul_le_mul_of_nonneg_right (small y) (Real.sqrt_nonneg _))

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapHeavy.lean -/
/-! The large entries of the transition matrix are paid for by collisions of
the inverse images. We keep the indicator of prefix success unnormalised. -/

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical

variable {n h : ℕ} {B C : Finset (A n)} {ν : Law C} {τ β : ℝ}

private lemma row_energy (tail : ν.Tail (Tuples n h) τ β) :
    energy (ν.heavyRow τ : Tuples n h → ℝ) ≤ slots n h * β := by
  have size : ∑ z : Tuples n h, ν.heavyRow τ z ≤ slots n h * β := by
    unfold Law.heavyRow
    rw [sum_comm,← slots_card]
    exact tail
  refine le_trans (sum_le_sum ?_) size
  intro z _
  have nn : 0 ≤ ν.heavyRow τ z := sum_nonneg fun _ _ => ν.heavy_nn _ _ _
  have one : ν.heavyRow τ z ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (ν.mass_sum (fun g => g⁻¹ • z)
      (D:=univ) (fun _ _ => mem_univ _)).le
    intro y _
    refine ((le_add_of_nonneg_left (ν.light_nn τ z y)).trans_eq
      (ν.split_kernel τ z y)).trans ?_
    exact ν.prob_mono (fun g _ e => inv_smul_eq_iff.mpr e.symm)
  rw [sq]
  exact mul_le_of_le_one_left nn one

private lemma row_pair (μ : Law B) (E : A n → Prop)
    (tail : ν.Tail (Tuples n h) τ β) (x : Tuples n h) :
    μ.mean (fun v => bit (E v) * ν.heavyRow τ (v⁻¹ • x)) ≤
      √(slots n h * β) * √(energy (corr μ E (mark x))) := by
  let b : Tuples n h → ℝ := ν.heavyRow τ
  have e (v : A n) : bit (E v) * b (v⁻¹ • x) =
      ∑ z, b z * (bit (E v) * mark x v z) := by
    rw [sum_eq_single_of_mem (v⁻¹ • x) (mem_univ _) (fun _ _ ne => by
      rw [mark,bit_no (Ne.symm ne),mul_zero,mul_zero]),mark,bit_yes rfl,mul_one,mul_comm]
  change μ.mean (fun v => bit (E v) * b (v⁻¹ • x)) ≤ _
  rw [μ.congr (fun v _ => e v),μ.linear_sum univ
    (fun z v => b z * (bit (E v) * mark x v z))]
  simp_rw [μ.scale]
  have a := Real.sqrt_le_sqrt (pairing_sq b (corr μ E (mark x)))
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (energy_nonneg _)] at a
  exact ((le_abs_self _).trans a).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (row_energy tail)) (Real.sqrt_nonneg _))

/-- The collision bound controls the averaged square of the heavy part,
including the correct weight of each tuple in the original section. -/
theorem heavy_bound (μ : Law B) (E : A n → Prop) {ν : Law C} {τ β : ℝ}
    (tail : ν.Tail (Tuples n h) τ β) (f : Tuples n h → ℝ) :
    μ.mean (fun v => bit (E v) * energy (fun y : Tuples n h =>
      ∑ z, ν.heavy τ z y * f (v • z))) ≤
    ∑ x : Tuples n h, (f x)^2 * (√(slots n h * β) * √(energy (corr μ E (mark x)))) := by
  have each (v : A n) : energy (fun y : Tuples n h =>
      ∑ z, ν.heavy τ z y * f (v • z)) ≤
      ∑ x : Tuples n h, (f x)^2 * ν.heavyRow τ (v⁻¹ • x) := by
    let g (z : Tuples n h) := f (v • z)
    have j : energy (fun y : Tuples n h => ∑ z, ν.heavy τ z y * g z) ≤
        ν.mean (fun a => energy (ν.omitted g τ a)) := by
      unfold energy
      rw [ν.linear_sum univ (fun y a => (ν.omitted g τ a y)^2)]
      refine sum_le_sum fun y _ => ?_
      exact (congrArg (fun s : ℝ => s^2) (ν.heavy_apply g τ y)).le.trans
        (ν.jensen (fun a => ν.omitted g τ a y))
    rw [ν.lost] at j
    refine j.trans_eq ?_
    rw [← Equiv.sum_comp (MulAction.toPerm v : Equiv.Perm (Tuples n h))
      (fun x => (f x)^2 * ν.heavyRow τ (v⁻¹ • x))]
    exact sum_congr rfl fun z _ => by
      change ν.heavyRow τ z * f (v • z)^2 = f (v • z)^2 * ν.heavyRow τ (v⁻¹ • v • z)
      exact (mul_comm _ _).trans (congrArg (fun y : Tuples n h =>
        f (v • z)^2 * ν.heavyRow τ y) (inv_smul_smul v z).symm)
  refine (μ.mono (fun v _ => mul_le_mul_of_nonneg_left (each v) (bit_pos (E v)))).trans ?_
  simp_rw [mul_sum]
  rw [μ.linear_sum univ (fun x v => bit (E v) * ((f x)^2 * ν.heavyRow τ (v⁻¹ • x)))]
  refine sum_le_sum fun x _ => ?_
  simp_rw [mul_left_comm (bit (E _)) ((f x)^2)]
  rw [μ.scale]
  exact mul_le_mul_of_nonneg_left (row_pair μ E tail x) (sq_nonneg _)

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapShape.lean -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q h k d : ℕ} {T : Type} {D : Finset T} {B C : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U L R τ β : ℝ} {u : Tuples n q → ℝ}


private lemma root_avg (ρ : Law D) (f : T → ℝ) (pos : ∀ t, 0 ≤ f t)
    (avg : ρ.mean f ≤ L) : ρ.mean (fun t => √(f t)) ≤ √L := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  have h := ρ.jensen (fun t => √(f t))
  simp only [sq_sqrt (pos _)] at h
  rw [sq_sqrt ((ρ.lower f 0 (fun t _ => pos t)).trans avg)]
  exact h.trans avg

private lemma split_energy (ν : Law C) (τ : ℝ) (s : Shape q h)
    (u : Tuples n q → ℝ) (v : A n) :
    energy (fun y => gram ν (shifted u v) (pairAt s y)) ≤
      2 * (energy (signedTerm ν τ s u v) +
        energy (fun y : Tuples n h => ∑ z, ν.heavy τ z y * tensor s u (v • z))) := by
  unfold energy
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun y _ => ?_
  let f := fun z : Tuples n h => tensor s u (v • z)
  have eq : gram ν (shifted u v) (pairAt s y) =
      signedTerm ν τ s u v y + ∑ z, ν.heavy τ z y * f z := by
    change ν.mean (fun a => f (a • y)) = _
    refine (ν.kernel_apply f y).symm.trans ?_
    unfold signedTerm pairing
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← ν.split_kernel τ,add_mul]
    exact congrArg (fun x => x + ν.heavy τ z y * f z) (mul_comm _ _)
  refine le_trans (congrArg (fun c : ℝ => c^2) eq).le ?_
  change (signedTerm ν τ s u v y + ∑ z, ν.heavy τ z y * f z)^2 ≤
    2 * (signedTerm ν τ s u v y ^ 2 + (∑ z, ν.heavy τ z y * f z)^2)
  nlinarith only [sq_nonneg (signedTerm ν τ s u v y - ∑ z, ν.heavy τ z y * f z)]

theorem shape_bound (μ : Law B) (E : T → A n → Prop) (ρ : Law D)
    {J : T → Finset (A n)} (ν : ∀ t, Law (J t)) (ht : 0 ≤ τ)
    (tail : ∀ t, (ν t).Tail (Tuples n h) τ β)
    (norm : energy u ≤ 1) (off : Avoids P u) (s : Shape q h) (hs : Full s)
    (li : ρ.mean (fun t => energy (corr μ (E t) (fun v => squareVec (moved u v)))) ≤ L)
    (he : ∀ x : Tuples n h, Apart P x → ρ.mean (fun t => energy (corr μ (E t) (mark x))) ≤ R) :
    ρ.mean (fun t => μ.mean (fun v => bit (E t v) *
        energy (fun y => gram (ν t) (shifted u v) (pairAt s y)))) ≤
      2 * (slots n h * τ * √L + √(slots n h * β) * √R) := by
  let f := tensor s u
  let l (t : T) := energy (corr μ (E t) (fun v => squareVec (moved u v)))
  let g (x : Tuples n h) (t : T) := energy (corr μ (E t) (mark x))
  let b := √(slots n h * β)
  have main (t : T) : μ.mean (fun v => bit (E t v) *
      energy (fun y => gram (ν t) (shifted u v) (pairAt s y))) ≤
      2 * (slots n h * τ * √(l t) + ∑ x, f x ^ 2 * (b * √(g x t))) := by
    refine (μ.mono (fun v _ => mul_le_mul_of_nonneg_left
      (split_energy (ν t) τ s u v) (bit_pos (E t v)))).trans ?_
    simp_rw [mul_left_comm (bit _) 2,mul_add (bit _)]
    rw [μ.scale,μ.mean_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (light_bound μ (E t) (ν t) ht norm s hs)
      (heavy_bound μ (E t) (tail t) f)) (by norm_num)
  refine (ρ.mono (fun t _ => main t)).trans ?_
  rw [ρ.scale,ρ.mean_add,ρ.scale,ρ.linear_sum univ
    (fun x t => f x ^ 2 * (b * √(g x t)))]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (root_avg ρ l (fun t => energy_nonneg _) li) (mul_nonneg (by unfold slots; positivity) ht)) ?_)
    (by norm_num)
  have ef : energy f ≤ 1 := by
    have e := energy_on hs.inj (squareVec u)
    rw [square_energy] at e
    exact e.trans (by nlinarith [energy_nonneg u])
  have bn : 0 ≤ b := sqrt_nonneg _
  refine le_trans ?_ (mul_le_of_le_one_left (mul_nonneg bn (sqrt_nonneg R)) ef)
  unfold energy
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [ρ.scale,ρ.scale]
  by_cases hx : f x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (root_avg ρ (g x) (fun t => energy_nonneg _) (he x (off.tensor hs x hx))) bn) (sq_nonneg _)

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapSquare.lean -/
/-! Squaring a weighted average exposes two independent copies of the word. -/

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p h : ℕ} {T : Type} {D : Finset T} {B : Finset (A n)}

private lemma pair_corr {X : Type} [Fintype X] (μ : Law B) (E : A n → Prop)
    (Z : A n → X → ℝ) (b : X → ℝ) :
    pairing (corr μ E Z) b = μ.mean (fun v => bit (E v) * pairing (Z v) b) := by
  unfold pairing corr
  simp_rw [Finset.mul_sum]
  rw [μ.linear_sum univ (fun x v => bit (E v) * (Z v x * b x))]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm, ← μ.scale]
  exact μ.congr fun v _ => by ring

private lemma energy_corr {X : Type} [Fintype X] (μ : Law B) (E : A n → Prop)
    (Z : A n → X → ℝ) :
    energy (corr μ E Z) = μ.mean (fun w => μ.mean (fun v =>
      pairing (Z v) (Z w) * bit (E v ∧ E w))) := by
  rw [← pairing_self, pair_corr]
  apply μ.congr
  intro w _
  have flip : pairing (Z w) (corr μ E Z) = pairing (corr μ E Z) (Z w) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [flip, pair_corr, ← μ.scale]
  exact μ.congr fun v _ => by rw [bit_and]; ring

theorem corr_square {X : Type} [Fintype X] (μ : Law B) {π₀ : Law D}
    {E : T → A n → Prop} {P : Tuples n p} {U : ℝ} (joint : Joint π₀ E P U)
    (Z : A n → X → ℝ) (pos : ∀ v w, 0 ≤ pairing (Z v) (Z w)) :
    π₀.mean (fun t => energy (corr μ (E t) Z)) ≤
      U * μ.mean (fun w => μ.mean (fun v => wt P (53/100) v w * pairing (Z v) (Z w))) := by
  simp_rw [energy_corr]
  rw [π₀.swap μ (fun t w => μ.mean (fun v => pairing (Z v) (Z w) *
    bit (E t v ∧ E t w))), ← μ.scale]
  apply μ.mono
  intro w _
  rw [π₀.swap μ (fun t v => pairing (Z v) (Z w) * bit (E t v ∧ E t w)), ← μ.scale]
  apply μ.mono
  intro v _
  rw [π₀.scale]
  exact (mul_le_mul_of_nonneg_left (joint v w) (pos v w)).trans_eq (by ring)

theorem mark_pair (x : Tuples n h) (v w : A n) :
    pairing (mark x v) (mark x w) = bit (v⁻¹ • x = w⁻¹ • x) := by
  unfold pairing mark
  rw [sum_eq_single_of_mem (w⁻¹ • x) (mem_univ _)]
  · rw [bit_yes rfl,mul_one]
  intro z _ hz
  rw [bit_no (Ne.symm hz),mul_zero]

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapHarmonic.lean -/
/-!
The single-vector moment for two independent relabellings. Specialise the
incidence cancellation of Harmonic.lean to two factors. Then test against an
arbitrary fixed vector using the shape argument of Covariance.lean.
-/

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical

variable {n q h k : ℕ} {B : Finset (A n)} {μ : Law B}
  {u : Tuples n q → ℝ} {s : Shape q h}

private lemma two_factors (hs : Full s) (hu : Harmonic u) (norm : energy u ≤ 1) :
    |∑ z, tensor s u z| ≤ (h.factorial : ℝ) := by
  let a (j : Bool) (l : Fin q) := if j then s.1 l else s.2 l
  have cov : Incidence.covers a := by
    intro i
    rcases hs i with ⟨l,e⟩ | ⟨l,e⟩
    · exact ⟨true,(Incidence.mem_letters _ _ _).mpr ⟨l,e⟩⟩
    · exact ⟨false,(Incidence.mem_letters _ _ _).mpr ⟨l,e⟩⟩
  have e (z : Tuples n h) : tensor s u z = Incidence.form a u z := by
    rw [Incidence.form,Fintype.prod_bool]
    unfold tensor
    simp_rw [← padded_at u]
    rfl
  simp_rw [e]
  simpa only [Fintype.card_fin] using Incidence.signed a hu norm cov

private lemma two_entry (hk : k+2 ≤ n) (hh : h ≤ 2*q) (hq : 2*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (hs : Full s) (z : Tuples n h) :
    |gram μ (moved u) (pairAt s z)| ≤ (((2*q).factorial:ℝ)+1) * (slots n h)⁻¹ := by
  let P : Tuples n 0 := Fin.castLEEmb (Nat.zero_le n)
  have off : Avoids P (tensor s u) := fun _ _ i => Fin.elim0 i
  have fixed (v : A n) : v • P = P := Function.Embedding.ext (fun i => Fin.elim0 i)
  have b := one_pin (marginal hm hk (show 0+h ≤ k by omega))
    (by unfold precision; positivity) P P z off
  simp only [fun v => bit_yes (fixed v),one_mul,Nat.zero_add] at b
  refine b.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (slots_pos (by omega)).le))
  exact add_le_add ((two_factors hs hu norm).trans (Nat.cast_le.mpr (Nat.factorial_le hh)))
    (precision_mass (by omega) (by omega) (tensor_unit norm s))

theorem harmonic_bound (hk : k+2 ≤ n) (hn : 2*k ≤ n) (hq : 2*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (w : A n) :
    μ.mean (fun v => pairing (moved u v) (moved u w) ^ 2) ≤
      patternLoss q * (slots n q)⁻¹ := by
  let g := moved u w
  have gn : energy g ≤ 1 := (energy_action u w).trans_le norm
  have hp := slots_pos (show q ≤ n by omega)
  rw [gram_pair]
  refine (pairing_abs (gram μ (moved u)) (squareVec g)).trans ?_
  unfold patternLoss
  rw [mul_assoc]
  refine shape_sum _ (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity) ?_
  intro b _ hb t ht
  have slot := slots_pos (show b ≤ n by omega)
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (two_entry hk hb hq hm hu norm ht z) (abs_nonneg (squareVec g (pairAt t z)))).trans ?_
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (inv_mul_le_iff₀ slot).mpr ((pair_energy (by omega) t g).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) gn) slot.le))

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapMoments.lean -/
/-!
Both estimates use the same overlap bound. On the light side few shared labels
leave the harmonic saving intact, and many shared labels pay for themselves.
-/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p h q k : ℕ} {T : Type} {D : Finset T} {B : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U : ℝ} {u : Tuples n q → ℝ}

theorem heavy_moment (hn : 1 ≤ n) (hU : 0 ≤ U) (joint : Joint ρ E P U)
    (win : Window μ P q J) (le : h ≤ 2*q) (x : Tuples n h) (off : Apart P x) :
    ρ.mean (fun t => energy (corr μ (E t) (mark x))) ≤ U * (J * (slots n h)⁻¹) := by
  have pos (v w : A n) : 0 ≤ pairing (mark x v) (mark x w) := by
    rw [mark_pair]
    exact bit_pos _
  refine (corr_square μ joint (mark x) pos).trans (mul_le_mul_of_nonneg_left ?_ hU)
  apply μ.cap
  intro w _
  refine le_trans ?_ (win le x off w)
  apply μ.mono
  intro v _
  rw [mark_pair]
  apply mul_le_mul_of_nonneg_right _ (bit_pos _)
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

private lemma no_suffix (win : Window μ P q J) (w : A n) :
    μ.mean (fun v => wt P (64/100) v w) ≤ J := by
  let x : Tuples n 0 := Fin.castLEEmb (Nat.zero_le n)
  have off : Apart P x := fun _ j => Fin.elim0 j
  have same (v : A n) : v⁻¹ • x = w⁻¹ • x := Function.Embedding.ext fun i => Fin.elim0 i
  simpa only [fun v => bit_yes (same v),mul_one,slots,Nat.descFactorial_zero,Nat.cast_one,inv_one]
    using win (Nat.zero_le (2*q)) x off w

private lemma split_hits (hn : 1 ≤ n) (v w : A n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    wt P (53/100) v w * a ≤
      (n:ℝ)^((53/100:ℝ)*q) * a + (n:ℝ)^(-(11/100:ℝ)*q) * wt P (64/100) v w := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  unfold wt
  rcases le_total (hits P v w) q with small | large
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le one
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) (by norm_num))) ha
  refine le_add_of_nonneg_of_le (by positivity) ((mul_le_of_le_one_right (by positivity) ha').trans ?_)
  rw [← rpow_add (zero_lt_one.trans_le one)]
  exact rpow_le_rpow_of_exponent_le one (by
    linarith only [show (q:ℝ) ≤ hits P v w from Nat.cast_le.mpr large])

theorem light_moment (hn : 1 ≤ n) (hU : 0 ≤ U) (joint : Joint ρ E P U)
    (win : Window μ P q J) (hk : k+2 ≤ n) (large : 2*k ≤ n) (hq : 2*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hu : Harmonic u) (norm : energy u ≤ 1) :
    ρ.mean (fun t => energy (corr μ (E t) (fun v => squareVec (moved u v)))) ≤
      U * ((n:ℝ)^((53/100:ℝ)*q) * (patternLoss q * (slots n q)⁻¹) +
        (n:ℝ)^(-(11/100:ℝ)*q)*J) := by
  have pos (v w : A n) : 0 ≤ pairing (squareVec (moved u v)) (squareVec (moved u w)) := by
    rw [square_pair]
    exact sq_nonneg _
  have bound (v : A n) : energy (moved u v) ≤ 1 := (energy_action u v).trans_le norm
  refine (corr_square μ joint (fun v => squareVec (moved u v)) pos).trans
    (mul_le_mul_of_nonneg_left ?_ hU)
  apply μ.cap
  intro w _
  simp_rw [square_pair]
  have small (v : A n) : pairing (moved u v) (moved u w) ^ 2 ≤ 1 :=
    (pairing_sq _ _).trans ((mul_le_of_le_one_left (energy_nonneg _) (bound v)).trans (bound w))
  refine le_trans (μ.mono (fun v _ => split_hits (P:=P) (q:=q) hn v w (sq_nonneg _) (small v))) ?_
  rw [μ.mean_add,μ.scale,μ.scale]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (harmonic_bound hk large hq hm hu norm w) (by positivity))
    (mul_le_mul_of_nonneg_left (no_suffix win w) (by positivity))

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapMax.lean -/
namespace Babai.Alt.Overlap
open Finset

/-- Maximise over all large fibres at each auxiliary choice. The hypothesis
    for arbitrary selections then controls the mean of these maxima. -/
theorem fibre_choice {n : ℕ} {T : Type} {D : Finset T} (ρ : Law D)
    (B : Finset (A n)) {H c : ℝ} (hh : 0 < H) (hb : H ≤ (B.card:ℝ))
    (f : T → (J : Finset (A n)) → J.Nonempty → ℝ)
    (nn : ∀ t J hj, 0 ≤ f t J hj)
    (avg : ∀ (J : T → Finset (A n)) (hj : ∀ t, (J t).Nonempty),
      (∀ t, J t ⊆ B) → (∀ t, H ≤ ((J t).card:ℝ)) →
      ρ.mean (fun t => f t (J t) (hj t)) ≤ c) :
    ∃ r : T → ℝ, (∀ t ∈ D, 0 ≤ r t) ∧ ρ.mean r ≤ c ∧
      ∀ t ∈ D, ∀ J ⊆ B, H ≤ (J.card:ℝ) → ∀ hj : J.Nonempty, f t J hj ≤ r t := by
  classical
  let pool := B.powerset.filter fun J => H ≤ (J.card : ℝ)
  have mem (J : Finset (A n)) : J ∈ pool ↔ J ⊆ B ∧ H ≤ (J.card : ℝ) := by
    simp only [pool, mem_filter, mem_powerset]
  have ready : pool.Nonempty := ⟨B, (mem B).mpr ⟨Subset.rfl, hb⟩⟩
  let g (t : T) (J : Finset (A n)) := if hj : J.Nonempty then f t J hj else 0
  choose J hJ hi using fun t : T => pool.exists_max_image (g t) ready
  have big (t : T) := ((mem _).mp (hJ t)).2
  have hj (t : T) : (J t).Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le (big t)))
  refine ⟨fun t => f t (J t) (hj t), fun t _ => nn t _ _,
    avg J hj (fun t => ((mem _).mp (hJ t)).1) big, ?_⟩
  intro t _ K sub sz hk
  simpa only [g, dite_eq_left hk, dite_eq_left (hj t)] using hi t K ((mem K).mpr ⟨sub, sz⟩)

end Babai.Alt.Overlap
end

section
/- Reduction/OverlapWindow.lean -/
/-!
Bound the weighted collision with an arbitrary fixed inverse prefix.
Each realised overlap is covered by a set of at most k-h positions.
A sum over all subsets costs 2^p and needs just the ordinary pin estimate.
-/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p h q k : ℕ} {B : Finset (A n)} {μ : Law B}

private def windowIndex (I : Finset (Fin p)) : Fin I.card ↪ Fin p :=
  I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private lemma windowIndex_mem (I : Finset (Fin p)) (i : Fin I.card) :
    windowIndex I i ∈ I := (I.equivFin.symm i).property

private def test (P : Tuples n p) (x : Tuples n h) (w : A n)
    (I : Finset (Fin p)) (v : A n) : ℝ :=
  ((n:ℝ)^(96/100:ℝ))^I.card *
    bit (pin ((windowIndex I).trans P) (labels (w⁻¹ • P)) v ∧ v⁻¹ • x = w⁻¹ • x)

private lemma test_nn (P : Tuples n p) (x : Tuples n h) (w : A n)
    (I : Finset (Fin p)) (v : A n) : 0 ≤ test P x w I v :=
  mul_nonneg (by positivity) (bit_pos _)

private lemma test_bound (hk : k+2 ≤ n) (hn : 2*k ≤ n)
    (small : 2*(p:ℝ) ≤ (n:ℝ)^(4/100:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k)) (P : Tuples n p)
    (x : Tuples n h) (hx : Apart P x) (w : A n)
    (I : Finset (Fin p)) (hi : I.card + h ≤ k) :
    μ.mean (test P x w I) ≤ 2 * (slots n h)⁻¹ := by
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have pos := zero_lt_one.trans_le one
  have eps : 0 ≤ precision n k := by unfold precision; positivity
  have e : precision n k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
  have cardF : (labels (w⁻¹ • P)).card = p := by simp [labels]
  have pin' := pin_inversepoint (marginal hm hk hi) eps
    (labels (w⁻¹ • P)) (w⁻¹ • x)
    (show Apart ((windowIndex I).trans P) x from fun i => hx (windowIndex I i))
  rw [cardF] at pin'
  have g := pin'.trans (pay_slots (by omega) (by omega) p
    (by linarith only [eps]) (by linarith only [e] : 1 + precision n k ≤ (2:ℝ)))
  have top : (n:ℝ)^(96/100:ℝ) * (2*p/n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ pos,one_mul]
    refine (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (n:ℝ)^(96/100:ℝ))).trans_eq ?_
    rw [← Real.rpow_add pos,show (96/100:ℝ)+4/100 = 1 by norm_num,Real.rpow_one]
  have save : ((n:ℝ)^(96/100:ℝ))^I.card * chargePins n p I.card ≤ 1 := by
    rw [chargePins,← mul_pow]
    exact pow_le_one₀ (by positivity) top
  unfold test
  rw [μ.scale]
  refine (mul_le_mul_of_nonneg_left g (by positivity :
     0 ≤ ((n:ℝ)^(96/100:ℝ))^I.card)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right save (by norm_num : (0:ℝ) ≤ 2)).trans_eq (one_mul _))
    (by unfold slots; positivity)

private lemma cover (h1 : 1 ≤ n) (hh : h ≤ 2*q) (hp : 2*p+6*q ≤ 3*k)
    (P : Tuples n p) (x : Tuples n h) (w v : A n) :
    wt P (64/100) v w * bit (v⁻¹ • x = w⁻¹ • x) ≤
      ∑ I ∈ (univ : Finset (Finset (Fin p))).filter (fun I => I.card + h ≤ k),
        test P x w I v := by
  let U := (univ : Finset (Fin p)).filter (fun i => (v⁻¹ • P) i ∈ labels (w⁻¹ • P))
  have eq : U.map (v⁻¹ • P) = labels (v⁻¹ • P) ∩ labels (w⁻¹ • P) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,(mem_filter.mp hi).2⟩
    intro hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp a
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,b⟩,rfl⟩
  have size : hits P v w = U.card := by rw [hits,← eq,card_map]
  obtain ⟨I,sub,sz⟩ := exists_subset_card_eq (min_le_left U.card (k-h))
  have mem : I ∈ (univ : Finset (Finset (Fin p))).filter (fun I => I.card + h ≤ k) :=
    mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine le_trans ?_ (single_le_sum (f:=fun J => test P x w J v)
    (fun J _ => test_nn P x w J v) mem)
  have hpin : pin ((windowIndex I).trans P) (labels (w⁻¹ • P)) v := by
    intro i
    exact (mem_filter.mp (sub (windowIndex_mem I i))).2
  rw [test,bit_and,bit_yes hpin,one_mul]
  apply mul_le_mul_of_nonneg_right _ (bit_pos _)
  have up : U.card ≤ p := by simpa using card_le_univ U
  have keep : (2:ℝ) * hits P v w ≤ 3 * (I.card:ℝ) := by
    exact_mod_cast (by omega : 2 * hits P v w ≤ 3 * I.card)
  rw [wt,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h1) (by linarith only [keep])

theorem window_bound (hk : k+2 ≤ n) (hn : 2*k ≤ n) (hp : 2*p+6*q ≤ 3*k)
    (small : 2*(p:ℝ) ≤ (n:ℝ)^(4/100:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k)) (P : Tuples n p) :
    Window μ P q (2*(2:ℝ)^p) := by
  intro h hh x hx w
  let S := (univ : Finset (Finset (Fin p))).filter (fun I => I.card + h ≤ k)
  have cards : (S.card : ℝ) ≤ (2:ℝ)^p := by
    exact_mod_cast (by simpa using card_le_univ S : S.card ≤ 2^p)
  have avg := μ.mono (fun v _ => cover (by omega) hh hp P x w v)
  rw [μ.linear_sum S (fun I v => test P x w I v)] at avg
  refine avg.trans ((sum_le_sum (s:=S) (fun I hI =>
    test_bound hk hn small hm P x hx w I (mem_filter.mp hI).2)).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (S.card:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cards (by norm_num)) (by unfold slots; positivity)

end Babai.Alt.Overlap
end
end
