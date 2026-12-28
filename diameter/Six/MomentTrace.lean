import Six.MomentSharp
import Six.MomentMarkers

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
