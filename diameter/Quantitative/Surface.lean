import Quantitative.Broad

/-!
# Improving the two tuple-tail tests

The fixed-point argument already takes over at n^(804/1000). We use that
threshold throughout the packing argument. At each of a sequence of atom
sizes we test the corresponding number of simultaneous conditions.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt

variable {n : ℕ} {S : Finset (A n)} {r s : ℝ}

def Tight (S : Finset (A n)) (r : ℝ) : Prop :=
  ∀ g ∈ ball S r, g ≠ 1 → ((fixed g).card:ℝ) < (n:ℝ)^(804/1000:ℝ)

lemma Tight.looser (h : Tight S r) (hn : 1 ≤ (n:ℝ)) :
    ∀ g ∈ ball S r, g ≠ 1 → ((fixed g).card:ℝ) < (n:ℝ)^(895/1000:ℝ) :=
  fun g hg ne => (h g hg ne).trans_le (rpow_le_rpow_of_exponent_le hn (by norm_num))

lemma Tight.mono (h : Tight S r) (hs : s ≤ r) :
    Tight S s := fun _ hg => h _ (ball_mono hs hg)

lemma Tight.separated (h : Tight S r) (hn : 1 ≤ n) : Separated S r :=
  fun g hg ne => (h g hg ne).trans_le
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))

namespace Blocks
variable {q : ℝ}

lemma Size.tight (t : Size n q) : (n:ℝ)^(804/1000:ℝ) = q^804 := by
  rw [←t.total,←rpow_natCast_mul t.pos.le]
  norm_num

theorem tight_middle (t : Size n q) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Tight S r) :
    diam S ≤ (n:ℝ)^40*r ∨ ∃ h ∈ ball S ((n:ℝ)^8*r),
      q^804 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  obtain ⟨k,μ,h⟩ := level
  unfold Tight at bad
  push Not at bad
  obtain ⟨g,hg,ne,lo⟩ := bad
  rw [t.tight] at lo
  have := t.large.start_low
  rcases le_or_gt ((fixed g).card:ℝ) (q^990) with small|high
  · exact .inr ⟨g,ball_mono (le_mul_of_one_le_left (zero_le_one.trans hr)
      (one_le_pow₀ t.large.one.le)) hg,lo,small⟩
  rcases drive t hS hr (t.exact_kernel h k (by omega)) _ hg le_rfl ne
      ((pow_le_pow_right₀ t.one (by decide : 970 ≤ 990)).trans high.le)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (by have := fixed_count g;omega)) _) (by linarith)) with
    d|⟨w,hw,a,b⟩
  · exact .inl d
  exact .inr ⟨w,hw,(pow_le_pow_right₀ t.one (by decide : 804 ≤ 970)).trans a,b⟩

end Blocks

open Blocks in
theorem tight_volume (t : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Tight S r) :
    diam S ≤ (n:ℝ)^40*r ∨ (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^30*r) := by
  obtain ⟨q,size⟩ := size_of_large t
  rcases tight_middle size hS hr level bad with d|⟨g,hg,lo,hi⟩
  · exact Or.inl d
  exact Or.inr (wide_from_middle size (by linarith) level hg lo hi)

namespace Tails
open Rates Classical
variable {p q h k : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {w H ρ ξ θ σ a : ℝ} {m : ℕ} {J : Finset (A n)}
  {V Y Z : ArrayG n (m+1)}

lemma tight_common_bound (hr : 0 ≤ r) (sep : Tight S (4*r)) (sub : J ⊆ ball S r)
    (hv : V ∈ pool (ball S r) (m+1)) (hy : Y ∈ pool J (m+1)) (hz : Z ∈ pool J (m+1))
    (same : key V Y = key V Z) (diff : Y ≠ Z) (D : Fin n → Finset (Fin n)) :
    ∑ x, bit (isolates D V Y x ∧ isolates D V Z x) ≤ (n:ℝ)^(804/1000:ℝ) := by
  rw [bit_sum]
  refine le_trans ?_ (sep _ (transfer_short hr sub hv hy hz) (transfer_ne same diff)).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := (mem_filter.mp hx).2
  exact shared same a b

def tight_floorLoss (n : ℕ) := (n:ℝ)^(1804/2000:ℝ)

lemma tight_test_pack (hn : 1 ≤ n) (hr : 0 ≤ r) (sep : Tight S (4*r))
    (sub : J ⊆ ball S r) (hv : V ∈ pool (ball S r) (m+1)) (D : Fin n → Finset (Fin n)) :
    ∑ Y ∈ pool J (m+1), tally D V Y ≤
      (pool J (m+1)).card * tight_floorLoss n +
      (pool (ball S (4*r)) m).card * (n:ℝ)^2 := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have f : 1 ≤ tight_floorLoss n :=
    one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)
  have e : (n:ℝ)*(n:ℝ)^(804/1000:ℝ) = tight_floorLoss n ^ 2 := by
    rw [tight_floorLoss,← rpow_mul_natCast p.le]
    calc
      _ = (n:ℝ)^((1:ℝ)+804/1000) := by rw [rpow_add p,rpow_one]
      _ = _ := by congr 1;norm_num
  exact pack_records (P:=isolates D V) (key V) (fun _ hy => key_short hr sub hv hy)
    (by positivity) f e.le (fun _ hy _ hz same diff => tight_common_bound hr sep sub hv hy hz same diff D)

lemma tight_expected_upper (hn : 1 ≤ n) (hr : 0 ≤ r) (sep : Tight S (4*r))
    (sub : J ⊆ ball S r) (hj : J.Nonempty) (μ : Law (ball S r))
    (budget : ((ball S (4*r)).card:ℝ)^m * (n:ℝ)^2 ≤ (J.card:ℝ)^(m+1))
    (D : Fin n → Finset (Fin n)) :
    (experiment μ hj (m+1)).mean (fun t => tally D t.1 t.2) ≤ tight_floorLoss n + 1 := by
  apply (μ.iid (m+1)).cap
  intro V hv
  change ((pool J (m+1)).card:ℝ)⁻¹ * ∑ Y ∈ pool J (m+1), tally D V Y ≤ _
  apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (pool_ready hj (m+1))))).mpr
  rw [mul_add,mul_one]
  refine (tight_test_pack hn hr sep sub hv D).trans (add_le_add_right ?_ _)
  simpa only [pool_card,Nat.cast_pow] using budget

theorem tight_lists_of_budget {μ : Law (ball S r)} (hn : 4 ≤ n) (hr : 0 ≤ r)
    (sep : Tight S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (hH : 0 < H) (hs : 0 ≤ s)
    (budget : ((ball S (4*r)).card:ℝ)^m * (n:ℝ)^2 ≤ H^(m+1))
    (price : tight_floorLoss n + 1 < (n:ℝ)*((s/2)^(m+1) - (n:ℝ)*(8*w/n)^(m+1))) :
    AvoidLists (ball S r) H w s := by
  intro J sub big D size
  have hj : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (hH.trans_le big))
  exact le_of_not_gt (fun hi => price.not_ge
    ((expected hn hj (spread_of_mix mix hn) size hs hi.le (m+1)).trans
      (tight_expected_upper (by omega) hr sep sub hj μ
        (budget.trans (pow_le_pow_left₀ hH.le big _)) D)))

def closeCut (θ E : ℝ) := exp ((1-101/100*θ)*E)

lemma tight_budget_log {E D L : ℝ} (h : 0 ≤ E) (ht : 0 ≤ θ) (hm : θ*(m+1:ℝ) ≤ 9/10)
    (l : L ≤ θ*E/100) (g : D ≤ (1+θ/100)*E) :
    (m:ℝ)*D + 2*L ≤ (m+1:ℝ)*((1-101/100*θ)*E) := by
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (mul_nonneg ht h),mul_le_mul_of_nonneg_right hm h,
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) m),l]

lemma tight_record_budget (hn : 1 ≤ n) (ht : 0 ≤ θ) (hm : θ*(m+1:ℝ) ≤ 9/10)
    (l : log (n:ℝ) ≤ θ*volume S r/100)
    (g : volume S (4*r) ≤ (1+θ/100)*volume S r) :
    ((ball S (4*r)).card:ℝ)^m * (n:ℝ)^2 ≤ closeCut θ (volume S r) ^ (m+1) := by
  have c : 0 < ((ball S (4*r)).card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,one_ball _ _⟩)
  unfold closeCut
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp]
  push_cast
  exact tight_budget_log (volume_nonneg _ _) ht hm l g

lemma close_terminal {E : ℝ} (hn : 1 ≤ n)
    (hr : 0 ≤ ρ) (hsize : (h:ℝ)*log n ≤ θ*E/100) (big : exp ((1-θ)*E) ≤ (J.card:ℝ)) :
    closeCut θ E ≤ (J.card:ℝ)*threshold n h ρ := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have nl : 0 ≤ log (n:ℝ) := log_nonneg (Nat.one_le_cast.mpr hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right big (threshold_nn _ _ _))
  rw [threshold,rpow_def_of_pos hp,← exp_add,closeCut,exp_le_exp]
  linarith only [hsize,
    mul_nonneg hr (mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) nl)]

structure Test (m : ℕ) (a ξ : ℝ) : Prop where
  count : (m:ℝ)+1 ≤ 10^6
  success : ξ*(m+1:ℝ) ≤ 979/10000
  isolate : 1099/1000 ≤ a*(m+1:ℝ)

def atomCap (n : ℕ) (a : ℝ) := (n:ℝ)^(-(1-a))

namespace Test
variable (z : Test m a ξ)
include z

lemma tally_cost (hn : Large n) :
    tight_floorLoss n + 1 < (n:ℝ)*((listLoss n ξ/2)^(m+1) -
      (n:ℝ)*(8*(atomCap n a)⁻¹/n)^(m+1)) := by
  have p := hn.pos
  have b := z.count
  have hit : 4*tight_floorLoss n ≤ (n:ℝ)*((listLoss n ξ/2)^(m+1)) := by
    unfold tight_floorLoss listLoss
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_mul p.ne' (by positivity),log_pow, log_div (by positivity) (by norm_num),
      log_rpow p,log_rpow p]
    push_cast
    linarith only [hn.log,mul_le_mul_of_nonneg_right z.success hn.plus.le,b,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
        (by positivity : 0 ≤ (m:ℝ)+1),log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have miss : (n:ℝ)*((n:ℝ)*(8*(atomCap n a)⁻¹/n)^(m+1)) ≤ tight_floorLoss n := by
    unfold tight_floorLoss atomCap
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul p.ne' (by positivity),
      log_mul p.ne' (by positivity),log_pow,log_div (by positivity) p.ne',
      log_mul (by norm_num) (by positivity),log_inv,log_rpow p,log_rpow p]
    push_cast
    linarith only [hn.log,mul_le_mul_of_nonneg_right z.isolate hn.plus.le,b,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8))
        (by positivity : 0 ≤ (m:ℝ)+1)]
  have f : 1 ≤ tight_floorLoss n := one_le_rpow hn.one.le (by norm_num)
  linarith only [hit,miss,f]

end Test
end Tails
end Babai.Alt
