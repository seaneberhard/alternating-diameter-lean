import Reduction.Startup

noncomputable section -- Babai.ArcRows
/-! The graphs given by the last two free labels of a regular relation. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

abbrev arc (H : Rel n (a+2)) (P : Listing n a) (x z : Fin n) := H (put z (put x P))
def row (H : Rel n (a+2)) (P : Listing n a) (x : Fin n) :=
  univ.filter (fun z => arc H P x z)
def col (H : Rel n (a+2)) (P : Listing n a) (z : Fin n) :=
  univ.filter (fun x => arc H P x z)
def degree (H : Rel n (a+2)) (P : Listing n a) (x : Fin n) : ℝ := (row H P x).card
def inDeg (H : Rel n (a+2)) (P : Listing n a) (z : Fin n) : ℝ := (col H P z).card

@[simp] lemma mem_row : z ∈ row H P₀ x ↔ arc H P₀ x z := by simp [row]
@[simp] lemma mem_col : x ∈ col H P₀ z ↔ arc H P₀ x z := by simp [col]

lemma rows_mono (c : ∀ P, H P → D P) (P : Listing n a) (x : Fin n) : row H P x ⊆ row D P x :=
  fun _ e => mem_row.mpr (c _ (mem_row.mp e))

variable [NeZero n]

lemma row_line (H : Rel n (a+2)) (P : Listing n a) (x z : Fin n) :
    line 0 H (put z (put x P)) = degree H P x / n := by
  simp only [line,fibre,bits,put,Fin.update_cons_zero]
  exact (flat_count (fun y => arc H P x y)).trans (by rw [Fintype.card_fin];rfl)

lemma col_line (H : Rel n (a+2)) (P : Listing n a) (x z : Fin n) :
    line (Fin.succ 0) H (put z (put x P)) = inDeg H P z / n := by
  simp only [line,fibre,bits,put,← Fin.cons_update,Fin.update_cons_zero]
  exact (flat_count (fun y => arc H P y z)).trans (by rw [Fintype.card_fin];rfl)

lemma Regular.row_cap (h : Regular H p) (P : Listing n a) (x : Fin n) :
    ((row H P x).card:ℝ) ≤ 2*p*n := by
  have e := h.cap 0 (put x (put x P))
  rw [row_line] at e
  exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n)).mp e

lemma Regular.col_cap (h : Regular H p) (P : Listing n a) (z : Fin n) :
    ((col H P z).card:ℝ) ≤ 2*p*n := by
  have e := h.cap (Fin.succ 0) (put z (put z P))
  rw [col_line] at e
  exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n)).mp e

end Babai.Alt.Slot
end

noncomputable section -- Babai.ArcMass
/-! Total mass and mean degree discrepancy in the sliced graphs. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable [NeZero n]

lemma Regular.mass (h : Regular H p) : |(lists n (a+2)).prob H - p| ≤ tiny n 50*p := by
  have e := mean_abs (lists n (a+2)) (fun P => line 0 H P-p)
  rw [Law.mean_sub,Law.const,line_mean] at e
  exact e.trans (h.close 0)

lemma Regular.mean_row (h : Regular H p) :
    (lists n a).mean (fun P => (labels n).mean fun x => |degree H P x - p*n|) ≤
      tiny n 50*(p*n) := by
  have b := h.close 0
  rw [flat_put] at b
  simp_rw [flat_put (a:=a),row_line,Law.const] at b
  have y (P : Listing n a) (x : Fin n) : |degree H P x - p*n| =
      (n:ℝ) * |degree H P x / n - p| := by
    have q : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    rw [←abs_of_pos q,←abs_mul,abs_of_pos q,mul_sub,mul_div_cancel₀ _ q.ne',mul_comm (n:ℝ)]
  simp_rw [y,Law.scale]
  rw [Law.swap (lists n a) (labels n)]
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans_eq (by ring)

lemma Regular.mean_col (h : Regular H p) :
    (lists n a).mean (fun P => (labels n).mean fun x => |inDeg H P x - p*n|) ≤
      tiny n 50*(p*n) := by
  have b := h.close (Fin.succ 0)
  rw [flat_put] at b
  simp_rw [flat_put (a:=a),col_line,Law.const] at b
  have y (P : Listing n a) (x : Fin n) : |inDeg H P x - p*n| =
      (n:ℝ) * |inDeg H P x / n - p| := by
    have q : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    rw [←abs_of_pos q,←abs_mul,abs_of_pos q,mul_sub,mul_div_cancel₀ _ q.ne',mul_comm (n:ℝ)]
  simp_rw [y,Law.scale]
  rw [Law.swap (lists n a) (labels n)]
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans_eq (by ring)

end Babai.Alt.Slot
end

noncomputable section -- Babai.PairExtra
/-! One unused label hits a set determined by the prescribed images. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Pair
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

open Equiv

lemma right_shift (v : Sym n) (F : Sym n → ℝ) :
    (randomPerm n).mean (fun σ => F (σ*v)) = (randomPerm n).mean F :=
  flat_shift (Equiv.mulRight v) (Equiv.mulRight v).injective _

lemma hit_sum (σ : Sym n) (W T : Finset (Fin n)) :
    ∑ x ∈ T, bit (σ x ∈ W) ≤ (W.card:ℝ) := by
  rw [bit_sum]
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn σ (fun _ e => (mem_filter.mp e).2) σ.injective.injOn

lemma swap_fixed {x y : Fin n} (hx : x ∉ T) (hy : y ∉ T) (σ : Sym n) :
    ∀ i ∈ T, (σ * swap x y) i = σ i := by
  intro i hi
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne (by rintro rfl;contradiction)
    (by rintro rfl;contradiction)]

def Reads (T : Finset (Fin n)) {X : Type} (F : Sym n → X) :=
  ∀ σ τ, (∀ i ∈ T, σ i = τ i) → F σ = F τ

variable {F : Sym n → ℝ} {Y₀ : Sym n → Finset (Fin n)}

lemma extra {z : Fin n} (hs : 2*T.card ≤ n) (hz : z ∉ T)
    (q : Queries T F) (p₀ : ∀ σ, 0 ≤ F σ)
    (r : Reads T Y₀) (c : ∀ σ, ((Y₀ σ).card:ℝ) ≤ 2*p*n) :
    (randomPerm n).mean (fun σ => F σ * bit (σ z ∈ Y₀ σ)) ≤
      4*p*(randomPerm n).mean F := by
  let ν := randomPerm n
  let H (i : Fin n) (σ : Sym n) := F σ * bit (σ i ∈ Y₀ σ)
  have e (i : Fin n) (hi : i ∈ Tᶜ) : ν.mean (H i) = ν.mean (H z) := by
    refine Eq.trans ?_ (right_shift (swap z i) (H z))
    apply Law.congr
    intro σ _
    have s := swap_fixed hz (mem_compl.mp hi) σ
    unfold H
    rw [q _ σ s,r _ σ s,Perm.mul_apply,swap_apply_left]
  have size : n ≤ 2*(Tᶜ).card := by
    have b := card_add_card_compl T
    rw [Fintype.card_fin] at b
    omega
  have a : (0:ℝ) < n := Nat.cast_pos.mpr (by
    have d := Finset.card_pos.mpr (show (Tᶜ).Nonempty from ⟨z,mem_compl.mpr hz⟩)
    have b := card_add_card_compl T
    rw [Fintype.card_fin] at b
    omega)
  have w : ((Tᶜ).card:ℝ) * ν.mean (H z) ≤ 2*p*n * ν.mean F := by
    have eq : ∑ i ∈ Tᶜ, ν.mean (H i) = ((Tᶜ).card:ℝ)*ν.mean (H z) := by
      rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
    rw [←eq,←ν.linear_sum,←ν.scale]
    apply Law.mono
    intro σ _
    unfold H
    rw [←mul_sum,mul_comm _ (F σ)]
    exact mul_le_mul_of_nonneg_left ((hit_sum σ _ _).trans (c σ)) (p₀ σ)
  have s : (n:ℝ) ≤ 2*(Tᶜ).card := by exact_mod_cast size
  have l : 0 ≤ ν.mean (H z) := ν.lower _ _ (fun σ _ => mul_nonneg (p₀ _) (bit_pos _))
  apply le_of_mul_le_mul_left _ a
  change (n:ℝ)*ν.mean (H z) ≤ (n:ℝ)*(4*p*ν.mean F)
  linarith only [w,mul_le_mul_of_nonneg_right s l]

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairHits
/-! A total-hit bound, with one additive unit per label already prescribed. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Pair
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

open Equiv

def tally (W : Finset (Fin n)) (Y₀ : Sym n → Finset (Fin n)) (σ : Sym n) :=
  ∑ z ∈ W, bit (σ z ∈ Y₀ σ)

variable {F : Sym n → ℝ} {Y₀ : Sym n → Finset (Fin n)}

lemma weighted_hits (hs : 2*T.card ≤ n) (b : 0 ≤ p) (W : Finset (Fin n))
    (q : Queries T F) (p₀ : ∀ σ, 0 ≤ F σ)
    (r : Reads T Y₀) (c : ∀ σ, ((Y₀ σ).card:ℝ) ≤ 2*p*n) :
    (randomPerm n).mean (fun σ => F σ * tally W Y₀ σ) ≤
      (T.card+4*(W.card:ℝ)*p)*(randomPerm n).mean F := by
  let ν := randomPerm n
  have f : 0 ≤ ν.mean F := ν.lower _ _ fun σ _ => p₀ σ
  have a (z : Fin n) (_ : z ∈ W) :
      ν.mean (fun σ => F σ * bit (σ z ∈ Y₀ σ)) ≤ (bit (z ∈ T)+4*p)*ν.mean F := by
    by_cases e : z ∈ T
    · rw [bit_yes e]
      have t : ν.mean (fun σ => F σ * bit (σ z ∈ Y₀ σ)) ≤ ν.mean F :=
        ν.mono fun σ _ => mul_le_of_le_one_right (p₀ _) (bit_le _)
      exact t.trans (le_mul_of_one_le_left f (by linarith only [b]))
    rw [bit_no e,zero_add]
    exact extra hs e q p₀ r c
  simp only [tally,mul_sum]
  rw [ν.linear_sum W (fun z σ => F σ * bit (σ z ∈ Y₀ σ))]
  refine (sum_le_sum a).trans ?_
  rw [←sum_mul,sum_add_distrib,bit_sum,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ f
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr
    (show (W.filter fun z => z ∈ T).card ≤ T.card from
      card_le_card (fun _ e => (mem_filter.mp e).2))]

variable {X : Type} {A₀ : Finset X}

def Compare (μ₀ : Law A₀) (v : X → Sym n) :=
  ∀ {T : Finset (Fin n)}, T.card ≤ 5 → ∀ (F : Sym n → ℝ), Queries T F →
    (∀ σ, 0 ≤ F σ) → μ₀.mean (fun x => F (v x)) ≤ 2*(randomPerm n).mean F

lemma compare_perm (n : ℕ) : Compare (randomPerm n) id := by
  intro T l F q h
  exact le_mul_of_one_le_left (Law.lower _ _ _ (fun x _ => h x)) (by norm_num)

lemma compare_law (h : Window S R r k j ν) : Compare ν Subtype.val := by
  intro T l F q b
  have c := h.low
  have p := h.size
  have a := (abs_le.mp (query_diff h.mix h.toArena.room (by omega : T.card ≤ k) q b)).2
  have u := mul_le_mul_of_nonneg_right (precision_lt (by omega : 1 ≤ k) (by omega : 2 ≤ n)).le
    ((randomPerm n).lower F 0 (fun x _ => b x))
  linarith only [a,u]

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairFourth
/-! Bounding a fourth moment recursively with five prescribed images. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Pair
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

open Equiv

variable {X : Type} {A₀ : Finset X} {μ₀ : Law A₀} {v₀ : X → Sym n}
    {F : Sym n → ℝ} {Y₀ : Sym n → Finset (Fin n)}

def roomCost (W : Finset (Fin n)) (p : ℝ) := 5 + 4*(W.card:ℝ)*p

lemma Compare.moments (mix : Compare μ₀ v₀) (hn : 10 ≤ n) (b : 0 ≤ p)
    (W : Finset (Fin n)) (c : ∀ σ, ((Y₀ σ).card:ℝ) ≤ 2*p*n)
    (q : Queries T F) (p₀ : ∀ σ, 0 ≤ F σ) (r : Reads T Y₀) (h : T.card+t ≤ 5) :
    μ₀.mean (fun x => F (v₀ x) * tally W Y₀ (v₀ x) ^ t) ≤
      2 * roomCost W p ^ t * (randomPerm n).mean F := by
  induction t generalizing F T with
  | zero =>
    simp only [pow_zero,mul_one]
    exact mix (by omega : T.card ≤ 5) F q p₀
  | succ t ih =>
    let J (i : Fin n) (σ : Sym n) := F σ * bit (σ i ∈ Y₀ σ)
    let A := roomCost W p
    have ap : 0 ≤ A := by unfold A roomCost;positivity
    have m (i : Fin n) (_ : i ∈ W) :
        μ₀.mean (fun x => J i (v₀ x) * tally W Y₀ (v₀ x) ^ t) ≤
          2 * A ^ t * (randomPerm n).mean (J i) := by
      apply ih (T:=insert i T)
      · intro σ τ e
        have d : ∀ x ∈ T, σ x = τ x := fun x hx => e x (mem_insert_of_mem hx)
        unfold J
        rw [q _ _ d,r _ _ d,e i (mem_insert_self _ _)]
      · exact fun σ => mul_nonneg (p₀ _) (bit_pos _)
      · exact fun σ τ e => r _ _ fun x hx => e _ (mem_insert_of_mem hx)
      have := card_insert_le i T
      omega
    have a (σ : Sym n) : F σ * tally W Y₀ σ ^ (t+1) =
        ∑ i ∈ W, J i σ * tally W Y₀ σ ^ t := by
      rw [pow_succ',←mul_assoc,←sum_mul]
      unfold J tally
      rw [←mul_sum]
    have d : (randomPerm n).mean (fun σ => F σ * tally W Y₀ σ) ≤
        A * (randomPerm n).mean F :=
      (weighted_hits (by omega : 2*T.card ≤ n) b W q p₀ r c).trans
        (mul_le_mul_of_nonneg_right (add_le_add_left
          (show (T.card:ℝ) ≤ 5 by exact_mod_cast (by omega : T.card ≤ 5)) _)
          (Law.lower _ _ _ (fun σ _ => p₀ σ)))
    simp_rw [a]
    rw [μ₀.linear_sum W (fun i x => J i (v₀ x) * tally W Y₀ (v₀ x) ^ t)]
    refine (sum_le_sum m).trans ?_
    rw [←mul_sum,←Law.linear_sum]
    have e : (fun σ => ∑ i ∈ W, J i σ) = fun σ => F σ * tally W Y₀ σ :=
      funext fun _ => (mul_sum _ _ _).symm
    rw [e,pow_succ]
    exact (mul_le_mul_of_nonneg_left d (show 0 ≤ 2*A^t by positivity)).trans_eq
      (by unfold A;ring)

lemma Compare.fourth (mix : Compare μ₀ v₀) (hn : 10 ≤ n) (b : 0 ≤ p)
    (W : Finset (Fin n)) (c : ∀ σ, ((Y₀ σ).card:ℝ) ≤ 2*p*n)
    (q : Reads {x} Y₀) :
    μ₀.mean (fun u => tally W Y₀ (v₀ u) ^ 4) ≤ 2 * roomCost W p ^ 4 := by
  have m := mix.moments hn b W c (F:=fun _ => 1) (t:=4) (fun _ _ _ => rfl)
    (fun _ => zero_le_one) q (by simp)
  simpa only [one_mul,Law.const,mul_one] using m

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairTest
/-! The pair statistic, with one contribution per column and its boundary cost. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Pair
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

open Equiv

def flag (H : Rel n (a+2)) (P : Listing n a) (x z : Fin n) (σ : Sym n) :=
  bit (arc H (move σ P) (σ x) (σ z))

def score (H : Rel n (a+2)) (P : Listing n a) (x y z : Fin n) (σ : Sym n) :=
  flag H P x z σ - flag H P y z σ

def loss (H D : Rel n (a+2)) (P : Listing n a) (x z : Fin n) (σ : Sym n) :=
  flag D P x z σ - flag H P x z σ

def noise (H D : Rel n (a+2)) (P : Listing n a) (x y z : Fin n) (σ : Sym n) :=
  loss H D P x z σ + loss H D P y z σ

def hits (H : Rel n (a+2)) (W : Finset (Fin n)) (x : Fin n) : Test n a :=
  fun P σ => ∑ z ∈ W, flag H P x z σ

def drift (H D : Rel n (a+2)) (W : Finset (Fin n)) (x : Fin n) : Test n a :=
  fun P σ => hits D W x P σ - hits H W x P σ

def probe (H D : Rel n (a+2)) (W : Finset (Fin n)) (x y : Fin n) : Test n a :=
  fun P σ => (hits H W x P σ - hits H W y P σ)^2 -
    (drift H D W x P σ + drift H D W y P σ)^2

def term (H D : Rel n (a+2)) (x y z w : Fin n) : Test n a :=
  fun P σ => score H P x y z σ * score H P x y w σ -
    noise H D P x y z σ * noise H D P x y w σ

lemma flag_pos (H : Rel n (a+2)) (P : Listing n a) (x z : Fin n) (σ : Sym n) :
    0 ≤ flag H P x z σ := bit_pos _

lemma flag_le (H : Rel n (a+2)) (P : Listing n a) (x z : Fin n) (σ : Sym n) :
    flag H P x z σ ≤ 1 := bit_le _

lemma hits_pos (H : Rel n (a+2)) (W : Finset (Fin n)) (x : Fin n)
    (P : Listing n a) (σ : Sym n) : 0 ≤ hits H W x P σ :=
  sum_nonneg (fun _ _ => flag_pos _ _ _ _ _)

lemma flag_mono (c : Carries S r H D) (P : Listing n a) (x z : Fin n) (σ : Sym n) :
    flag H P x z σ ≤ flag D P x z σ := bit_mono (c.sub _)

lemma loss_range (c : Carries S r H D) (P : Listing n a) (x z : Fin n) (σ : Sym n) :
    0 ≤ loss H D P x z σ ∧ loss H D P x z σ ≤ flag D P x z σ :=
  ⟨sub_nonneg.mpr (flag_mono c _ _ _ _),sub_le_self _ (flag_pos _ _ _ _ _)⟩

lemma hits_le (c : Carries S r H D) (W : Finset (Fin n)) (P : Listing n a) (x : Fin n)
    (σ : Sym n) : hits H W x P σ ≤ hits D W x P σ :=
  sum_le_sum fun _ _ => flag_mono c _ _ _ _

lemma terms (H D : Rel n (a+2)) (W : Finset (Fin n)) (x y : Fin n) :
    probe H D W x y = fun P σ => ∑ z ∈ W, ∑ w ∈ W, term H D x y z w P σ := by
  funext P σ
  simp only [term,sum_sub_distrib,←mul_sum,←sum_mul]
  unfold score noise loss probe drift hits
  simp only [sum_sub_distrib,sum_add_distrib,sq]

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairBound
/-! The squared statistic is controlled by the fourth moments of two hit counts. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Pair
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

open Equiv

lemma fourth_add (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have a : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) a 2,sq_nonneg (x^2-y^2)]

lemma two_squares {x x' y y' : ℝ} (a : 0 ≤ x) (b : x ≤ x') (c : 0 ≤ y) (d : y ≤ y') :
    ((x-y)^2-((x'-x)+(y'-y))^2)^2 ≤ 8*(x'^4+y'^4) := by
  have q : 0 ≤ x'+y' := by linarith only [a,b,c,d]
  have l : |x-y| ≤ x'+y' := abs_le.mpr ⟨by linarith only [a,b,c,d],
    by linarith only [a,b,c,d]⟩
  have r : |(x'-x)+(y'-y)| ≤ x'+y' := abs_le.mpr ⟨by linarith only [a,b,c,d],
    by linarith only [a,c]⟩
  have z : |(x-y)^2-((x'-x)+(y'-y))^2| ≤ (x'+y')^2 := by
    have s := pow_le_pow_left₀ (abs_nonneg _) l 2
    have t := pow_le_pow_left₀ (abs_nonneg _) r 2
    rw [sq_abs] at s t
    exact abs_le.mpr ⟨by linarith only [t,sq_nonneg (x-y)],
      by linarith only [s,sq_nonneg (x'-x+(y'-y))]⟩
  have k := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs,←pow_mul] at k
  exact k.trans (fourth_add _ _)

lemma probe_bound (c : Carries S r H D) (W : Finset (Fin n)) (x y : Fin n)
    (P : Listing n a) (σ : Sym n) :
    probe H D W x y P σ ^ 2 ≤ 8*(hits D W x P σ ^ 4 + hits D W y P σ ^ 4) :=
  two_squares (hits_pos _ _ _ _ _) (hits_le c _ _ _ _)
    (hits_pos _ _ _ _ _) (hits_le c _ _ _ _)

def target (D : Rel n (a+2)) (P : Listing n a) (x : Fin n) (σ : Sym n) := row D P (σ x)

lemma target_reads (D : Rel n (a+2)) (P : Listing n a) (x : Fin n) :
    Reads {x} (target D P x) := fun _ _ e => congrArg (row D P) (e _ (mem_singleton_self _))

lemma hits_relabel (D : Rel n (a+2)) (W : Finset (Fin n)) (x : Fin n)
    (P : Listing n a) (σ : Sym n) :
    hits D W x P σ = tally W (target D (move σ P) x) σ := by
  simp only [hits,flag,tally,target,mem_row]

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairScale
/-! Numerical estimates at reciprocal density. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Pair
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

open Equiv

lemma near_zero (j : ℕ) : exp (-10*width j) ≤ 1/100 := by
  rw [← log_le_log_iff (exp_pos _) (by norm_num),log_exp,log_div (by norm_num)
    (by norm_num),log_one]
  linarith only [width_low j,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

lemma probe_cost (h : Window S R r k j ν) (b : Reciprocal S R j p T W) (c : 0 < p) :
    32 * roomCost W p ^ 4 ≤ (2:ℝ)^k := by
  have y := width_low j
  have a : roomCost W p ≤ exp (4*width j) := by
    have l : 9 ≤ exp (width j) := by linarith only [y,add_one_le_exp (width j)]
    have e : 1 ≤ exp (3*width j) := one_le_exp_iff.mpr (by linarith only [y])
    rw [show 4*width j = width j+3*width j by ring,exp_add]
    unfold roomCost
    linarith only [e,b.high,mul_le_mul_of_nonneg_right l (exp_pos (3*width j)).le]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold roomCost;positivity) a 4)
    (by norm_num : (0:ℝ) ≤ 32)).trans ?_
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num)
    (by positivity),log_pow,log_exp,log_pow,Nat.cast_ofNat]
  linarith only [h.budget,y,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32),
    mul_le_mul_of_nonneg_left Lengths.log_two_low (Nat.cast_nonneg (α:=ℝ) k)]

lemma probe_signal (h : Window S R r k j ν) (b : Reciprocal S R j p T W) :
    ((2:ℝ)^k)⁻¹ ≤ (W.card:ℝ)*p / 100 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right b.low (by norm_num : (0:ℝ) ≤ 100))
  rw [←log_le_log_iff (by positivity) (by positivity),log_inv,log_pow,
    log_div (exp_pos _).ne' (by norm_num),log_exp]
  linarith only [h.budget,width_low j,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100),
    mul_le_mul_of_nonneg_left Lengths.log_two_low (Nat.cast_nonneg (α:=ℝ) k)]

lemma probe_noise (h : Window S R r k j ν) (b : Reciprocal S R j p T W) :
    (1+4*(W.card:ℝ)*p) * (4*tiny n 50) ≤ 1/100 := by
  have c : (W.card:ℝ)*p ≤ scale n := b.high.trans
    ((exp_le_exp.mpr (by linarith only [width_low j] : 3*width j ≤ 400*width j)).trans h.wide_scale)
  have e := mul_le_mul_of_nonneg_right c (tiny_pos n 50).le
  have q : scale n * tiny n 50 = tiny n 49 := by simpa only [pow_one] using scale_tiny n 1 49
  linarith only [e,q,h.tiny_le (by decide : 49 ≤ 50),h.tiny_small (by decide : 1 < 49),
    h.tiny_one 1,tiny_pos n 49]

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairControl
/-! Controlling the sum of the pair test terms with four additional images. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Pair
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

open Equiv

lemma term_reads (H D : Rel n (a+2)) (x y z w : Fin n) :
    Uses (term H D x y z w) {x,y,z,w} := by
  intro P Q σ τ eq p
  unfold term score noise loss flag
  rw [show move σ P = move τ Q from funext eq,
    p _ (by simp : x ∈ ({x,y,z,w} : Finset _)),p _ (by simp : y ∈ ({x,y,z,w} : Finset _)),
    p _ (by simp : z ∈ ({x,y,z,w} : Finset _)),p _ (by simp : w ∈ ({x,y,z,w} : Finset _))]

lemma term_bound (c : Carries S r H D) (x y z w : Fin n)
    (P : Listing n a) (σ : Sym n) : |term H D x y z w P σ| ≤ 10 := by
  have b (w : Fin n) : |score H P x y w σ| ≤ 1 := by
    unfold score
    exact abs_le.mpr ⟨by linarith only [flag_pos H P x w σ,flag_le H P y w σ],
      by linarith only [flag_le H P x w σ,flag_pos H P y w σ]⟩
  have d (w : Fin n) : |noise H D P x y w σ| ≤ 2 := by
    unfold noise
    obtain ⟨l,u⟩ := loss_range c P x w σ
    obtain ⟨l',u'⟩ := loss_range c P y w σ
    exact abs_le.mpr ⟨by linarith only [l,l'],by linarith only [u,u',flag_le D P x w σ,flag_le D P y w σ]⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (b z) (b w) (abs_nonneg _) zero_le_one)
    (mul_le_mul (d z) (d w) (abs_nonneg _) (by norm_num))).trans (by norm_num)

variable [NeZero n]

lemma controlled (h : Window S R r k j ν) (c : Carries S r H D)
    (W : Finset (Fin n)) (x y : Fin n) :
    Controlled ν (probe H D W x y) k ((n:ℝ)^10) := by
  rw [terms]
  have d (z w : Fin n) : ({x,y,z,w} : Finset _).card ≤ 6 :=
    (card_insert_le x {y,z,w}).trans (by
      have := card_insert_le y {z,w}
      have q := card_insert_le z {w}
      rw [card_singleton] at q
      omega)
  refine (Controlled.sum W (fun z P σ => ∑ w ∈ W, term H D x y z w P σ)
    (fun z _ => Controlled.sum W (term H D x y z) (fun w _ =>
      (term_reads H D x y z w).control (d z w) h.toArena.room h.mix
        (term_bound c x y z w)))).weaken ?_
  have a : (W.card:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using card_le_univ W)
  have u : (10:ℝ) ≤ n := by exact_mod_cast (by have := h.size;omega : 10 ≤ n)
  calc
    _ ≤ (n:ℝ)*(n*n) := by gcongr
    _ = (n:ℝ)^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ h.toLarge.one.le (by decide)

end Babai.Alt.Slot.Pair
end
