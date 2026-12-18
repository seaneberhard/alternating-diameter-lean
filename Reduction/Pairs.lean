import Reduction.Statistics

noncomputable section -- Babai.PairCost
/-! Squared cost under both the actual and reference distributions. -/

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

variable [NeZero n] {X : Type} {A₀ : Finset X} {μ₀ : Law A₀} {v₀ : X → Sym n}

lemma hits_moment (mix : Compare μ₀ v₀) (hn : 10 ≤ n) (b : 0 ≤ p)
    (W : Finset (Fin n)) (c : Regular D p) (x : Fin n) :
    (lists n a).mean (fun P => μ₀.mean (fun u => hits D W x P (v₀ u)^4)) ≤
      2*roomCost W p^4 := by
  let F (P : Listing n a) (u : X) := tally W (target D P x) (v₀ u) ^ 4
  have y (u : X) : (lists n a).mean (fun P => hits D W x P (v₀ u)^4) =
      (lists n a).mean (fun P => F P u) := by
    simp_rw [hits_relabel]
    exact flat_shift _ (move_inj (v₀ u)) (fun P => F P u)
  rw [Law.swap]
  simp_rw [y]
  rw [Law.swap]
  exact Law.cap _ _ _ (fun P _ => mix.fourth hn b W (fun σ => c.row_cap P (σ x))
    (target_reads D P x))

lemma probe_squared (mix : Compare μ₀ v₀) (h : Window S R r k j ν)
    (m : Layers S r j p G H D) (b : Reciprocal S R j p T W) (x y : Fin n) :
    cost2 (probe H D W x y) μ₀ v₀ ≤ (2:ℝ)^k := by
  let Z (P : Listing n a) (u : X) := 8*(hits D W x P (v₀ u)^4+hits D W y P (v₀ u)^4)
  refine (Law.mono _ (g:=fun P => μ₀.mean (Z P)) (fun P _ =>
    μ₀.mono (fun u _ => probe_bound m.b W x y P (v₀ u)))).trans ?_
  unfold Z
  simp only [Law.scale,Law.mean_add]
  have e : 10 ≤ n := by have := h.size;omega
  linarith only [hits_moment mix e m.pos.le W m.outer x,
    hits_moment mix e m.pos.le W m.outer y,probe_cost h b m.pos]

lemma probe_ok (h : Window S R r k j ν) (m : Layers S r j p G H D)
    (b : Reciprocal S R j p T W) (x y : Fin n) :
    Probe ν k (probe H D W x y) :=
  ⟨controlled h m.b W x y,probe_squared (compare_law h) h m b x y,
    probe_squared (compare_perm _) h m b x y⟩

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairMass
/-! Computing the mean on one available column by exact relabelling. -/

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

variable [NeZero n]

lemma flag_orbit (h : Regular H p) (fresh : Function.Injective (put z (put x P₀))) :
    (randomPerm n).mean (flag H P₀ x z) * (lists n (a+2)).prob Function.Injective =
      (lists n (a+2)).prob H := by
  have m := orbit_identity fresh (bits H)
  simp only [put_move] at m
  refine m.trans ?_
  apply Law.congr
  intro Q _
  by_cases b : H Q
  · rw [bit_yes (h.valid _ b),one_mul]
    rfl
  rw [bits,bit_no b,mul_zero]

lemma flag_lower (b : Window S R r k j ν) (q : 0 < p) (h : Regular H p)
    (fresh : Function.Injective (put z (put x P₀))) :
    p * (9/10) ≤ (randomPerm n).mean (flag H P₀ x z) := by
  have e := ((abs_le.mp h.mass).1)
  rw [←flag_orbit h fresh] at e
  have u : 0 ≤ (randomPerm n).mean (flag H P₀ x z) := Law.lower _ _ _ fun _ _ => bit_pos _
  have m : tiny n 50 ≤ 1/10 := by
    linarith only [b.tiny_small (by decide : 1 < 50),b.tiny_one 1]
  linarith only [e,mul_le_mul_of_nonneg_right m q.le,
    mul_le_of_le_one_right u ((lists n (a+2)).prob_le_one Function.Injective)]

lemma loss_upper (b : Window S R r k j ν) (ht : a+2 ≤ first n)
    (h : Layers S r j p G H D) (fresh : Function.Injective (put z (put x P₀))) :
    (randomPerm n).mean (loss H D P₀ x z) ≤ 4*tiny n 50*p := by
  have u : 0 ≤ (randomPerm n).mean (loss H D P₀ x z) :=
    Law.lower _ _ _ fun σ _ => (loss_range h.b P₀ x z σ).1
  have e := mul_le_mul_of_nonneg_left (b.fresh ht) u
  unfold loss at e ⊢
  rw [Law.mean_sub,sub_mul,sub_mul,flag_orbit h.main fresh,
    flag_orbit h.outer fresh] at e
  rw [Law.mean_sub]
  linarith only [e,(abs_le.mp h.main.mass).1,(abs_le.mp h.outer.mass).2]

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairExchange
/-! Exchangeable columns have a nonnegative complete row sum in the second moment matrix. -/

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

abbrev Columns (n : ℕ) := Fin n → Sym n → ℝ
def kernel (F : Columns n) (x y : Fin n) :=
  (randomPerm n).mean (fun σ => F x σ * F y σ)
def Exchangeable (U : Finset (Fin n)) (F : Columns n) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ σ i, F i (σ * swap x y) = F (swap x y i) σ

variable {F : Columns n}

lemma kernel_sum (F : Columns n) (U : Finset (Fin n)) :
    (randomPerm n).mean (fun σ => (∑ i ∈ U, F i σ)^2) =
      ∑ x ∈ U, ∑ y ∈ U, kernel F x y := by
  let μ := randomPerm n
  have e (x) : ∑ y ∈ U, kernel F x y = μ.mean (fun σ => F x σ * ∑ y ∈ U, F y σ) := by
    simp_rw [mul_sum]
    exact (μ.linear_sum U (fun y σ => F x σ * F y σ)).symm
  rw [sum_congr rfl (fun x _ => e x),←μ.linear_sum U
    (fun x σ => F x σ * ∑ y ∈ U, F y σ)]
  simp only [←sum_mul,sq]
  rfl

lemma Exchangeable.flip (e : Exchangeable U F) (x₀ : x ∈ U) (y₀ : y ∈ U) (z w : Fin n) :
    kernel F (swap x y z) (swap x y w) = kernel F z w := by
  refine Eq.trans ?_ (right_shift (swap x y) (fun σ => F z σ * F w σ))
  exact Law.congr _ (fun σ _ => by rw [e x x₀ y y₀ σ z,e x x₀ y y₀ σ w])

lemma Exchangeable.row (e : Exchangeable U F) (x₀ : x ∈ U) (y₀ : y ∈ U) :
    ∑ z ∈ U, kernel F x z = ∑ z ∈ U, kernel F y z := by
  have d : U.image (swap x y) = U := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
      (card_image_of_injective U (swap x y).injective).ge
    intro z hz
    by_cases m : z = x
    · rw [m,swap_apply_left];exact y₀
    by_cases a : z = y
    · rw [a,swap_apply_right];exact x₀
    rwa [swap_apply_of_ne_of_ne m a]
  nth_rw 2 [←d]
  rw [sum_image (swap x y).injective.injOn]
  exact sum_congr rfl (fun z _ => by
    have t := e.flip x₀ y₀ x z
    rw [swap_apply_left] at t
    exact t.symm)

lemma Exchangeable.full (e : Exchangeable U F) (x₀ : x ∈ U) :
    0 ≤ ∑ z ∈ U, kernel F x z := by
  have p : 0 ≤ (randomPerm n).mean (fun σ => (∑ i ∈ U, F i σ)^2) :=
    Law.lower _ _ _ (fun _ _ => sq_nonneg _)
  rw [kernel_sum,sum_congr rfl (fun _ h => e.row h x₀),sum_const,nsmul_eq_mul] at p
  exact nonneg_of_mul_nonneg_right p (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,x₀⟩))

lemma Exchangeable.off (e : Exchangeable U F) (y₀ : y ∈ U) (z₀ : z ∈ U)
    (d : x ≠ y) (c : x ≠ z) : kernel F x y = kernel F x z := by
  have h := e.flip y₀ z₀ x y
  rw [swap_apply_left,swap_apply_of_ne_of_ne d c] at h
  exact h.symm

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairVariance
/-! A second moment lower bound for a subfamily of exchangeable columns. -/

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

variable {F : Columns n}

lemma Exchangeable.partial_row (e : Exchangeable U F) (s : V ⊆ U) (x₀ : x ∈ V)
    (y₀ : y ∈ U) (d : x ≠ y) :
    ∑ z ∈ V, kernel F x z = ((V.card:ℝ)-1)*kernel F x y + kernel F x x := by
  rw [←sum_erase_add _ _ x₀]
  have w (z : Fin n) (a : z ∈ V.erase x) : kernel F x z = kernel F x y :=
    e.off (s (mem_erase.mp a).2) y₀ (mem_erase.mp a).1.symm d
  rw [sum_congr rfl w,sum_const,nsmul_eq_mul,card_erase_of_mem x₀,
    Nat.cast_sub (Finset.card_pos.mpr ⟨x,x₀⟩),Nat.cast_one]

lemma Exchangeable.row_bound (e : Exchangeable U F) (s : V ⊆ U)
    (c : 2*V.card ≤ U.card) (x₀ : x ∈ V) :
    kernel F x x / 2 ≤ ∑ z ∈ V, kernel F x z := by
  have p : 0 ≤ kernel F x x := Law.lower _ _ _ (fun _ _ => mul_self_nonneg _)
  by_cases a : ∀ y ∈ V.erase x, 0 ≤ kernel F x y
  · rw [←sum_erase_add _ _ x₀]
    linarith only [p,sum_nonneg a]
  push Not at a
  obtain ⟨y,hy,b⟩ := a
  obtain ⟨d,l⟩ := mem_erase.mp hy
  have z := e.full (s x₀)
  rw [e.partial_row (Subset.refl _) (s x₀) (s l) d.symm] at z
  rw [e.partial_row s x₀ (s l) d.symm]
  have m := mul_le_mul_of_nonpos_right (show 2*(V.card:ℝ) ≤ U.card by exact_mod_cast c) b.le
  linarith only [m,b,z]

lemma Exchangeable.lower (e : Exchangeable U F) (s : V ⊆ U)
    (c : 2*V.card ≤ U.card) (b : ∀ x ∈ V, p ≤ kernel F x x) :
    V.card*(p/2) ≤ (randomPerm n).mean (fun σ => (∑ z ∈ V, F z σ)^2) := by
  rw [kernel_sum,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum (fun x hx =>
    (div_le_div_of_nonneg_right (b x hx) (by norm_num)).trans (e.row_bound s c hx))

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairOpen
/-! Pinned labels and the available columns of the difference test. -/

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

def pins (P : Listing n a) (x y : Fin n) := insert y (insert x (univ.image P))
def live (P : Listing n a) (W : Finset (Fin n)) := W \ univ.image P

lemma pin_card (P : Listing n a) (x y : Fin n) : (pins P x y).card ≤ a+2 := by
  have e := card_insert_le y (insert x (univ.image P))
  have d := card_insert_le x (univ.image P)
  have c : (univ.image P).card ≤ a := card_image_le.trans_eq (by simp)
  unfold pins
  omega

lemma available (hx : x ∉ W) (hy : y ∉ W) (P : Listing n a) :
    live P W ⊆ (pins P x y)ᶜ := by
  intro z hz
  obtain ⟨m,q⟩ := mem_sdiff.mp hz
  have a : z ≠ x := fun e => hx (e ▸ m)
  have b : z ≠ y := fun e => hy (e ▸ m)
  simp [pins,a,b,q]

lemma live_low (g : Good P₀ x y W) : W.card ≤ 2*(live P₀ W).card := by
  have d := card_sdiff_add_card_inter W (univ.image P₀)
  have a := g.few
  unfold live
  omega

lemma live_high (P : Listing n a) (W : Finset (Fin n)) :
    (live P W).card ≤ W.card := card_le_card sdiff_subset

lemma ample (P : Listing n a) (x y : Fin n) (hn : 2*(a+2) ≤ n)
    (m : 10*W.card ≤ n) : 2*(live P W).card ≤ ((pins P x y)ᶜ).card := by
  have u := pin_card P x y
  have w := card_add_card_compl (pins P x y)
  rw [Fintype.card_fin] at w
  have d := live_high P W
  omega

lemma move_eq (d : ∀ i ∈ pins P₀ x z, σ i = τ i) :
    move σ P₀ = move τ P₀ ∧ σ x = τ x ∧ σ z = τ z :=
  ⟨funext fun i => d _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))),
    d _ (mem_insert_of_mem (mem_insert_self _ _)),d _ (mem_insert_self _ _)⟩

lemma flag_query (H : Rel n (a+2)) (P : Listing n a) (x z : Fin n) :
    Queries (pins P x z) (flag H P x z) := by
  intro σ τ d
  obtain ⟨a,b,c⟩ := move_eq d
  unfold flag
  rw [a,b,c]

lemma exchange (H : Rel n (a+2)) (P : Listing n a) (x y : Fin n) :
    Exchangeable (pins P x y)ᶜ (score H P x y) := by
  intro i hi l hl σ z
  obtain ⟨a,b,c⟩ := move_eq (swap_fixed (mem_compl.mp hi) (mem_compl.mp hl) σ)
  unfold score flag
  rw [a,b,c,Perm.mul_apply]

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairLive
/-! Removing the columns in the pinned list, which contribute exactly zero. -/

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

variable [NeZero n]

lemma flag_zero (h : Regular H p) (hz : z ∈ univ.image P₀) (x : Fin n) (σ : Sym n) :
    flag H P₀ x z σ = 0 := by
  apply bit_no
  intro m
  have b := (put_inj _ _).mp (h.valid _ m)
  apply b.1
  rw [put_image]
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

lemma hits_live (h : Regular H p) (P : Listing n a) (W : Finset (Fin n))
    (x : Fin n) (σ : Sym n) :
    hits H W x P σ = ∑ z ∈ live P W, flag H P x z σ := by
  symm
  apply sum_subset sdiff_subset
  intro z hz e
  exact flag_zero h (by by_contra m;exact e (mem_sdiff.mpr ⟨hz,m⟩)) x σ

lemma drift_live (h : Layers S r j p G H D) (P : Listing n a) (W : Finset (Fin n))
    (x : Fin n) (σ : Sym n) :
    drift H D W x P σ = ∑ z ∈ live P W, loss H D P x z σ := by
  simp only [drift,hits_live h.main,hits_live h.outer,loss,sum_sub_distrib]

omit [NeZero n] in
lemma fresh_live (i : Function.Injective P₀) (x₀ : x ∉ univ.image P₀)
    (x₁ : x ∉ W) (m : z ∈ live P₀ W) : Function.Injective (put z (put x P₀)) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  rw [put_inj,put_image,put_inj]
  exact ⟨fun d => (mem_insert.mp d).elim (fun e => x₁ (e ▸ a)) b,x₀,i⟩

omit [NeZero n] in
lemma loss_probe (P : Listing n a) (H D : Rel n (a+2)) (x z : Fin n) :
    Queries (pins P x z) (loss H D P x z) :=
  fun _ _ t => congrArg₂ (· - ·) (flag_query D _ _ _ _ _ t) (flag_query H _ _ _ _ _ t)

omit [NeZero n] in
lemma half_arity (h : Window S R r k j ν) (ht : a+2 ≤ first n) : 2*(a+2) ≤ n := by
  have u := ht.trans (first_stage h.toLarge).top
  have d := h.toLarge.spare
  omega

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairDiag
/-! Distinct rows disagree on an available column with probability at least half the density. -/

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

variable [NeZero n]

lemma common (h : Regular H p) (ht : 2*(a+2) ≤ n) (b : y ∉ pins P₀ x z) :
    (randomPerm n).mean (fun σ => flag H P₀ x z σ * flag H P₀ y z σ) ≤
      4*p*(randomPerm n).mean (flag H P₀ x z) := by
  let Y₀ (σ : Sym n) := col H (move σ P₀) (σ z)
  have c : Reads (pins P₀ x z) Y₀ := by
    intro σ τ e
    obtain ⟨d,_,u⟩ := move_eq e
    unfold Y₀
    rw [d,u]
  have m := extra ((Nat.mul_le_mul_left 2 (pin_card P₀ x z)).trans ht) b
    (flag_query H P₀ x z) (flag_pos H P₀ x z) c (fun σ => h.col_cap _ (σ z))
  simpa only [Y₀,mem_col,flag] using m

lemma diag (b : Window S R r k j ν) (h : Layers S r j p G H D)
    (ht : 2*(a+2) ≤ n) (d : y ∉ pins P₀ x z)
    (c : Function.Injective (put z (put x P₀))) :
    p/2 ≤ kernel (score H P₀ x y) z z := by
  let μ := randomPerm n
  let X := flag H P₀ x z
  let Y := flag H P₀ y z
  have l : μ.mean X - 2 * μ.mean (fun σ => X σ * Y σ) ≤ kernel (score H P₀ x y) z z := by
    rw [←Law.scale,←Law.mean_sub]
    apply Law.mono
    intro σ _
    have u : X σ * X σ = X σ := by
      simp only [X,flag]
      unfold bit
      split <;> norm_num
    change X σ - 2*(X σ * Y σ) ≤ (X σ-Y σ)*(X σ-Y σ)
    linarith only [u,sq_nonneg (Y σ)]
  have q : 0 ≤ μ.mean X := μ.lower _ _ fun _ _ => bit_pos _
  have w := mul_le_mul_of_nonneg_right (h.rare.trans (near_zero _)) q
  have y := common h.main ht d
  linarith only [l,y,w,flag_lower b h.pos h.main c,h.pos]

lemma signal (b : Window S R r k j ν) (h : Layers S r j p G H D)
    (ht : a+2 ≤ first n) (r₀ : Reciprocal S R j p T W)
    (g : Good P₀ x y W) (x₀ : x ∉ W) (y₀ : y ∉ W) (d : x ≠ y) :
    (W.card:ℝ)*p/8 ≤ (randomPerm n).mean
      (fun σ => (hits H W x P₀ σ - hits H W y P₀ σ)^2) := by
  have hs := half_arity b ht
  have u := exchange H P₀ x y
  have l (z : Fin n) (hz : z ∈ live P₀ W) : p/2 ≤ kernel (score H P₀ x y) z z := by
    have m : y ≠ z := fun a => y₀ (a ▸ (mem_sdiff.mp hz).1)
    exact diag b h hs (by simp [pins,m,d.symm,g.right]) (fresh_live g.inj g.left x₀ hz)
  have e := u.lower (available x₀ y₀ P₀) (ample P₀ x y hs r₀.small) l
  simp only [score,sum_sub_distrib] at e
  simp only [hits_live h.main]
  have z : (W.card:ℝ) ≤ 2*(live P₀ W).card := by exact_mod_cast live_low g
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right z h.pos.le]) e

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairSquare
/-! A second moment upper bound from the one-column and two-column means. -/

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

variable {F : Columns n}

lemma square_upper (p₀ : 0 ≤ p) (r₀ : 0 ≤ r)
    (d : ∀ z ∈ V, kernel F z z ≤ r) (w : ∀ z ∈ V, ∀ y ∈ V, z ≠ y → kernel F z y ≤ 4*p*r) :
    (randomPerm n).mean (fun σ => (∑ z ∈ V, F z σ)^2) ≤
      V.card*((1+4*V.card*p)*r) := by
  rw [kernel_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z hz
  rw [←sum_erase_add _ _ hz]
  refine (add_le_add (sum_le_card_nsmul _ _ _ (fun y hy =>
    w z hz y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)) (d z hz)).trans ?_
  rw [nsmul_eq_mul]
  have m : ((V.erase z).card:ℝ) ≤ V.card := Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  exact (add_le_add_left (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ 4*p*r)) r).trans_eq
    (by ring)

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairNoise
/-! The boundary of the trimmed relation makes a small contribution on every good sample. -/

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

variable [NeZero n]

omit [NeZero n] in
lemma noise_diag (c : Carries S r H D) (P : Listing n a) (x z : Fin n) :
    kernel (loss H D P x) z z ≤ (randomPerm n).mean (loss H D P x z) := by
  apply Law.mono
  intro σ _
  obtain ⟨l,u⟩ := loss_range c P x z σ
  exact mul_le_of_le_one_right l (u.trans (flag_le _ _ _ _ _))

lemma noise_pair (c : Carries S r H D) (b : Regular D p)
    (ht : 2*(a+2) ≤ n) (d : w ∉ pins P₀ x z) :
    kernel (loss H D P₀ x) z w ≤ 4*p*(randomPerm n).mean (loss H D P₀ x z) := by
  let Y₀ (σ : Sym n) := row D (move σ P₀) (σ x)
  have e : Reads (pins P₀ x z) Y₀ := by
    intro σ τ v
    obtain ⟨u,l,_⟩ := move_eq v
    unfold Y₀
    rw [u,l]
  have u := extra ((Nat.mul_le_mul_left 2 (pin_card P₀ x z)).trans ht) d (loss_probe P₀ H D x z)
    (fun σ => (loss_range c _ _ _ σ).1) e (fun σ => b.row_cap _ (σ x))
  simp only [Y₀,mem_row] at u
  refine le_trans ?_ u
  exact Law.mono _ fun σ _ => mul_le_mul_of_nonneg_left
    (loss_range c _ _ _ σ).2 (loss_range c _ _ _ σ).1

lemma noise_single (b : Window S R r k j ν) (ht : a+2 ≤ first n)
    (h : Layers S r j p G H D) (r₀ : Reciprocal S R j p T W)
    (i : Function.Injective P₀) (x₀ : x ∉ univ.image P₀) (x₁ : x ∉ W) :
    (randomPerm n).mean (fun σ => (drift H D W x P₀ σ)^2) ≤ (W.card:ℝ)*p/100 := by
  let V := live P₀ W
  have l (z : Fin n) (hz : z ∈ V) := loss_upper b ht h (fresh_live i x₀ x₁ hz)
  have a (z : Fin n) (hz : z ∈ V) (w : Fin n) (hw : w ∈ V) (d : z ≠ w) :
      kernel (loss H D P₀ x) z w ≤ 4*p*(4*tiny n 50*p) := by
    obtain ⟨m,e⟩ := mem_sdiff.mp hw
    have w₁ : w ≠ x := fun r => x₁ (r ▸ m)
    exact (noise_pair h.b h.outer (half_arity b ht)
      (by simp [pins,w₁,d.symm,e])).trans (mul_le_mul_of_nonneg_left (l z hz)
        (mul_nonneg (by norm_num) h.pos.le))
  simp only [drift_live h]
  have c : (V.card:ℝ) ≤ W.card := Nat.cast_le.mpr (live_high _ _)
  have y := h.pos
  have e := tiny_pos n 50
  refine (square_upper h.pos.le (by positivity)
    (fun z hz => (noise_diag h.b P₀ x z).trans (l z hz)) a).trans ?_
  calc
    _ ≤ (W.card:ℝ)*((1+4*W.card*p)*(4*tiny n 50*p)) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (probe_noise b r₀)
        (show 0 ≤ (W.card:ℝ)*p by positivity)]

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairAction
/-! Fixed sampled labels and a preserved set force the statistic to be nonpositive. -/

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

lemma pin_inverse {w : A n} (pin : Pins w T) : Pins w⁻¹ T :=
  fun i e => w.val.symm_apply_eq.mpr (pin i e).symm

lemma permutes {w : A n} (h : ∀ i ∈ W, w.val i ∈ W) : W.image w.val = W :=
  eq_of_subset_of_card_le (image_subset_iff.mpr h)
    (card_image_of_injective W w.val.injective).ge

lemma hit_move (b : Window S R r k j ν) (c : Carries S r H D) (ps : Preserved S R T W)
    {g V₀ : A n} (hv : V₀ ∈ ball S r) (hg : g ∈ ball S (2*R))
    (pin : Pins g (T ∪ univ.image P₀)) (e : g.val x = y) :
    hits H W x P₀ V₀.val ≤ hits D W y P₀ V₀.val := by
  have q := permutes (ps g hg (fun i hi => pin i (mem_union_left _ hi)))
  unfold hits
  nth_rw 2 [←q]
  rw [sum_image g.val.injective.injOn]
  apply sum_le_sum
  intro i _
  apply bit_mono
  have a := b.toArena.start
  let Z := V₀*g*V₀⁻¹
  have z : Z ∈ ball S (3*r) :=
    ball_mono (by linarith only [a] : 2*R+2*r ≤ 3*r)
      (conjugate_length (by linarith only [b.base]) (zero_le_one.trans b.toArena.rad) hg hv)
  have u (i : Fin n) : Z.val (V₀.val i) = V₀.val (g.val i) := by
    change V₀.val (g.val (V₀.val.symm (V₀.val i))) = _
    rw [Equiv.symm_apply_apply]
  have w : move Z.val (move V₀.val P₀) = move V₀.val P₀ := by
    funext m
    exact (u _).trans (congrArg V₀.val (pin _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ m)))))
  have d := c Z z (put (V₀.val i) (put (V₀.val x) (move V₀.val P₀)))
  rw [put_move,put_move,w,u,u,e] at d
  exact d

lemma probe_nonpos (b : Window S R r k j ν) (c : Carries S r H D)
    (ps : Preserved S R T W) (e : Edge S R (T ∪ univ.image P₀) x y)
    (v : A n) (hv : v ∈ ball S r) : probe H D W x y P₀ v.val ≤ 0 := by
  obtain ⟨w,hw,p,d⟩ := e
  have u := hit_move b c ps hv hw p d
  have l := hit_move b c ps hv (mem_ball_inv hw) (pin_inverse p)
    (show (w⁻¹).val y = x from w.val.symm_apply_eq.mpr d.symm)
  have q := hits_le c W P₀ x v.val
  have r := hits_le c W P₀ y v.val
  apply sub_nonpos.mpr
  exact sq_le_sq.mpr ((abs_le.mpr ⟨by unfold drift;linarith only [l,r],
    by unfold drift;linarith only [u,q]⟩).trans (le_abs_self _))

end Babai.Alt.Slot.Pair
end

noncomputable section -- Babai.PairFinish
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

variable [NeZero n]

lemma reference (b : Window S R r k j ν) (h : Layers S r j p G H D)
    (ht : a+2 ≤ first n) (r₀ : Reciprocal S R j p T W)
    (g : Good P₀ x y W) (x₀ : x ∉ W) (y₀ : y ∉ W) (d : x ≠ y) :
    ((2:ℝ)^k)⁻¹ ≤ (randomPerm n).mean (probe H D W x y P₀) := by
  let μ := randomPerm n
  let f := drift H D W x P₀
  let q := drift H D W y P₀
  have c : μ.mean (fun σ => (f σ+q σ)^2) ≤ 2*(μ.mean (fun σ => f σ^2)+μ.mean (fun σ => q σ^2)) := by
    rw [←Law.mean_add,←Law.scale]
    exact μ.mono fun σ _ => by linarith only [sq_nonneg (f σ-q σ)]
  unfold probe
  rw [Law.mean_sub]
  have z := r₀.low
  have m : 0 ≤ (W.card:ℝ)*p := (exp_pos _).le.trans z
  linarith only [probe_signal b r₀,c,signal b h ht r₀ g x₀ y₀ d,m,
    noise_single b ht h r₀ g.inj g.left x₀,noise_single b ht h r₀ g.inj g.right y₀]

omit [NeZero n] in
theorem pair_step : PairStep := by
  intro n k j a inst S r R ν b _ _ ht p G H D h T W r₀ x hx y hy d
  exact ⟨probe H D W x y,probe_ok b h r₀ _ _,
    fun _ g => ⟨reference b h ht r₀ g hx hy d,probe_nonpos b h.b r₀.stable⟩⟩

end Babai.Alt.Slot.Pair
end
