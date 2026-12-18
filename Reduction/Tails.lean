import Reduction.Lists

noncomputable section -- Babai.TailTransfer
/-! A heavy terminal atom forces every earlier fibre to be large.
This removes the separate probability of small-prefix leakage. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

lemma atom (hj : J.Nonempty) (y z : Tuples n h) :
    (Law.uniform hj).kernel z y = (J.card:ℝ)⁻¹ * (fibre J y z).card := by
  have e (g : A n) : (g • y = z) = (g.val ∘ y = z) :=
    propext (Function.Embedding.coe_injective.eq_iff.symm)
  change (J.card:ℝ)⁻¹ * (∑ g ∈ J, bit (g • y = z)) = _
  simp_rw [e]
  rw [bit_sum]
  rfl

lemma heavy_atom (hj : J.Nonempty) (hb : 0 ≤ β) (ht : 0 ≤ τ)
    (big : H ≤ (J.card:ℝ)*τ) (y z : Tuples n h) :
    (Law.uniform hj).heavy τ z y * (τ^β*((J.card:ℝ)*(J.card:ℝ)^β)) ≤
      potential H β (fibre J y z) := by
  let m := ((fibre J y z).card:ℝ)
  have jp : (0:ℝ) < J.card := Nat.cast_pos.mpr (card_pos.mpr hj)
  rw [Law.heavy,atom]
  by_cases high : τ < (J.card:ℝ)⁻¹*m
  · have e : (J.card:ℝ)*τ < m := (lt_inv_mul_iff₀ jp).mp high
    rw [bit_yes high,one_mul,potential,bit_yes (big.trans e.le),one_mul]
    have q := rpow_le_rpow (mul_nonneg jp.le ht) e.le hb
    rw [mul_rpow jp.le ht] at q
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (show 0 ≤ m from Nat.cast_nonneg _))
    change (J.card:ℝ)⁻¹ * m * _ ≤ _
    exact le_of_eq (by field_simp;exact mul_comm _ _)
  rw [bit_no high,zero_mul,zero_mul]
  exact potential_nn _ _ _

lemma sum_embedded {f : (Fin h → Fin n) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x : Tuples n h, f x ≤ ∑ x, f x := by
  change ∑ x : Tuples n h, f (showTuple x) ≤ _
  rw [← sum_image (g:=showTuple) (f:=f) showTuple_inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf _)

lemma heavy_total (hj : J.Nonempty) (hb : 0 ≤ β) (ht : 0 ≤ τ)
    (big : H ≤ (J.card:ℝ)*τ) :
    (∑ y : Tuples n h, ∑ z : Tuples n h, (Law.uniform hj).heavy τ z y) *
        (τ^β*((J.card:ℝ)*(J.card:ℝ)^β)) ≤ total H β J h := by
  simp_rw [sum_mul]
  let f (x y : Fin h → Fin n) := potential H β (fibre J x y)
  refine (sum_le_sum (fun y _ => sum_le_sum (fun z _ => heavy_atom hj hb ht big y z))).trans ?_
  refine le_trans ?_ (sum_embedded (f:=fun x => ∑ y, f x y)
    (fun _ => sum_nonneg (fun _ _ => potential_nn _ _ _)))
  exact sum_le_sum fun y _ => sum_embedded (f:=f y) (fun _ => potential_nn _ _ _)

theorem OneStep.tail (g : OneStep B H β M) (hM : 0 ≤ M) (sub : J ⊆ B)
    (hj : J.Nonempty) (hb : 0 ≤ β) (ht : 0 < τ) (big : H ≤ (J.card:ℝ)*τ)
    (price : M^h ≤ slots n h * σ * τ^β) :
    (Law.uniform hj).Tail (Tuples n h) τ σ := by
  rw [Law.Tail,slots_card]
  have jp : (0:ℝ) < J.card := Nat.cast_pos.mpr (card_pos.mpr hj)
  apply le_of_mul_le_mul_right _ (show 0 < τ^β*((J.card:ℝ)*(J.card:ℝ)^β) by positivity)
  refine (heavy_total hj hb ht.le big).trans ((g.iterate hM sub h).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul price (mul_le_of_le_one_left (by positivity) (bit_le _))
    (potential_nn _ _ _) ((pow_nonneg hM h).trans price)

end Tails
end Babai.Alt
end

noncomputable section -- Babai.Fractional
/-! A one-letter saving n^(-ξ) gives transition-tail exponent ξρ/4
at every length. The only size condition on J refers to heavy atoms. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

def listAtom (n : ℕ) (ρ : ℝ) := (n:ℝ)^(-(1-ρ/4))
def listLoss (n : ℕ) (ξ : ℝ) := (n:ℝ)^(-ξ)
def exponent (ξ ρ : ℝ) := ξ*ρ/4

lemma fraction_one (hn : 1 ≤ n) (hr : 0 ≤ ρ) (hx : 0 ≤ ξ)
    (room : 4 ≤ (n:ℝ)^(ξ*ρ/2)) :
    (n:ℝ)*(listAtom n ρ ^ ξ + listLoss n ξ) ≤
      (n:ℝ)/2 * (n:ℝ)^(-exponent ξ ρ) * ((n:ℝ)^(-(1-ρ)))^ξ := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have e : listLoss n ξ ≤ listAtom n ρ ^ ξ := by
    rw [listAtom,listLoss,← rpow_mul p.le]
    exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      (by linarith only [mul_nonneg hr hx])
  have g : 4 * listAtom n ρ ^ ξ ≤ (n:ℝ)^(-exponent ξ ρ) * ((n:ℝ)^(-(1-ρ)))^ξ := by
    unfold listAtom
    rw [← rpow_mul p.le,← rpow_mul p.le,← rpow_add p]
    refine (mul_le_mul_of_nonneg_right room (by positivity)).trans_eq ?_
    rw [← rpow_add p,exponent]
    congr 1
    ring
  rw [mul_assoc ((n:ℝ)/2)]
  linarith only [mul_le_mul_of_nonneg_left e p.le,mul_le_mul_of_nonneg_left g p.le]

lemma fraction_price (hn : 1 ≤ n) (hr : 0 ≤ ρ) (hx : 0 ≤ ξ)
    (room : 4 ≤ (n:ℝ)^(ξ*ρ/2)) (hh : 2*h ≤ n) :
    ((n:ℝ)*(listAtom n ρ ^ ξ + listLoss n ξ))^h ≤
      slots n h * decay n h (exponent ξ ρ) * (threshold n h ρ)^ξ := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine (pow_le_pow_left₀ (by unfold listAtom listLoss;positivity)
    (fraction_one hn hr hx room) h).trans ?_
  rw [mul_pow,mul_pow,← rpow_mul_natCast p.le,decay,threshold,
    ← rpow_mul_natCast (show 0 ≤ (n:ℝ)^(-(1-ρ)) by positivity),
    mul_comm ξ (h:ℝ),rpow_natCast_mul (by positivity),← rpow_mul_natCast p.le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slots_pow hh) (by positivity)) (by positivity)

theorem AvoidLists.tail (avoid : AvoidLists B H (listAtom n ρ)⁻¹ (listLoss n ξ))
    (hn : 1 ≤ n) (hr : 0 ≤ ρ) (hx : 0 ≤ ξ) (room : 4 ≤ (n:ℝ)^(ξ*ρ/2))
    (hh : 2*h ≤ n) (sub : J ⊆ B) (hj : J.Nonempty) (hH : 0 < H)
    (big : H ≤ (J.card:ℝ)*threshold n h ρ) :
    (Law.uniform hj).Tail (Tuples n h) (threshold n h ρ) (decay n h (exponent ξ ρ)) := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have t := avoid.step hH (by unfold listAtom;positivity) hx
  exact t.tail (by unfold listAtom listLoss;positivity) sub hj hx
    (by unfold threshold;positivity) big (fraction_price hn hr hx room hh)

end Tails
end Babai.Alt
end

noncomputable section -- Babai.ListTest
/-! One randomized list test. Only pair mixing is used. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

variable {D : Fin n → Finset (Fin n)} {x z : Fin n}

def test (D : Fin n → Finset (Fin n)) (x z : Fin n) (p : A n × A n) :=
  (p.2*p.1).val z ∈ D (p.1.val x)

def trueSet (D : Fin n → Finset (Fin n)) (Y : A n) :=
  univ.filter (fun i => Y.val i ∈ D i)

lemma first_hits (D : Fin n → Finset (Fin n)) (J : Finset (A n)) :
    hits J D = ∑ Y ∈ J, ((trueSet D Y).card:ℝ) := by
  unfold hits trueSet
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => bit_sum _ _

lemma test_lower (hj : J.Nonempty) (mix : Spread μ id 2 (1/2))
    (D : Fin n → Finset (Fin n)) (x : Fin n) :
    hits J D * ((1/2)*(n:ℝ)⁻¹) * (J.card:ℝ)⁻¹ ≤
      (μ.independent (Law.uniform hj)).prob (test D x x) := by
  rw [Law.independent_swap,Law.independent_prob]
  have hh (Y : A n) : ((trueSet D Y).card:ℝ) * ((1/2)*(n:ℝ)⁻¹) ≤
      μ.prob (fun V => test D x x (V,Y)) := by
    have b := mix.hits_lower (by norm_num : 1 ≤ 2) x (trueSet D Y)
    rw [show (1-1/2:ℝ) = 1/2 by norm_num] at b
    exact b.trans (μ.prob_mono (fun _ _ h => (mem_filter.mp h).2))
  let f (Y : A n) := μ.prob (fun V => test D x x (V,Y))
  change _ ≤ (J.card:ℝ)⁻¹ * ∑ Y ∈ J, f Y
  rw [first_hits,mul_comm _ (J.card:ℝ)⁻¹,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => hh _) (by positivity)

lemma pair_atom (mix : Spread μ id 2 (1/2)) (ne : x ≠ z) (a b : Fin n) :
    μ.prob (fun V => V.val x = a ∧ V.val z = b) ≤
      2*(slots n 2)⁻¹ := by
  by_cases eq : a = b
  · apply μ.cap
    intro V _
    rw [bit_no (fun h => ne (V.val.injective (h.1.trans (eq.trans h.2.symm))))]
    unfold slots;positivity
  have h := mix.upper le_rfl (pair x z ne) (pair a b eq)
  refine le_trans (μ.prob_mono (fun _ _ h => pair_eq.mpr h)) (h.trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma one_wrong (mix : Spread μ id 2 (1/2)) (ne : x ≠ z)
    (size : ∀ i, ((D i).card:ℝ) ≤ w) (Y : A n) (a : Fin n) :
    μ.prob (fun V => V.val x = a ∧ Y.val (V.val z) ∈ D a) ≤ w * (2*(slots n 2)⁻¹) := by
  refine (μ.union_bound (D a) (fun b V => V.val x = a ∧ V.val z = Y.val.symm b)
    (fun V _ h => ⟨_,h.2,h.1,(Y.val.symm_apply_apply _).symm⟩)
    (fun _ _ => pair_atom mix ne _ _)).trans ?_
  exact mul_le_mul_of_nonneg_right (size _) (by unfold slots;positivity)

lemma test_upper (hn : 4 ≤ n) (hj : J.Nonempty) (mix : Spread μ id 2 (1/2))
    (ne : x ≠ z) (size : ∀ i, ((D i).card:ℝ) ≤ w) :
    (μ.independent (Law.uniform hj)).prob (test D x z) ≤ 8*w/n := by
  rw [Law.independent_swap,Law.independent_prob]
  apply (Law.uniform hj).cap
  intro Y _
  refine (μ.union_bound univ (fun a V => V.val x = a ∧ Y.val (V.val z) ∈ D a)
    (fun V _ h => ⟨_,mem_univ _,rfl,h⟩) (fun _ _ => one_wrong mix ne size Y _)).trans ?_
  rw [card_univ,Fintype.card_fin]
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw : 0 ≤ w := (Nat.cast_nonneg _).trans (size x)
  have hl := inv_anti₀ (show (0:ℝ) < ((n:ℝ)/2)^2 by positivity) (slots_pow hn)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by norm_num)) hw)
    hn'.le).trans_eq (by field_simp; ring)

end Tails
end Babai.Alt
end

noncomputable section -- Babai.Isolate
/-! Simultaneous tests isolate many inputs, in expectation over the
two independent arrays. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

variable {D : Fin n → Finset (Fin n)} {x z : Fin n}

abbrev ArrayG (n m : ℕ) := Fin m → A n

def passes (D : Fin n → Finset (Fin n)) (x z : Fin n) (V Y : ArrayG n m) :=
  ∀ i, test D x z (V i,Y i)

def isolates (D : Fin n → Finset (Fin n)) (V Y : ArrayG n m) (x : Fin n) :=
  passes D x x V Y ∧ ∀ z, passes D x z V Y → x = z

def tally (D : Fin n → Finset (Fin n)) (V Y : ArrayG n m) :=
  ∑ x, bit (isolates D V Y x)

def experiment (μ : Law B) (hj : J.Nonempty) (m : ℕ) :=
  (μ.iid m).independent (Law.uniform (pool_ready hj m))

lemma repeated (μ : Law B) (hj : J.Nonempty) (m : ℕ) (D : Fin n → Finset (Fin n))
    (x z : Fin n) :
    (experiment μ hj m).prob (fun t => passes D x z t.1 t.2) =
      (μ.independent (Law.uniform hj)).prob (test D x z) ^ m :=
  μ.independent_iid hj (test D x z) m

lemma errors (hn : 4 ≤ n) (hj : J.Nonempty) (mix : Spread μ id 2 (1/2))
    (size : ∀ i, ((D i).card:ℝ) ≤ w) (m : ℕ) (x : Fin n) :
    (experiment μ hj m).prob (fun t => ∃ z, x ≠ z ∧ passes D x z t.1 t.2) ≤
      (n:ℝ)*(8*w/n)^m := by
  let ξ := experiment μ hj m
  have p : 0 ≤ w := (Nat.cast_nonneg _).trans (size x)
  have e (z : Fin n) (_ : z ∈ univ) :
      ξ.prob (fun t => x ≠ z ∧ passes D x z t.1 t.2) ≤ (8*w/n)^m := by
    by_cases ne : x ≠ z
    · refine le_trans (ξ.prob_mono (Q:=fun t => passes D x z t.1 t.2)
        (fun _ _ h => h.2)) ?_
      rw [show ξ = experiment μ hj m from rfl,repeated]
      exact pow_le_pow_left₀ (Law.prob_nonneg _ _) (test_upper hn hj mix ne size) _
    apply ξ.cap
    intro t _
    rw [bit_no (fun h => ne h.1)]
    positivity
  simpa only [card_univ,Fintype.card_fin] using
    ξ.union_bound (P:=fun t => ∃ z, x ≠ z ∧ passes D x z t.1 t.2) univ
      (fun z t => x ≠ z ∧ passes D x z t.1 t.2)
      (fun _ _ h => by obtain ⟨z,hz⟩ := h; exact ⟨z,mem_univ _,hz⟩) e

lemma isolation (hn : 4 ≤ n) (hj : J.Nonempty) (mix : Spread μ id 2 (1/2))
    (size : ∀ i, ((D i).card:ℝ) ≤ w) (hs : 0 ≤ s)
    (high : (n:ℝ)*J.card*s ≤ hits J D) (m : ℕ) (x : Fin n) :
    (s/2)^m - (n:ℝ)*(8*w/n)^m ≤
      (experiment μ hj m).prob (fun t => isolates D t.1 t.2 x) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp : (0:ℝ) < J.card := Nat.cast_pos.mpr (card_pos.mpr hj)
  have lb : s/2 ≤ (μ.independent (Law.uniform hj)).prob (test D x x) := by
    refine le_trans ?_ (test_lower hj mix D x)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right high (show 0 ≤ 1/2*(n:ℝ)⁻¹ by positivity)) (inv_nonneg.mpr hp.le))
    exact le_of_eq (by field_simp)
  have v := pow_le_pow_left₀ (by positivity) lb m
  rw [← repeated] at v
  apply sub_le_iff_le_add.mpr
  refine v.trans (le_trans ?_ (add_le_add_right (errors hn hj mix size m x) _))
  apply Law.split_le
  intro t _ h
  by_cases e : ∀ z, passes D x z t.1 t.2 → x = z
  · exact Or.inl ⟨h,e⟩
  push Not at e
  obtain ⟨z,a,b⟩ := e
  exact Or.inr ⟨z,b,a⟩

lemma expected (hn : 4 ≤ n) (hj : J.Nonempty) (mix : Spread μ id 2 (1/2))
    (size : ∀ i, ((D i).card:ℝ) ≤ w) (hs : 0 ≤ s)
    (high : (n:ℝ)*J.card*s ≤ hits J D) (m : ℕ) :
    (n:ℝ)*((s/2)^m - (n:ℝ)*(8*w/n)^m) ≤
      (experiment μ hj m).mean (fun t => tally D t.1 t.2) := by
  unfold tally
  rw [(experiment μ hj m).linear_sum univ (fun x t => bit (isolates D t.1 t.2 x))]
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using!
    sum_le_sum (s:=univ) (fun x _ => isolation hn hj mix size hs high m x)

end Tails
end Babai.Alt
end

noncomputable section -- Babai.DifferenceKey
/-! Quotienting simultaneous tests by their common right translation
saves one full ball factor. A collision identifies a short word fixing
all the inputs isolated by both arrays. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

variable {D : Fin n → Finset (Fin n)} {x z : Fin n}

variable {S : Finset (A n)} {V Y Z : ArrayG n (m+1)}

def component (V Y : ArrayG n (m+1)) (i : Fin (m+1)) := Y i * V i

def key (V Y : ArrayG n (m+1)) : ArrayG n m :=
  fun i => component V Y i.succ * (component V Y 0)⁻¹

def transfer (V Y Z : ArrayG n (m+1)) :=
  (component V Z 0)⁻¹ * component V Y 0

lemma component_short (hr : 0 ≤ r) (sub : J ⊆ ball S r)
    (hv : V ∈ pool (ball S r) (m+1)) (hy : Y ∈ pool J (m+1)) (i : Fin (m+1)) :
    component V Y i ∈ ball S (2*r) :=
  ball_mono (by linarith : r+r ≤ 2*r) (mem_ball_mul hr hr
    (sub (pool_mem.mp hy i)) (pool_mem.mp hv i))

lemma key_short (hr : 0 ≤ r) (sub : J ⊆ ball S r)
    (hv : V ∈ pool (ball S r) (m+1)) (hy : Y ∈ pool J (m+1)) :
    key V Y ∈ pool (ball S (4*r)) m :=
  pool_mem.mpr fun i => ball_mono (by linarith : 2*r+2*r ≤ 4*r)
    (mem_ball_mul (by positivity) (by positivity) (component_short hr sub hv hy i.succ)
      (mem_ball_inv (component_short hr sub hv hy 0)))

lemma transfer_short (hr : 0 ≤ r) (sub : J ⊆ ball S r)
    (hv : V ∈ pool (ball S r) (m+1)) (hy : Y ∈ pool J (m+1)) (hz : Z ∈ pool J (m+1)) :
    transfer V Y Z ∈ ball S (4*r) :=
  ball_mono (by linarith : 2*r+2*r ≤ 4*r)
    (mem_ball_mul (by positivity) (by positivity)
      (mem_ball_inv (component_short hr sub hv hz 0)) (component_short hr sub hv hy 0))

lemma key_eq (same : key V Y = key V Z) (i : Fin (m+1)) :
    component V Z i * transfer V Y Z = component V Y i := by
  cases i using Fin.cases with
  | zero => rw [transfer,mul_inv_cancel_left]
  | succ j =>
    have e := congrFun same j
    rw [transfer,← mul_assoc,← show component V Y j.succ * (component V Y 0)⁻¹ =
      component V Z j.succ * (component V Z 0)⁻¹ from e,inv_mul_cancel_right]

lemma transfer_ne (same : key V Y = key V Z) (diff : Y ≠ Z) : transfer V Y Z ≠ 1 := by
  intro eq
  apply diff
  funext i
  have e := key_eq same i
  rw [eq,mul_one] at e
  exact mul_right_cancel e.symm

lemma shared (same : key V Y = key V Z) (hy : isolates D V Y x)
    (hz : isolates D V Z x) : x ∈ fixed (transfer V Y Z) := by
  rw [mem_fixed]
  symm
  apply hz.2
  intro i
  have e : (component V Z i).val ((transfer V Y Z).val x) = (component V Y i).val x :=
    congrArg (fun g : A n => g.val x) (key_eq same i)
  change (component V Z i).val ((transfer V Y Z).val x) ∈ _
  rw [e]
  exact hy.1 i

lemma common_bound (hr : 0 ≤ r) (sep : Separated S (4*r)) (sub : J ⊆ ball S r)
    (hv : V ∈ pool (ball S r) (m+1)) (hy : Y ∈ pool J (m+1)) (hz : Z ∈ pool J (m+1))
    (same : key V Y = key V Z) (diff : Y ≠ Z) (D : Fin n → Finset (Fin n)) :
    ∑ x, bit (isolates D V Y x ∧ isolates D V Z x) ≤ (n:ℝ)^(99/100:ℝ) := by
  rw [bit_sum]
  refine le_trans ?_ (sep _ (transfer_short hr sub hv hy hz) (transfer_ne same diff)).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := (mem_filter.mp hx).2
  exact shared same a b

end Tails
end Babai.Alt
end

noncomputable section -- Babai.Packing
/-! Packing sets with bounded pair intersections, separately in each
record. The additive n² per record is deliberately coarse. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

open Classical
variable {n : ℕ} {T : Finset X} {D : Finset Y} {P : X → Fin n → Prop}

lemma multiplicity (T : Finset X) (P : X → Fin n → Prop) :
    ∑ i, (∑ x ∈ T, bit (P x i))^2 =
      ∑ x ∈ T, ∑ y ∈ T, ∑ i, bit (P x i ∧ P y i) := by
  simp_rw [sq,sum_mul,mul_sum,bit_and]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma incidence_upper (ha : 0 ≤ a)
    (sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∑ i, bit (P x i ∧ P y i) ≤ a) (x : X)
    (hx : x ∈ T) : ∑ y ∈ T, ∑ i, bit (P x i ∧ P y i) ≤ (n:ℝ)+T.card*a := by
  have h (y : X) (hy : y ∈ T) :
      ∑ i, bit (P x i ∧ P y i) ≤ (if y = x then (n:ℝ) else 0) + a := by
    by_cases e : y = x
    · simp only [e,ite_true]
      apply le_trans _ (le_add_of_nonneg_right ha)
      simpa using sum_le_sum (s:=univ) (fun i _ => bit_le (P x i ∧ P x i))
    rw [ite_eq_right e,zero_add]
    exact sep x hx y hy (Ne.symm e)
  simpa [sum_add_distrib,hx] using sum_le_sum h

theorem pack (ha : 0 ≤ a) (hc : 1 ≤ c) (sq : (n:ℝ)*a ≤ c^2)
    (sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∑ i, bit (P x i ∧ P y i) ≤ a) :
    ∑ x ∈ T, ∑ i, bit (P x i) ≤ T.card*c + (n:ℝ)^2 := by
  rw [sum_comm]
  have low := sum_sq_le (fun i => ∑ x ∈ T, bit (P x i))
  rw [Fintype.card_fin,energy,multiplicity] at low
  have high := sum_le_sum (incidence_upper ha sep)
  rw [sum_const,nsmul_eq_mul] at high
  have b := low.trans (mul_le_mul_of_nonneg_left high (by positivity))
  apply le_of_sq_le_sq _ (by have := zero_le_one.trans hc; positivity)
  refine b.trans ?_
  have c1 : 1 ≤ 2*c := by linarith
  linarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg (T.card:ℝ)),
    mul_le_mul_of_nonneg_left c1 (show 0 ≤ (T.card:ℝ)*n^2 by positivity),
    sq_nonneg ((n:ℝ)^2)]

theorem pack_records [DecidableEq Y] (record : X → Y) (code : ∀ x ∈ T, record x ∈ D)
    (ha : 0 ≤ a) (hc : 1 ≤ c) (sq : (n:ℝ)*a ≤ c^2)
    (sep : ∀ x ∈ T, ∀ y ∈ T, record x = record y → x ≠ y →
      ∑ i, bit (P x i ∧ P y i) ≤ a) :
    ∑ x ∈ T, ∑ i, bit (P x i) ≤ T.card*c + D.card*(n:ℝ)^2 := by
  have h (d : Y) (_ : d ∈ D) :
      ∑ x ∈ T with record x = d, ∑ i, bit (P x i) ≤
        ((T.filter fun x => record x = d).card:ℝ)*c + (n:ℝ)^2 := by
    refine pack ha hc sq ?_
    intro x hx y hy
    obtain ⟨xT,rfl⟩ := mem_filter.mp hx
    obtain ⟨yT,he⟩ := mem_filter.mp hy
    exact sep _ xT _ yT he.symm
  have e := sum_le_sum h
  have size : ∑ d ∈ D, ((T.filter fun x => record x = d).card:ℝ) = T.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to code (fun _ => (1:ℝ))
  rwa [sum_fiberwise_of_maps_to code,sum_add_distrib,← sum_mul,size,sum_const,nsmul_eq_mul] at e

end Babai
end

noncomputable section -- Babai.PackingExit
/-! Packing bound and contradiction supplying the one-coordinate estimate. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

variable {D : Fin n → Finset (Fin n)} {x z : Fin n}

variable {S : Finset (A n)} {V Y Z : ArrayG n (m+1)}

def floorLoss (n : ℕ) := (n:ℝ)^(199/200:ℝ)

lemma test_pack (hn : 1 ≤ n) (hr : 0 ≤ r) (sep : Separated S (4*r))
    (sub : J ⊆ ball S r) (hv : V ∈ pool (ball S r) (m+1)) (D : Fin n → Finset (Fin n)) :
    ∑ Y ∈ pool J (m+1), tally D V Y ≤
      (pool J (m+1)).card * floorLoss n +
      (pool (ball S (4*r)) m).card * (n:ℝ)^2 := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have f : 1 ≤ floorLoss n :=
    one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)
  have e : (n:ℝ)*(n:ℝ)^(99/100:ℝ) = floorLoss n ^ 2 := by
    rw [floorLoss,← rpow_mul_natCast p.le]
    calc
      _ = (n:ℝ)^((1:ℝ)+99/100) := by rw [rpow_add p,rpow_one]
      _ = _ := by congr 1;norm_num
  exact pack_records (P:=isolates D V) (key V) (fun _ hy => key_short hr sub hv hy)
    (by positivity) f e.le (fun _ hy _ hz same diff => common_bound hr sep sub hv hy hz same diff D)

lemma expected_upper (hn : 1 ≤ n) (hr : 0 ≤ r) (sep : Separated S (4*r))
    (sub : J ⊆ ball S r) (hj : J.Nonempty) (μ : Law (ball S r))
    (budget : ((ball S (4*r)).card:ℝ)^m * (n:ℝ)^2 ≤ (J.card:ℝ)^(m+1))
    (D : Fin n → Finset (Fin n)) :
    (experiment μ hj (m+1)).mean (fun t => tally D t.1 t.2) ≤ floorLoss n + 1 := by
  apply (μ.iid (m+1)).cap
  intro V hv
  change ((pool J (m+1)).card:ℝ)⁻¹ * ∑ Y ∈ pool J (m+1), tally D V Y ≤ _
  apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (pool_ready hj (m+1))))).mpr
  rw [mul_add,mul_one]
  refine (test_pack hn hr sep sub hv D).trans (add_le_add_right ?_ _)
  simpa only [pool_card,Nat.cast_pow] using budget

theorem lists_of_budget {μ : Law (ball S r)} (hn : 4 ≤ n) (hr : 0 ≤ r)
    (sep : Separated S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (hH : 0 < H) (hs : 0 ≤ s)
    (budget : ((ball S (4*r)).card:ℝ)^m * (n:ℝ)^2 ≤ H^(m+1))
    (price : floorLoss n + 1 < (n:ℝ)*((s/2)^(m+1) - (n:ℝ)*(8*w/n)^(m+1))) :
    AvoidLists (ball S r) H w s := by
  intro J sub big D size
  have hj : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (hH.trans_le big))
  exact le_of_not_gt (fun hi => price.not_ge
    ((expected hn hj (spread_of_mix mix hn) size hs hi.le (m+1)).trans
      (expected_upper (by omega) hr sep sub hj μ
        (budget.trans (pow_le_pow_left₀ hH.le big _)) D)))

end Tails
end Babai.Alt
end

noncomputable section -- Babai.SamplingPrice
/-! Explicit separation and error exponents. Write d for the number of
tests, so ξd = 1/1000, and take ρd at least 16. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

variable {D : Fin n → Finset (Fin n)} {x z : Fin n}

variable {S : Finset (A n)} {V Y Z : ArrayG n (m+1)}

lemma success_price (hn : 1 ≤ n) (hs : ξ*d = 1/1000) (room : 2 ≤ (n:ℝ)^ξ) :
    (n:ℝ)^(499/500:ℝ) ≤ (n:ℝ)*(listLoss n ξ/2)^d := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have e : (n:ℝ)^(-2*ξ) ≤ listLoss n ξ/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    refine (mul_le_mul_of_nonneg_left room (by positivity)).trans_eq ?_
    rw [← rpow_add p,show -2*ξ+ξ = -ξ by ring]
    rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) e d) p.le)
  rw [← rpow_mul_natCast p.le,mul_assoc (-2),hs]
  conv_rhs => lhs;rw [← rpow_one (n:ℝ)]
  rw [← rpow_add p,show (1:ℝ)+-2*(1/1000) = 499/500 by norm_num]

lemma collision_price (hn : 1 ≤ n) (hr : 16 ≤ ρ*d) (room : 8 ≤ (n:ℝ)^(ρ/8)) :
    (n:ℝ)*((n:ℝ)*(8*(listAtom n ρ)⁻¹/n)^d) ≤ 1 := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have e : 8*(listAtom n ρ)⁻¹/n ≤ (n:ℝ)^(-(ρ/8)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right room
      (show 0 ≤ (listAtom n ρ)⁻¹ by unfold listAtom;positivity)) p.le).trans_eq ?_
    rw [listAtom,← rpow_neg p.le,← rpow_add p]
    apply (div_eq_iff p.ne').mpr
    conv_rhs => rhs;rw [← rpow_one (n:ℝ)]
    rw [← rpow_add p]
    congr 1
    ring
  have w : 0 ≤ 8*(listAtom n ρ)⁻¹/n := by unfold listAtom;positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ w e d) p.le) p.le).trans ?_
  rw [← mul_assoc,← sq,← rpow_mul_natCast p.le,← rpow_natCast,← rpow_add p]
  apply rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn)
  push_cast
  linarith only [hr]

lemma lists_price (hn : 1 ≤ n) (hs : ξ*d = 1/1000) (hr : 16 ≤ ρ*d)
    (u : 2 ≤ (n:ℝ)^ξ) (w : 8 ≤ (n:ℝ)^(ρ/8)) (v : 4 ≤ (n:ℝ)^(3/1000:ℝ)) :
    floorLoss n + 1 < (n:ℝ)*((listLoss n ξ/2)^d - (n:ℝ)*(8*(listAtom n ρ)⁻¹/n)^d) := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have large : 4*floorLoss n ≤ (n:ℝ)^(499/500:ℝ) := by
    unfold floorLoss
    refine (mul_le_mul_of_nonneg_right v (by positivity)).trans_eq ?_
    rw [← rpow_add p]
    congr 1
    norm_num
  have nn : 1 ≤ floorLoss n := one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)
  rw [mul_sub]
  linarith only [large,nn,success_price hn hs u,collision_price hn hr w]

end Tails
end Babai.Alt
end

noncomputable section -- Babai.TailVolume
/-! Volume prices for the record cells and for the heavy terminal fibres. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

variable {D : Fin n → Finset (Fin n)} {x z : Fin n}

variable {S : Finset (A n)} {V Y Z : ArrayG n (m+1)}

def cutoff (θ E : ℝ) := exp ((1-4*θ)*E)

lemma budget_log {E D L : ℝ} (h : 0 ≤ E) (ht : 0 ≤ θ) (hm : θ*(m+1:ℝ) ≤ 1/1000)
    (l : L ≤ θ*E) (g : D ≤ (1+θ)*E) :
    (m:ℝ)*D + 2*L ≤ (m+1:ℝ)*((1-4*θ)*E) := by
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (mul_nonneg ht h),mul_le_mul_of_nonneg_right hm h,
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) m),l]

lemma record_budget (hn : 1 ≤ n) (ht : 0 ≤ θ) (hm : θ*(m+1:ℝ) ≤ 1/1000)
    (l : log (n:ℝ) ≤ θ*volume S r)
    (g : volume S (4*r) ≤ (1+θ)*volume S r) :
    ((ball S (4*r)).card:ℝ)^m * (n:ℝ)^2 ≤ cutoff θ (volume S r) ^ (m+1) := by
  have c : 0 < ((ball S (4*r)).card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,one_ball _ _⟩)
  unfold cutoff
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp]
  push_cast
  exact budget_log (volume_nonneg _ _) ht hm l g

lemma terminal_cost {E : ℝ} (hn : 1 ≤ n) (hE : 0 ≤ E) (ht : 0 ≤ θ)
    (hr : 0 ≤ ρ) (hsize : (h:ℝ)*log n ≤ θ*E) (big : exp ((1-θ)*E) ≤ (J.card:ℝ)) :
    cutoff θ E ≤ (J.card:ℝ)*threshold n h ρ := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have nl : 0 ≤ log (n:ℝ) := log_nonneg (Nat.one_le_cast.mpr hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right big (threshold_nn _ _ _))
  rw [threshold,rpow_def_of_pos hp,← exp_add,cutoff,exp_le_exp]
  linarith only [hsize,mul_nonneg ht hE,
    mul_nonneg hr (mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) nl)]

lemma power_room (hn : 1 ≤ n) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1/1000)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (room : 4 ≤ (n:ℝ)^(ξ*ρ/2)) :
    2 ≤ (n:ℝ)^ξ ∧ 8 ≤ (n:ℝ)^(ρ/8) ∧ 4 ≤ (n:ℝ)^(3/1000:ℝ) := by
  have h : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have y := mul_le_of_le_one_right hx hr'
  have u : 4 ≤ (n:ℝ)^ξ := room.trans (rpow_le_rpow_of_exponent_le h (by linarith))
  refine ⟨le_trans (by norm_num) u,?_,u.trans (rpow_le_rpow_of_exponent_le h (by linarith))⟩
  have v := pow_le_pow_left₀ (by norm_num) room 2
  rw [← rpow_mul_natCast (zero_le_one.trans h),Nat.cast_ofNat] at v
  exact le_trans (by norm_num) (v.trans (rpow_le_rpow_of_exponent_le h
    (by linarith only [hr,mul_le_mul_of_nonneg_right hx' hr])))

end Tails
end Babai.Alt
end

noncomputable section -- Babai.TailTheorem
/-! Transition tails for every sufficiently large subset of a slowly
growing separated ball. Test counts and exponents are explicit. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

variable {D : Fin n → Finset (Fin n)} {x z : Fin n}

variable {S : Finset (A n)} {V Y Z : ArrayG n (m+1)}

def attempts (ρ : ℝ) := ⌈16/ρ⌉₊ + 1
def saving (ρ : ℝ) := (1/1000:ℝ) / attempts ρ
def tailRate (ρ : ℝ) := exponent (saving ρ) ρ

lemma saving_eq (ρ : ℝ) : saving ρ * attempts ρ = 1/1000 := by
  rw [saving,div_mul_cancel₀ _ (by unfold attempts;positivity)]

lemma saving_pos (ρ : ℝ) : 0 < saving ρ := by unfold saving attempts;positivity

lemma saving_le (ρ : ℝ) : saving ρ ≤ 1/1000 :=
  (le_mul_of_one_le_right (saving_pos ρ).le (Nat.one_le_cast.mpr (by
    unfold attempts;omega))).trans_eq (saving_eq _)

lemma rate_pos (hr : 0 < ρ) : 0 < tailRate ρ := by
  rw [tailRate,exponent]
  exact div_pos (mul_pos (saving_pos _) hr) (by norm_num)

lemma many_tests (hr : 0 < ρ) : 16 ≤ ρ*attempts ρ := by
  rw [mul_comm]
  apply (div_le_iff₀ hr).mp
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

lemma list_decay {μ : Law (ball S r)}
    (hn : 4 ≤ n) (hR : 0 ≤ r)
    (sep : Separated S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (room : 4 ≤ (n:ℝ)^(saving ρ*ρ/2))
    (ht : 0 ≤ θ) (ht' : θ ≤ saving ρ)
    (l : log (n:ℝ) ≤ θ*volume S r) (g : volume S (4*r) ≤ (1+θ)*volume S r) :
    AvoidLists (ball S r) (cutoff θ (volume S r)) (listAtom n ρ)⁻¹ (listLoss n (saving ρ)) := by
  have h1 : 1 ≤ n := by omega
  obtain ⟨u,v,w⟩ := power_room h1 (saving_pos _).le (saving_le _) hr.le hr' room
  have m := (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) (attempts ρ))).trans_eq
    (saving_eq ρ)
  rw [attempts,Nat.cast_add,Nat.cast_one] at m
  exact lists_of_budget hn hR sep mix (exp_pos _) (by unfold listLoss;positivity)
    (record_budget h1 ht m l g) (lists_price h1 (saving_eq ρ) (many_tests hr) u v w)

theorem separated_tail {μ : Law (ball S r)}
    (hn : 4 ≤ n) (hR : 0 ≤ r)
    (sep : Separated S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (room : 4 ≤ (n:ℝ)^(saving ρ*ρ/2))
    (ht : 0 ≤ θ) (ht' : θ ≤ saving ρ) (g : volume S (4*r) ≤ (1+θ)*volume S r)
    (ph : 1 ≤ h) (hh : 2*h ≤ n) (l : (h:ℝ)*log n ≤ θ*volume S r)
    (sub : J ⊆ ball S r) (hj : J.Nonempty) (big : exp ((1-θ)*volume S r) ≤ J.card) :
    (Law.uniform hj).Tail (Tuples n h) (threshold n h ρ) (decay n h (tailRate ρ)) := by
  have h1 : 1 ≤ n := by omega
  have nl := log_nonneg (show 1 ≤ (n:ℝ) from Nat.one_le_cast.mpr h1)
  have sz := (le_mul_of_one_le_left nl (Nat.one_le_cast.mpr ph)).trans l
  have dec := list_decay hn hR sep mix hr hr' room ht ht' sz g
  exact dec.tail h1 hr.le (saving_pos _).le room hh sub hj (exp_pos _)
    (terminal_cost h1 (volume_nonneg _ _) ht hr.le l big)

end Tails
end Babai.Alt
end
