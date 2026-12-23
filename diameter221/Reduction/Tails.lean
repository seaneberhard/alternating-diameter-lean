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
