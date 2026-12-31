import Formation.Step15
import GroupDiameter.WholeGroup
import Improved.Exit
import Mathlib.Analysis.Complex.ExponentialBounds
import Quantitative.Broad
import Quantitative.Surface
import Subset.Step08

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Improved/Recovery.lean -/
/-!
# Decoding on a sparse set of positions

Two distinct inputs with the same record are read correctly at the same
position only when the two left or two right words agree at that position.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {S : Finset (A n)} {r : ℝ}
variable {B U : Finset (A n)} {μ : Babai.Law B} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

open Classical

lemma common {P Q : Fin n → Prop} (h : Tight S (12*r))
    (hr : 0 ≤ r) (ha : a ∈ ball S (6*r)) (hb : b ∈ ball S (6*r))
    (hne : a ≠ b) (hf : ∀ x, P x → Q x → a.val x = b.val x) :
    ∑ i, bit (P i ∧ Q i) ≤ (n:ℝ)^(804/1000:ℝ) := by
  have hl : b⁻¹*a ∈ ball S (12*r) := by
    rw [show 12*r = 6*r+6*r by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv hb) ha
  rw [bit_sum]
  refine le_trans ?_ (h _ hl (fun e => hne (inv_mul_eq_one.mp e).symm)).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨p,q⟩ := (mem_filter.mp hx).2
  exact mem_fixed.mpr (b.val.symm_apply_eq.mpr (hf x p q))

theorem recover {a' b' u' : A n} (hiso : Tight S (12*r)) (hr : 0 ≤ r)
    (hc : U ⊆ ball S (6*r)) (ha : a ∈ U) (hb : b ∈ U) (ha' : a' ∈ U) (hb' : b' ∈ U)
    (he : word a b u W V = word a' b' u' W V)
    (dif : (a,b,u) ≠ (a',b',u')) :
    ∑ x, bit (Readable U w m t q a b u (W,V) x ∧ Readable U w m t q a' b' u' (W,V) x)
      ≤ (n:ℝ)^(804/1000:ℝ) := by
  by_cases eb : b = b'
  · subst b'
    have ea : a ≠ a' := by
      intro e
      subst a'
      have eu : u = u' := mul_left_cancel (mul_right_cancel (mul_left_cancel he))
      exact dif (by rw [eu])
    exact common hiso hr (hc ha) (hc ha') ea (fun _ p p' => p.left_eq p' ha' he)
  exact common hiso hr (hc hb) (hc hb') eb (fun _ p p' => p.right_eq p' hb' he)

theorem Draw.compact {F : Finset (A n)}
    (h : Draw μ m t q) {N : ℕ} (f : Palette w N m) (hB : B ⊆ ball S r) (hiso : Tight S (12*r)) (hr : 0 ≤ r)
    (hU : U ⊆ ball S (6*r)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (3*r)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (hs : n ≤ 100000000*(goodLetters w t).card) :
    U.card * (U.card * F.card) ≤ n^2*(ball S (18*r)).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) x p := Readable U w (lightCap n m t) t q d.1 d.2.1 d.2.2 p x
  rw [← card_product,← card_product]
  refine list_code (μ:=μ.independent μ) h.trial.room X _ (goodLetters w t) hs E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx x hx'
    simp only [X,mem_product] at hx
    simp only [goodLetters,mem_sdiff,shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx'
    exact h.decode f hc hx.1 hx.2.1 (hf u hx.2.2) hh hx'
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact word_length hr (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact recover hiso hr hU hx.1 hx.2.1 hy.1 hy.2.1

end Diameter250.Code
end
end

section
/- Improved/ShortPrices.lean -/
/-!
# Bounds on images with a root-count factor

Two root factors pay for passage between orbit sizes and for recovering
a word in a fibre. An additional factor covers the list of possible
records in the decoding step.
-/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Code
variable {n N a k : ℕ} {w : A n} {S : Finset (A n)} {r : ℝ}
    {X : Type*} [MulAction (A n) X]

def Priced (S : Finset (A n)) (w : A n) (r : ℝ) : Prop :=
  (commuters S (6*r) w).card * (ball S r).card ≤
    2 * (rootFactor n)^2 * (ball S (18*r)).card

namespace Prepared
variable (pr : Prepared S r w N)
include pr

theorem image_multiplicity (x : X) {D : Finset X} (ha : 0 < a) (ha' : a ≤ N)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, (w^a) • y = y) :
    (ball S r).card * D.card ≤
      (commuters S (6*r) w).card * rootFactor n * (ball S (8*r)).card := by
  let c := w^a
  have hr := pr.pos
  have hc : c ∈ ball S r := pr.powers _ ha ha'
  classical
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  let P := (ball S r) ×ˢ D
  let t (p : A n × X) := σ (p.1 • x)
  let W (p : A n × X) := σ p.2 * ((t p)⁻¹ * p.1)
  let H (p : A n × X) := (W p)⁻¹ * c * W p
  let F (p : A n × X) := t p * H p
  have len (p) (hp : p ∈ P) : W p ∈ ball S (3*r) := by
    rw [show 3*r = r+(r+r) by ring]
    exact mem_ball_mul hr (by positivity) (hσ _) <|
      mem_ball_mul hr hr (mem_ball_inv (hσ _)) (Finset.mem_product.mp hp).1
  have et (p) (hp : p ∈ P) : t p • x = p.1 • x :=
    es _ (mem_reachable.mpr ⟨_,(Finset.mem_product.mp hp).1,rfl⟩)
  have ew (p) (hp : p ∈ P) : W p • x = p.2 := by
    simp only [W,mul_smul,← et p hp,inv_smul_smul]
    exact es _ (hD (Finset.mem_product.mp hp).2)
  have ef (p) (hp : p ∈ P) : F p • x = p.1 • x := by
    simp only [F,H,c,mul_smul,ew p hp,hfix _ (Finset.mem_product.mp hp).2]
    rw [← ew p hp,inv_smul_smul,et _ hp]
  have same {p q : A n × X} (hp : p ∈ P) (hq : q ∈ P) (e : F p = F q) : t p = t q :=
    congrArg σ <| (ef p hp).symm.trans <| (congrArg (fun a : A n => a • x) e).trans (ef q hq)
  have hf (p) (hp : p ∈ P) : F p ∈ ball S (8*r) := by
    rw [show 8*r = r + (3*r + r + 3*r) by ring]
    exact mem_ball_mul hr (by positivity) (hσ _) <| mem_ball_mul (by positivity)
      (by positivity) (mem_ball_mul (by positivity) hr (mem_ball_inv (len p hp)) hc) (len p hp)
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (s:=P) (f:=F) hf _ ?_
  intro z _
  let U := P.filter fun p => F p = z
  change U.card ≤ _
  refine pr.fibre W ha ha' (fun p hp => len _ (Finset.mem_filter.mp hp).1) ?_ ?_
  · intro a ha b hb he
    obtain ⟨ha,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,eb⟩ := Finset.mem_filter.mp hb
    have he' : a.2 = b.2 := by rw [← ew _ ha,← ew _ hb,he]
    refine Prod.ext ?_ he'
    unfold W at he
    rw [he',same ha hb (ea.trans eb.symm)] at he
    exact mul_left_cancel (mul_left_cancel he)
  intro i hi j hj
  obtain ⟨hi,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,ej⟩ := Finset.mem_filter.mp hj
  have e := ei.trans ej.symm
  unfold F at e
  rw [same hi hj (ei.trans ej.symm)] at e
  exact mul_left_cancel e

theorem count (x : X) {D : Finset X} (h : Priced S w r)
    (ha : 0 < a) (ha' : a ≤ N)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, (w^a) • y = y) :
    (D.card:ℝ) ≤ 2 * (rootFactor n:ℝ)^3 * exp (2*(volume S (18*r) - volume S r)) := by
  have hr := pr.pos
  have h8 : (ball S (8*r)).card ≤ (ball S (18*r)).card :=
    Finset.card_le_card (ball_mono <| by linarith)
  have hb := (pr.image_multiplicity x ha ha' hD hfix).trans (Nat.mul_le_mul_left _ h8)
  have hs : D.card * (ball S r).card^2 ≤ 2 * (rootFactor n)^3 * (ball S (18*r)).card^2 := by
    calc
      _ = (ball S r).card * D.card * (ball S r).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
      _ = (commuters S (6*r) w).card * (ball S r).card * (rootFactor n * (ball S (18*r)).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  unfold volume
  rw [mul_sub,Real.exp_sub,two_mul (log _),two_mul (log _),Real.exp_add,Real.exp_add,
    ← sq,← sq,Real.exp_log (card_pos _ _),
    Real.exp_log (card_pos _ _),← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (card_pos _ _))]
  exact_mod_cast hs
  
theorem tuples (h : Priced S w r) (ha : 0 < a) (ha' : a ≤ N)
    (hk : 1 ≤ k) (hlev : Level S r k) :
    ((fixed (w^a)).card.descFactorial k:ℝ) ≤ 2 * (rootFactor n:ℝ)^3 *
      exp (2*(volume S (18*r) - volume S r)) := by
  let D := Finset.univ.map (inLabels k (fixed (w^a)))
  have hc : D.card = (fixed (w^a)).card.descFactorial k := by
    simp only [D,Finset.card_map,Finset.card_univ,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_coe]
  rw [← hc]
  have hl := hlev.1
  let x : Tuples n k := Fin.castLEEmb (by omega)
  refine pr.count x h ha ha' (fun y _ => mem_reachable.mpr (hlev.transport hk x y)) ?_
  intro y hy
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
  exact Function.Embedding.ext fun i => mem_fixed.mp (z i).property


end Prepared
end Diameter250.Code
end
end

section
/- Improved/PriceLogs.lean -/
/-!
# Absorbing the loss for short roots

At every level used by the iteration, even the first one, the
logarithm of the loss is small compared to the volume increase.
-/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Code
variable {n N k a : ℕ} {w : A n} {S : Finset (A n)} {r : ℝ}

lemma start_pos (hn : Room n) (hk : start n ≤ k) : 1 ≤ k := by
  have h : (1:ℝ) ≤ (k:ℝ) := (one_le_pow₀ (by linarith only [hn.long] :
    1 ≤ log (n:ℝ))).trans ((start_sq _).trans (Nat.cast_le.mpr hk))
  exact_mod_cast h

lemma root_error (hn : Room n) (hk : start n ≤ k) :
    3 * log (rootFactor n:ℝ) ≤ k * log (n:ℝ)/1000 := by
  have l := hn.plus
  have b : (⌈6*log (n:ℝ)⌉₊:ℝ) ≤ 7*log (n:ℝ) := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log (n:ℝ)),hn.long]
  unfold rootFactor
  push_cast
  rw [log_pow,log_pow]
  push_cast
  have d := (start_sq n).trans (Nat.cast_le.mpr hk)
  nlinarith only [mul_le_mul_of_nonneg_right b l.le,
    mul_le_mul_of_nonneg_left (show 42000 ≤ log (n:ℝ) by linarith only [hn.long])
      (Nat.cast_nonneg (α:=ℝ) k),d]

lemma large_size {m : ℕ} {a : ℝ} (hn : Room n)
    (hk : start n ≤ k) (hkn : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ))
    (hm : √(n:ℝ) ≤ (m:ℝ)) (h : (m.descFactorial k:ℝ) ≤ 2 * (rootFactor n:ℝ)^3 * exp (2*a)) :
    k * log (n:ℝ) / 5 ≤ a := by
  have hn' := hn.pos
  have hn0 : 0 < (n:ℝ) := by positivity
  have h2 : 2 ≤ (n:ℝ)^(1/4:ℝ) := by
    rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hn0]
    linarith only [hn.long,log_two_le]
  have hm' : 2 * k ≤ √(n:ℝ) := by
    rw [Real.sqrt_eq_rpow,show (1/2:ℝ) = 1/4 + 1/4 by norm_num,Real.rpow_add hn0]
    exact mul_le_mul h2 hkn (by positivity) (by positivity)
  have he : (m:ℝ) ≤ ((m+1-k:ℕ):ℝ) + k := by exact_mod_cast (by omega : m ≤ m+1-k+k)
  have hm0 : √(n:ℝ)/2 ≤ ((m+1-k:ℕ):ℝ) := by linarith
  have hd : (√(n:ℝ)/2)^k ≤ (m.descFactorial k:ℝ) :=
    (pow_le_pow_left₀ (by positivity) hm0 _).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial m k)
  have rp : 0 < (rootFactor n:ℝ) := by unfold rootFactor; push_cast; positivity
  have hb := Real.log_le_log (by positivity) (hd.trans h)
  rw [Real.log_pow,Real.log_div (by positivity) (by norm_num),Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_exp] at hb
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast start_pos hn hk
  push_cast at hb
  nlinarith only [hb,root_error hn hk,hk1,log_two_le,
    mul_le_mul_of_nonneg_right (by linarith only [hn.long] : 100 ≤ log (n:ℝ)) (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) k)]


theorem Prepared.increase (pr : Prepared S r w N) (h : Priced S w r)
    (ha : 0 < a) (ha' : a ≤ N) (hm : √(n:ℝ) ≤ ((fixed (w^a)).card:ℝ))
    (hk : start n ≤ k) (hkn : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) (lev : Level S r k) :
    volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r) := by
  have h := large_size pr.room hk hkn hm (pr.tuples h ha ha' (start_pos pr.room hk) lev)
  linarith only [h]

theorem Prepared.images {t : ℕ} {D : Finset (Fin n)} (pr : Prepared S r w N) (h : Priced S w r)
    (ha : 0 < a) (ha' : a ≤ N) (sub : D ⊆ fixed (w^a)) (hk : start n ≤ k)
    (inc : volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r)) (T : Fin t → Fin n) :
    ((listImages S r T D).card:ℝ) ≤
       2*exp (201/100*(volume S (18*r) - volume S r)) := by
  apply (pr.count T h ha ha' (D:=listImages S r T D)
    (Finset.filter_subset _ _) (fun y hy => ?_)).trans
  · have hr := pr.pos
    have h0 := pr.room.pos
    have rp : 0 < (rootFactor n:ℝ) := by unfold rootFactor; push_cast; positivity
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_exp,log_exp]
    push_cast
    linarith only [root_error pr.room hk,inc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) pr.room.plus.le]
  exact funext fun i => mem_fixed.mp (sub ((Finset.mem_filter.mp hy).2 i))

end Diameter250.Code
end
end

section
/- Improved/Standard.lean -/
/-!
# Two elementary estimates for the last tuple levels

Only the prefactor for bounded degrees depends on the unspecified absolute
constant in the whole-group theorem.  The exponent is numerical.
-/
noncomputable section
open Real Filter GroupDiameter Vtlean.NonVN Babai.Alt
namespace Diameter250
variable {n t : ℕ} {a p C : ℝ}

lemma log_decimal (k : ℕ) {x : ℝ} (hx : 0 < x) :
    log (x * (10:ℝ)^k) ≤ (x-1) + k * (2303/1000:ℝ) := by
  have ten : log 10 ≤ 2303/1000 := by
    rw [show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]
  rw [log_mul hx.ne' (by positivity),log_pow]
  exact add_le_add (log_le_sub_one_of_pos hx) (mul_le_mul_of_nonneg_left ten (Nat.cast_nonneg _))

end Diameter250
end
end

section
/- Improved/Quick.lean -/
/-!
# An inexpensive reduction to a 3-cycle

The 9/10 decrease in support was chosen to handle every support size,
including very small ones. Above 100, the very same calculation gives
81/100. We only use the older estimate for the last bounded range.
-/
noncomputable section
open Real Vtlean.NonVN Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Local
variable {n : ℕ} {S : Finset (A n)} {r s : ℝ} {w : A n} {x y z : Fin n}

lemma margin {N m P : ℝ} (hn : 10000 ≤ N) (hm : 100 ≤ m) (hs : 4*m ≤ N) (hp : 0 < P) :
    m * (m * ((1+1/100) * ((N-2)*P)⁻¹)) <
      (27/100*m-1) * ((1-1/100) * P⁻¹) := by
  have haux : 101*m^2 < (27/100*m-1) * (99*(N-2)) := by
    have ha : 26/100*m ≤ 27/100*m-1 := by linarith
    have hb : 395*m ≤ 99*(N-2) := by linarith
    nlinarith only [mul_le_mul ha hb (by linarith) (by linarith),sq_pos_of_pos (by linarith : 0 < m)]
  have h' : 0 < N-2 := by linarith
  field_simp
  linarith only [haux]

lemma match_two {F : Finset (Fin n)} (hn : 10000 ≤ n) (hm : 100 ≤ F.card)
    (hs : 4*F.card ≤ n) (hl : Level S r 3)
    (hx : x ∈ F) (hz : z ∉ F) (hxy : x ≠ y) :
    ∃ u ∈ ball S r, u.val x = x ∧ u.val y = z ∧
      extra ((F.erase x).erase y) (F.erase x) x y z u < 27/100*F.card-1 := by
  let U := F.erase x
  let T := U.erase y
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hT : ∀ t ∈ T, x ≠ t ∧ y ≠ t := by
    intro t ht
    have h := Finset.mem_erase.mp ht
    exact ⟨(Finset.mem_erase.mp h.2).1.symm,h.1.symm⟩
  have hU : ∀ t ∈ U, x ≠ t ∧ z ≠ t := by
    intro t ht
    have h := Finset.mem_erase.mp ht
    exact ⟨h.1.symm,fun e => hz (e.symm ▸ h.2)⟩
  obtain ⟨hk,μ,hμ⟩ := hl
  have h3 := hμ.weaken (precision_small (by omega) (by decide))
  have h2 := marginal h3 hk (by decide : 2 ≤ 3)
  have hp := pair_lower h2 hxy hxz
  have hu := extra_bound h3 hxy hxz hT hU
  have htu : (U.card:ℝ) ≤ F.card := Nat.cast_le.mpr
    (Finset.card_le_card (Finset.erase_subset _ _))
  have htt : (T.card:ℝ) ≤ F.card :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) htu
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (100:ℝ) ≤ F.card := by exact_mod_cast hm
  have hs' : 4*(F.card:ℝ) ≤ n := by exact_mod_cast hs
  have hc : (0:ℝ) < n.descFactorial 2 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have he : (n.descFactorial 3:ℝ) = ((n:ℝ)-2)*n.descFactorial 2 := by
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
  have hlt : μ.mean (extra T U x y z) < (27/100*F.card-1)*μ.mean (event₂ x y x z) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hp (by linarith))
    apply lt_of_le_of_lt hu
    rw [he]
    have hpos : 0 < (n:ℝ)-2 := by linarith
    exact lt_of_le_of_lt (mul_le_mul htt (mul_le_mul_of_nonneg_right htu (by positivity))
      (by positivity) (by positivity)) (margin hn' hm' hs' hc)
  by_contra! bad
  apply hlt.not_ge
  rw [←smul_eq_mul,←map_smul]
  apply μ.mono
  intro g hg
  rw [Pi.smul_apply,smul_eq_mul,event₂]
  split
  · rename_i h
    rw [mul_one]
    exact bad g hg h.1 h.2
  · rw [mul_zero]
    exact extra_nonneg _ _ _

theorem tiny_overlap (hn : 10000 ≤ n) (hm : 100 ≤ (moved w).card)
    (hs : 4*(moved w).card ≤ n) (hl : Level S r 3) :
    ∃ u ∈ ball S r, w*(u*w*u⁻¹) ≠ u*w*u⁻¹*w ∧
      100*(moved w ∩ moved (u*w*u⁻¹)).card < 27*(moved w).card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (moved w).card by omega)
  obtain ⟨z,hz⟩ : ∃ z, z ∉ moved w := by
    by_contra! h
    have hu := Finset.card_le_card (show Finset.univ ⊆ moved w from fun z _ => h z)
    rw [Finset.card_univ,Fintype.card_fin] at hu
    omega
  obtain ⟨u,hu,hx',hy',he⟩ := match_two hn hm hs hl hx hz (mem_support.mp hx).symm
  refine ⟨u,hu,noncommuting_conjugate hx hz hx' hy',?_⟩
  rw [moved_conj]
  have hcount := overlap_count hz hx' hy'
  have hlt : 100*((moved w ∩ (moved w).map u.val.toEmbedding).card:ℝ) <
      27*((moved w).card:ℝ) := by linarith only [hcount,he]
  exact_mod_cast hlt


lemma tiny_word (hn : 10000 ≤ n) (hm : 100 ≤ (moved w).card)
    (hs : 4*(moved w).card ≤ n) (hl : Level S s 3)
    (hr : 0 ≤ r) (hs0 : 0 ≤ s) (hw : w ∈ ball S r) :
    ∃ v ∈ ball S (4*(r+s)), v ≠ 1 ∧ 100*(moved v).card < 81*(moved w).card := by
  obtain ⟨u,hu,hne,hcount⟩ := tiny_overlap hn hm hs hl
  let a := u*w*u⁻¹
  have ha := conjugate_length hr hs0 hw hu
  have hsw := switch_length hr (by positivity : 0 ≤ r+2*s) hw ha
  rw [show 2*r+2*(r+2*s) = 4*(r+s) by ring] at hsw
  refine ⟨switch w a,hsw,switch_nontrivial hne,?_⟩
  linarith only [switch_support w a,hcount]

lemma tiny_price {m m' : ℕ} (hm : 100*m' < 81*m) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (m':ℝ)^7*(4*(r+s)+2*s) ≤ (m:ℝ)^7*(r+2*s) := by
  have hm' : 100*(m':ℝ) < 81*(m:ℝ) := by exact_mod_cast hm
  have hp : (m':ℝ) ≤ (81/100:ℝ)*m := by linarith
  have h7 : 4*(m':ℝ)^7 ≤ (m:ℝ)^7 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m') hp 7
    rw [mul_pow] at h
    linarith only [h, show (0:ℝ) ≤ (m:ℝ)^7 by positivity]
  calc
    _ ≤ (m':ℝ)^7*(4*(r+2*s)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4*(m':ℝ)^7*(r+2*s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 (by positivity)

theorem fast_cycle (hn : 10000 ≤ n) (hl : Level S s 3) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1) (hsmall : 4*(moved w).card ≤ n) :
    ∃ v ∈ ball S (100^9*((moved w).card ^ 7 * (r+2*s))), (moved v).card = 3 := by
  induction w using WellFounded.induction (measure (fun v : A n => (moved v).card)).wf
      generalizing r with
  | h w ih =>
    rcases le_total (moved w).card 100 with done | hm
    · obtain ⟨v,hv,h3⟩ := cycle_of_small hn hl hs hr hw hne hsmall
      refine ⟨v,ball_mono ?_ hv,h3⟩
      rw [show (16:ℕ)=9+7 by decide,pow_add,mul_assoc]
      have e : ((moved w).card:ℝ) ≤ 100 := by exact_mod_cast done
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 9) (by positivity)
    obtain ⟨u,hu,hu',hc⟩ := tiny_word hn hm hsmall hl hr hs hw
    have hlt : (moved u).card < (moved w).card := by omega
    obtain ⟨v,hv,hc'⟩ := ih u hlt (by positivity) hu hu' (by omega)
    exact ⟨v,ball_mono (mul_le_mul_of_nonneg_left (tiny_price hc hr hs) (by positivity)) hv,hc'⟩

end Diameter250.Local
end
end

section
/- Improved/Local.lean -/
/-!
# The small-support exit when a tuple law is already available

Reuse the current three-letter law for the conjugations. This avoids
restarting the mixing argument at a fixed level.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Nest
namespace Diameter250.Local
variable {n k t u : ℕ} {S : Finset (A n)} {w : A n}
    {r R a d p q : ℝ}

theorem small_nine (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (s : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^9*r := by
  have hn := hgnt.size
  have hr0 := zero_le_one.trans hr
  have hn5 : 5 ≤ n := by omega
  have five : 5 ≤ (n:ℝ) := by exact_mod_cast hn5
  have one : 1 ≤ (n:ℝ) := by linarith only [five]
  obtain ⟨v,hv,h3⟩ := fast_cycle hn law hr0 hr0 hw ne s
  apply (diameter_of_cycle hn5 hS (by positivity) hv h3).trans
  have a : ((moved w).card:ℝ)^7 ≤ (n:ℝ)^7 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (support_bound w)) 7
  have b : (n:ℝ)^3 ≤ (n:ℝ)^7*r :=
    (pow_le_pow_right₀ one (by decide)).trans (le_mul_of_one_le_right (by positivity) hr)
  have c : (3:ℝ)*100^9+2 ≤ n := by
    linarith only [Real.log_le_sub_one_of_pos hgnt.pos,hgnt.log]
  have w : 100^9*(((moved w).card:ℝ)^7*(r+2*r)) + 2*(n:ℝ)^3 ≤ (n:ℝ)^8*r := by
    linarith only [mul_le_mul_of_nonneg_right a hr0,b,
      mul_le_mul_of_nonneg_right c (show 0 ≤ (n:ℝ)^7*r by positivity)]
  exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) n)).trans_eq (by ring)

theorem small (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (s : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^10*r := by
  exact (small_nine hgnt hS hr law hw ne s).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hgnt.one.le (by decide)) (zero_le_one.trans hr))

lemma predictable_fixers (hgnt : Large n) (hr : 1 ≤ R) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (law : Level S R 3) (he : u*log (n:ℝ) < volume S R) (hD : ¬diam S ≤ (n:ℝ)^9*(2*R)) :
    ∃ h, Fixers S (2*R) u h := by
  have hn := hgnt.size
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by omega) (by linarith) e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        hD (small_nine hgnt hS (by linarith) (law.radius (by linarith)) hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

theorem cheap_nine (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hR : 1 ≤ R) (l : Level S R k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^9*(2*R) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*R))) (Tuples n t) := by
  have hr := zero_le_one.trans hR
  have hn := hgnt.size
  by_cases c : diam S ≤ (n:ℝ)^9*(2*R)
  · exact .inl c
  obtain ⟨h,e⟩ := predictable_fixers hgnt hR hS (l.restrict (by omega)) he c
  have a : Range n k (t-1) u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hr (by linarith) e l a le_rfl
  refine .inr (repair b (by positivity) small (by omega) (average_tiny hn (by omega) ?_))
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

theorem cheap_volume (hgnt : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hR : 1 ≤ R) (l : Level S R k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^10*(2*R) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*R))) (Tuples n t) := by
  rcases cheap_nine hgnt hS hR l hk ht small htu hu he ratio with fast | done
  · exact .inl (fast.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hgnt.one.le (by decide)) (by linarith)))
  exact .inr done

/-- The only geometric operation needed is the original fixing lemma.
In particular there is no upper cutoff at the initial tuple level. -/
theorem afford_level (hn : Room n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^d ≤ volume S r)
    (h : Scale n t a d) :
    diam S ≤ (n:ℝ)^(901/100:ℝ) * r ∨ Level S ((n:ℝ)^(101/100:ℝ) * r) t := by
  have hn0 := hn.size
  have hs := hn.start_low
  have ht := h.more
  have third := h.third
  have pos := zero_lt_one.trans_le hr
  rcases cheap_nine (t:=t) (u:=2*t) hn.toLarge gen hr lev (by omega) ht
    third (by omega) (by omega) (h.slack.trans_le high) (hn.ratio (by omega)) with fast | reach
  · left
    apply fast.trans
    have low : 2 ≤ (n:ℝ)^(1/100:ℝ) := by
      rw [rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    rw [show (901/100:ℝ) = (↑(9:ℕ):ℝ)+1/100 by norm_num,rpow_add hn.pos,rpow_natCast,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low pos.le) (by positivity)
  right
  have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  exact (law_of_transport (by omega) (by positivity) reach).radius
    (transport_price hn (by omega) pos.le h.upper)

/-- Uniform in the generating set, the radius, and the measure witnessing the level. -/
theorem afford_exit (hn : Room n) (ha : 1/10^11 ≤ a)
    (had : a + 2/10^12 ≤ d) (hd : d ≤ 1/1000)
    (endCost : EndCost n a p) (h10 : 901/100 ≤ q) (price : p + 101/100 ≤ q)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^d ≤ volume S r) :
    diam S ≤ (n:ℝ)^q * r := by
  obtain ⟨t,h⟩ := exists_scale hn ha had hd
  have pos := zero_le_one.trans hr
  rcases afford_level hn gen hr lev high h with fast | level
  · exact fast.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le h10) pos)
  apply (endCost gen (by positivity) h.threshold h.lower level).trans
  rw [← mul_assoc,← Real.rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le price) pos

end Diameter250.Local
end
end

section
/- Improved/Route.lean -/
/-!
# Charging double transitivity at its actual cost

Only mixing pairs in one subgroup and moving at most n^(1/1000)
letters are needed. The radii below keep both costs separate.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Local
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n k : ℕ} {S B : Finset (A n)} {r R s q : ℝ}
    {F : Finset (Fin n)} {g : A n} {x : Fin n}

lemma pair_cost (t : Room n) (H : Subgroup (A n)) : cost H ≤ (n:ℝ)^(301/100:ℝ) := by
  have p : (0:ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have h := log_le_log p (Nat.cast_le.mpr (Fintype.card_le_of_injective _ H.subtype_injective))
  have a : cost H ≤ mixRadius (A n) ((n:ℝ)^2) (repetitions n 1) := by
    unfold Blocks.cost mixRadius
    gcongr
  have cap : (↑(1:ℕ):ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := by
    rw [Nat.cast_one]
    exact one_le_rpow t.one.le (by norm_num)
  have upper := transport_price t le_rfl (sq_nonneg (n:ℝ)) cap
  have nn := log_nonneg (Nat.one_le_cast (α:=ℝ) |>.mpr
    (Fintype.card_pos (α:=A n)))
  apply a.trans
  apply le_trans _ (upper.trans ?_)
  · unfold mixRadius
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    rw [Nat.cast_one]
    linarith only [sq_nonneg (n:ℝ)]
  rw [←Real.rpow_natCast (n:ℝ) 2,←rpow_add t.pos]
  exact rpow_le_rpow_of_exponent_le t.one.le (by norm_num)

lemma subball_near (hn : Room n) (hs : 0 ≤ s) (b : B ⊆ ball S s) :
    subball B ⊆ ball S ((n:ℝ)^(301/100:ℝ)*s) := by
  intro g hg
  obtain ⟨w,hw,rfl⟩ := (mem_markImage _ _).mp hg
  rw [mul_comm]
  exact ball_mono (mul_le_mul_of_nonneg_left (pair_cost hn _) hs)
    (Vtlean.NonVN.transport (gen B).subtype hs (cost_nonneg _)
      (fun _ h => b (mem_filter.mp h).2) hw)

lemma quick_phase (hn : Room n) (u : WideBase S s q B F g x) (t : Size n q) (hs : 0 ≤ s) :
    WidePhase S ((n:ℝ)^(301/100:ℝ)*s) q (orb (gen B) x) F := by
  obtain ⟨μ,k⟩ := double_kernel t u.trans u.dense
  refine ⟨u.dense,_,μ,g,k,subball_near hn hs u.short,
    fun _ m _ hx => u.fixed.gen (subball_mem m) hx,?_,?_,?_,u.active,u.bound⟩
  · exact ball_mono (le_mul_of_one_le_left hs (one_le_rpow t.large.one.le (by norm_num))) (u.short u.member)
  · exact fun _ e => mem_fixed.mpr (u.fixed _ u.member _ e)
  exact fun _ e => stays (Subgroup.subset_closure u.member) e

lemma scale (t : Size n q) (hr : 0 ≤ r) (h : (k:ℝ) ≤ q) :
    let R := (n:ℝ)^(301/100:ℝ) * (q^240*r+4*r)
    q^240*r ≤ R ∧ r ≤ R ∧ (k:ℝ)^8*R ≤ (n:ℝ)^(33/10:ℝ)*r := by
  have a := t.large.one.le
  have qp := t.pos
  have b : r ≤ q^240*r := le_mul_of_one_le_left hr (one_le_pow₀ t.one)
  have c : q^240*r ≤ (n:ℝ)^(301/100:ℝ) * (q^240*r+4*r) :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow a (by norm_num)))
  refine ⟨c,b.trans c,?_⟩
  have d : q^240*r+4*r ≤ 5*q^240*r := by linarith only [b]
  have z : (5:ℝ) ≤ q := by linarith only [t.big]
  have e : (k:ℝ)^8 * 5 ≤ q^9 := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h 8) z (by norm_num) (pow_nonneg t.pos.le 8)
  have f : q^9 = (n:ℝ)^(9/1000:ℝ) := by
    rw [← t.total,←rpow_natCast q 1000,←rpow_mul t.pos.le,
      show (↑(1000:ℕ):ℝ) * (9/1000) = ↑(9:ℕ) by norm_num,rpow_natCast]
  have p := t.large.pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d
    (by positivity : 0 ≤ (n:ℝ)^(301/100:ℝ))) (pow_nonneg (Nat.cast_nonneg k) 8)).trans
  calc
    _ = (k:ℝ)^8 * 5 * ((n:ℝ)^(301/100:ℝ) * q^240) * r := by ring
    _ ≤ (n:ℝ)^(9/1000:ℝ) * ((n:ℝ)^(301/100:ℝ) * q^240) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (e.trans_eq f) (by positivity)) hr
    _ ≤ _ := by
      have i : q^240 = (n:ℝ)^(24/100:ℝ) := by
        rw [← t.total,←rpow_natCast q 1000,←rpow_mul t.pos.le,
          show (↑(1000:ℕ):ℝ) * (24/100) = ↑(240:ℕ) by norm_num,rpow_natCast]
      rw [i,←rpow_add p,←rpow_add p]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le a (by norm_num)) hr

theorem route (hn : Room n) (t : Size n q) (hr : 0 ≤ r) (level : Level S r (start n))
    (hg : g ∈ ball S (q^240*r))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(33/10:ℝ)*r) := by
  have qp := t.pos
  obtain ⟨B,F,h,x,d⟩ := wide_data t hr (by positivity) level hg lo hi
  have a := quick_phase hn d t (by positivity)
  obtain ⟨one,k,small,big⟩ := t.floor
  obtain ⟨p,u,l⟩ := scale t hr small
  have c := wide_start_phase t level u (ball_mono p hg) lo hi
  have e := wide_routing t a (by positivity) d.many le_rfl c (empty_subset _)
    (reserve_full t small) one small
  exact big.trans ((e.volume k).trans (volume_le (ball_mono l)))

end Diameter250.Local
end
end

section
/- Improved/FixedCost.lean -/
/-!
# Finishing the many-fixed-points case

The recursion that lowers the fixed count only runs while this count
is at least n^0.97. Retaining this lower bound in the potential suffices.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Local
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ} {S : Finset (A n)} {r s q : ℝ}

lemma quick_drive (t : Size n q) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (law : Level S r 3) {μ : Babai.Law (ball S r)} (u : Kernel μ univ q)
    {s : ℝ} (g : A n) (hg : g ∈ ball S s) (hs : r ≤ s) (hne : g ≠ 1)
    (lo : q^970 ≤ ((fixed g).card:ℝ)) (credit : ((fixed g).card:ℝ)^8*s ≤ (n:ℝ)^8*r) :
    diam S ≤ (n:ℝ)^11*r ∨ ∃ h ∈ ball S (q^240*r),
      q^970 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  have hp := t.pos
  have s0 : 0 ≤ s := by linarith
  have fp : 1 ≤ ((fixed g).card:ℝ) := (one_le_pow₀ t.one).trans lo
  have high : (q^970)^8 ≤ ((fixed g).card:ℝ)^8 := by
    exact pow_le_pow_left₀ (by positivity) lo 8
  have sc : s ≤ q^240*r := by
    have pp : 0 < (q^970)^8 := pow_pos (pow_pos t.pos 970) 8
    refine le_of_mul_le_mul_left ?_ pp
    refine ((mul_le_mul_of_nonneg_right high s0).trans credit).trans_eq ?_
    rw [←t.total,←pow_mul,←mul_assoc,←pow_mul,←pow_add]
  by_cases hi : 4*(moved g).card ≤ n
  · left
    apply (small t.large hS (hr.trans hs) (law.radius hs) hg hne hi).trans
    have bound : q^240 ≤ (n:ℝ) := by rw [←t.total];exact pow_le_pow_right₀ t.one (by decide)
    have nb := sc.trans (mul_le_mul_of_nonneg_right bound (by linarith : 0 ≤ r))
    exact (mul_le_mul_of_nonneg_left nb (by positivity : 0 ≤ (n:ℝ)^10)).trans_eq (by ring)
  by_cases done : ((fixed g).card:ℝ) ≤ q^990
  · exact Or.inr ⟨g,ball_mono sc hg,lo,done⟩
  obtain ⟨v,hv,a,b⟩ := falls t u (le_of_not_ge done) (lt_of_not_ge hi)
  have drop : (fixed (lowerWord g v)).card < (fixed g).card :=
    Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [b,fp])
  have nn : lowerWord g v ≠ 1 := by
    intro e
    rw [e,show fixed (1 : A n) = univ by ext;simp,card_univ,Fintype.card_fin] at drop
    have := fixed_count g
    omega
  have m : lowerWord g v ∈ ball S (4*s) :=
    ball_mono (by linarith : s+(s+2*r) ≤ 4*s) (mem_ball_mul s0
      (by linarith) (mem_ball_inv hg) (back_length (by linarith) s0 hv hg))
  exact quick_drive t hS hr law u _ m (by linarith) nn a
    ((shrink_cost (by positivity) (by positivity) b s0).trans credit)
termination_by (fixed g).card

theorem quick_middle (t : Size n q) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Tight S r) :
    diam S ≤ (n:ℝ)^11*r ∨ ∃ h ∈ ball S (q^240*r),
      q^804 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  have law := level.restrict (show 3 ≤ start n by have := t.large.start_low;omega)
  obtain ⟨k,μ,h⟩ := level
  unfold Tight at bad
  push Not at bad
  obtain ⟨g,hg,ne,lo⟩ := bad
  rw [t.tight] at lo
  have := t.large.start_low
  rcases le_or_gt ((fixed g).card:ℝ) (q^990) with small|high
  · exact .inr ⟨g,ball_mono (le_mul_of_one_le_left (zero_le_one.trans hr)
      (one_le_pow₀ t.one)) hg,lo,small⟩
  rcases quick_drive t hS hr law (t.exact_kernel h k (by omega)) _ hg le_rfl ne
      ((pow_le_pow_right₀ t.one (by decide : 970 ≤ 990)).trans high.le)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (by have := fixed_count g;omega)) _) (by linarith)) with
    d|⟨w,hw,a,b⟩
  · exact .inl d
  exact .inr ⟨w,hw,(pow_le_pow_right₀ t.one (by decide : 804 ≤ 970)).trans a,b⟩

theorem quick_volume (t : Room n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Tight S r) :
    diam S ≤ (n:ℝ)^11*r ∨ (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(33/10:ℝ)*r) := by
  obtain ⟨q,size⟩ := size_of_large t.toLarge
  rcases quick_middle size hS hr level bad with d|⟨g,hg,lo,hi⟩
  · exact Or.inl d
  exact Or.inr (route t size (by linarith) level hg lo hi)

end Diameter250.Local
end
end

section
/- Improved/Buffered.lean -/
/-!
# A local alternative to global mixing

At a small polynomial tuple level, transport can be turned into a law
at almost the same radius unless the ball is already large enough for
the faster terminal estimate.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Local
variable {n t : ℕ} {S : Finset (A n)} {r a d p q : ℝ}

lemma buffer_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)) :
    (repetitions n t:ℝ) * ((2*(n:ℝ)^(1/1000:ℝ)+2)*(12*(t:ℝ)^2*(2*r+2*r))) ≤
      (n:ℝ)^(1/100:ℝ)*r := by
  have l := hn.plus
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  let H := (n:ℝ)^(1/1000:ℝ)
  have ord : 2*H+2 ≤ 4*H := by linarith only [x,top]
  have small : 4416 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^9 := hn.L.trans (le_self_pow₀ m (by decide))
    linarith only [l,mul_le_mul_of_nonneg_right b l.le]
  have b : H * H^3 = (n:ℝ)^(4/1000:ℝ) := by
    unfold H
    rw [← rpow_mul_natCast (by positivity), ← rpow_add y]
    norm_num
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ 12*(t:ℝ)^2*(2*r+2*r)))
    (Nat.cast_nonneg (repetitions n t))).trans
  have hp : 0 < H := by unfold H;positivity
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (4416*log (n:ℝ)) * (H* (t:ℝ)^3) * r := by ring
    _ ≤ log (n:ℝ)^10 * (H*H^3) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power (by norm_num)) hr

theorem buffered (hn : Room n) (ht : 1 ≤ t) (kn : t+2 ≤ n) (hr : 0 < r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ))
    (reach : Reaches (ball S (12*(t:ℝ)^2*(2*r+2*r))) (Tuples n t)) :
    Level S ((n:ℝ)^(1/100:ℝ)*r) t ∨
      (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(1/100:ℝ)*r) := by
  by_cases high : (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(1/100:ℝ)*r)
  · exact .inr high
  left
  have price := buffer_price hn ht hr.le top
  let H := (n:ℝ)^(1/1000:ℝ)
  let R := 12*(t:ℝ)^2*(2*r+2*r)
  have l := hn.plus
  have hp : 0 < H := rpow_pos_of_pos hn.pos _
  have tp : 0 < (t:ℝ) := by positivity
  have rp : 0 < R := by unfold R;positivity
  have large : 1 ≤ (repetitions n t:ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have paid : (2*H+2)*R ≤ (n:ℝ)^(1/100:ℝ)*r :=
    (le_mul_of_one_le_left (by positivity) large).trans price
  have low := (volume_le (S:=S) (ball_mono paid)).trans (lt_of_not_ge high).le
  have tr := transitive kn
  obtain ⟨μ,hμ⟩ := @local_mix (A n) _ (Tuples n t) _ S R _ H _ tr
    hp.le rp low reach (repetitions n t)
  have y : Level S (repetitions n t * ((2*H+2)*R)) t :=
    ⟨kn,μ,hμ.weaken (enough_steps (by have := hn.size; omega))⟩
  exact y.radius price

lemma broad (hn : Room n) (quick : EndCost n (9/10000) 8)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^(1/1000:ℝ) ≤ volume S r) :
    diam S ≤ (n:ℝ)^11*r := by
  rw [← rpow_natCast]
  exact afford_exit hn (by norm_num) (by norm_num) le_rfl quick
    (by norm_num) (by norm_num) gen hr lev high

theorem save_power (hn : Room n) (ha : 1/10^11 ≤ a)
    (had : a + 2/10^12 ≤ d) (hd : d ≤ 1/1000)
    (cost : EndCost n a p) (quick : EndCost n (9/10000) 8)
    (h12 : 12 ≤ q) (price : p + 1/100 ≤ q)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^d ≤ volume S r) :
    diam S ≤ (n:ℝ)^q * r := by
  obtain ⟨t,h⟩ := exists_scale hn ha had hd
  have hn0 := hn.size
  have hs := hn.start_low
  have ht := h.more
  have third := h.third
  have pos := zero_lt_one.trans_le hr
  rcases cheap_volume (t:=t) (u:=2*t) hn.toLarge gen hr lev (by omega) ht
    third (by omega) (by omega) (h.slack.trans_le high) (hn.ratio (by omega)) with fast | reach
  · apply fast.trans
    have b : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    rw [← mul_assoc,←rpow_natCast (n:ℝ) 10]
    apply mul_le_mul_of_nonneg_right _ pos.le
    apply (mul_le_mul_of_nonneg_left b (rpow_pos_of_pos hn.pos _).le).trans
    rw [←rpow_add_one hn.pos.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by push_cast;linarith)
  rcases buffered hn (by omega) (by omega) pos h.upper reach with level|big
  · apply (cost gen (by positivity) h.threshold h.lower level).trans
    rw [← mul_assoc,← Real.rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le price) pos.le
  have up := le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 1/100))
  apply (broad hn quick gen (hr.trans up) (lev.radius up) big).trans
  rw [←mul_assoc,←rpow_natCast (n:ℝ) 11,←rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by push_cast;linarith)) pos.le

end Diameter250.Local
end
end

section
/- Quantitative/Account.lean -/
/-!
# Distinguishing volume increases from level increases

The two transitions have very different prices. We use a log potential
whose increase covers the log of the factor actually paid in each step.
At the last step the potential may overshoot its ceiling, so we allow
one additional factor A.
-/
noncomputable section
open Real Vtlean.NonVN

namespace Babai.Radius
variable {X : Type*} {good : X → Prop} {r P : X → ℝ} {A D F H : ℝ}

theorem account (hA : 1 ≤ A) (hF : 0 ≤ F) (hr : ∀ x, good x → 0 ≤ r x)
    (step : ∀ x, good x → F*r x < D → P x ≤ H ∧
       ∃ y, good y ∧ r y ≤ A*r x ∧ P x+1 ≤ P y ∧ r y ≤ exp (P y-P x)*r x)
    (x : X) (hx : good x) (h0 : 0 ≤ P x) (hh : 0 ≤ H) :
    D ≤ F*A*exp H*r x := by
  have a := zero_le_one.trans hA
  have fa := mul_nonneg hF a
  have stop (u : ℝ) (p : 0 ≤ u) : F ≤ F*A*exp u :=
    (le_mul_of_one_le_right hF hA).trans (le_mul_of_one_le_right fa (one_le_exp p))
  have loop (t : ℕ) (z : X) (hz : good z) (hard : F*r z < D) (time : H-P z < t) :
      D ≤ F*A*exp (H-P z)*r z := by
    induction t generalizing z with
    | zero =>
      have := (step z hz hard).1
      rw [Nat.cast_zero] at time
      linarith
    | succ t ih =>
      obtain ⟨bound,y,hy,pay,up,rate⟩ := step z hz hard
      rcases le_or_gt D (F*r y) with done|more
      · apply (done.trans (mul_le_mul_of_nonneg_left pay hF)).trans
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right fa (one_le_exp (sub_nonneg.mpr bound))) (hr z hz)
      rw [Nat.cast_succ] at time
      apply (ih y hy more (by linarith only [time,up])).trans
      apply (mul_le_mul_of_nonneg_left rate
        (mul_nonneg fa (exp_pos (H-P y)).le)).trans
      rw [←mul_assoc, mul_assoc (F*A), ←exp_add,sub_add_sub_cancel]
  rcases le_or_gt D (F*r x) with done|more
  · exact done.trans (mul_le_mul_of_nonneg_right (stop H hh) (hr x hx))
  have lim : H-P x < (↑(⌈H-P x⌉₊+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact lt_add_of_le_of_pos (Nat.le_ceil _) zero_lt_one
  exact (loop _ x hx more lim).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_self H h0)) fa) (hr x hx))

lemma log_payment {a E E' g s : ℝ} (ha : 0 ≤ a) (hp : 0 < E) (hg : 0 < g)
    (rate : (1+g)*E ≤ E') (cost : s ≤ a*(1-(1+g)⁻¹)) :
    s + a*log E ≤ a*log E' := by
  have w := Real.log_le_log (by positivity) rate
  rw [log_mul (by positivity) hp.ne'] at w
  linarith only [cost,mul_le_mul_of_nonneg_left w ha,
    mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (show 0 < 1+g by positivity)) ha]

end Babai.Radius

namespace Babai.Alt
variable {n k : ℕ} {S : Finset (A n)} {r R a b : ℝ} {p : Parameters}

def potential (S : Finset (A n)) (a b : ℝ) (x : ℝ × ℕ) :=
  a * log (volume S x.1) + b * log (x.2:ℝ)

structure Charges (n : ℕ) (p : Parameters) (a b : ℝ) : Prop where
  pos : 0 ≤ a
  nonneg : 0 ≤ b
  grow : 36/10 ≤ a * (1-(1+p.gain)⁻¹)
  climb : 185/10 ≤ b * (1-(1+99/100*p.ζ)⁻¹)
  price : log p.run ≤ 185/10
  round : 100 ≤ (p.ζ:ℝ) * start n

lemma log36 : log 36 ≤ 36/10 := by
  have w := Real.log_le_log (by norm_num) (show (3:ℝ)/2 ≤ (101/100:ℝ)^41 by norm_num)
  rw [Real.log_pow] at w
  rw [show (36:ℝ)=2^4*(3/2)^2 by norm_num, Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  push_cast at w ⊢
  linarith only [w,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<101/100),Real.log_two_lt_d9]

namespace Window

variable (w : Window p S R) (c : Charges n p a b)

include w c

lemma change (x : ℝ × ℕ) (hx : state S R x) (hard : (n:ℝ)^p.finish*x.1 < diam S) :
    potential S a b x ≤ ((a+b)*p.δ)*log (n:ℝ) ∧
    ∃ y, state S R y ∧ y.1 ≤ p.stepFactor*x.1 ∧
      potential S a b x+1 ≤ potential S a b y ∧
      y.1 ≤ exp (potential S a b y-potential S a b x)*x.1 := by
  rcases x with ⟨r,k⟩
  obtain ⟨hr,hk,hlev⟩ := hx
  change R ≤ r at hr
  change start n ≤ k at hk
  change Level S r k at hlev
  change (n:ℝ)^p.finish*r < diam S at hard
  have hE : volume S r < (n:ℝ)^p.δ :=
    lt_of_not_ge (fun hv => hard.not_ge (w.terminal r hr (hlev.restrict hk) hv))
  have hK := hlev.size.trans_lt hE
  have hr0 := zero_le_one.trans (w.base.trans hr)
  have kn : 0 < (k:ℝ) := Nat.cast_pos.mpr (w.start_pos.trans hk)
  have ep := kn.trans_le hlev.size
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by linarith [w.large])
  constructor
  · have u := log_le_log ep hE.le
    have v := log_le_log kn hK.le
    rw [log_rpow np] at u v
    simp only [potential]
    linarith only [mul_le_mul_of_nonneg_left u c.pos,mul_le_mul_of_nonneg_left v c.nonneg]
  have growth (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ 36)
      (he : (1+p.gain)*volume S r ≤ volume S (t*r)) :
      ∃ y, state S R y ∧ y.1 ≤ p.stepFactor*r ∧
        potential S a b (r,k)+1 ≤ potential S a b y ∧
        y.1 ≤ exp (potential S a b y - potential S a b (r,k))*r := by
    have ht'' := le_mul_of_one_le_left hr0 ht
    refine ⟨(t*r,k),⟨hr.trans ht'',hk,hlev.radius ht''⟩,
      mul_le_mul_of_nonneg_right (ht'.trans (le_max_left _ _)) hr0,?_⟩
    have e := Radius.log_payment c.pos ep p.gain_pos he c.grow
    simp only [potential]
    refine ⟨by linarith only [e],mul_le_mul_of_nonneg_right ?_ hr0⟩
    apply ht'.trans
    rw [←Real.log_le_log_iff (by norm_num) (exp_pos _),log_exp]
    linarith only [log36,e]
  by_cases hu : p.C*k*log (n:ℝ) ≤ volume S r
  · by_cases hv : volume S (36*r)-volume S r ≤ p.c*volume S r
    · have h2 : 2 ≤ p.ζ * k := w.rounding.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hk) p.z0.le)
      have hc := le_mul_of_one_le_left hr0 p.run1
      refine ⟨(p.run*r,p.nextLevel k),⟨hr.trans hc,hk.trans (p.nextLevel_le h2),
        w.jump r hr k hk hlev hK hard hu hv⟩,
        mul_le_mul_of_nonneg_right (le_max_right _ _) hr0,?_⟩
      have h100 : 100 ≤ p.ζ*k := c.round.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hk) p.z0.le)
      have large : (1+99/100*p.ζ)*(k:ℝ) ≤ (p.nextLevel k:ℝ) := by
        unfold Parameters.nextLevel
        linarith only [h100,Nat.lt_floor_add_one ((1+p.ζ)*(k:ℝ))]
      have e := Radius.log_payment c.nonneg kn (mul_pos (by norm_num) p.z0) large c.climb
      have v := mul_le_mul_of_nonneg_left
        (log_le_log ep (volume_le (ball_mono hc))) c.pos
      simp only [potential]
      refine ⟨by linarith only [e,v],mul_le_mul_of_nonneg_right ?_ hr0⟩
      rw [←Real.log_le_log_iff (zero_lt_one.trans_le p.run1) (exp_pos _),log_exp]
      linarith only [e,v,c.price]
    apply growth 36 (by norm_num) le_rfl
    have hs : p.gain ≤ p.c := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_right hs ep.le,lt_of_not_ge hv]
  exact growth 18 (by norm_num) (by norm_num)
    (p.additive_gain ep.le (lt_of_not_ge hu) (w.increment r hr k hk hlev hK hard))

theorem pay (np : 0 < (n:ℝ)) :
    diam S ≤ (n:ℝ)^p.finish * p.stepFactor * (n:ℝ)^((a+b)*p.δ) * R := by
  have hr (x : ℝ × ℕ) (hx : state S R x) : 0 ≤ x.1 :=
    le_trans (zero_le_one.trans w.base) hx.1
  have hk : 1 ≤ (start n:ℝ) := Nat.one_le_cast.mpr w.start_pos
  have z : 0 ≤ potential S a b (R,start n) :=
    add_nonneg (mul_nonneg c.pos (log_nonneg (hk.trans w.initial.size)))
      (mul_nonneg c.nonneg (log_nonneg hk))
  rw [Real.rpow_def_of_pos np ((a+b)*p.δ),mul_comm (log (n:ℝ))]
  exact Radius.account p.stepFactor_one (rpow_pos_of_pos np p.finish).le hr
    (w.change c) (R,start n) ⟨le_rfl,le_rfl,w.initial⟩ z
    (mul_nonneg (mul_nonneg (add_nonneg c.pos c.nonneg) p.d0.le)
      (zero_le_one.trans w.log_lower))

end Window
end Babai.Alt
end
end

section
/- Improved/AtomCollision.lean -/
/-!
# A direct bound for the largest one-letter probabilities

The total second moment counts agreements. This is more efficient
for the first layer than using the list test with two trials.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Tails
open Classical Rates

variable {n : ℕ} {J S : Finset (A n)} {r : ℝ}

lemma sum_squares_one (J : Finset (A n)) (i : Fin n) :
    ∑ j, ((branch J i j).card:ℝ)^2 =
    ∑ a ∈ J, ∑ b ∈ J, bit (b.val i = a.val i) := by
  have m (j : Fin n) : ((branch J i j).card:ℝ)^2 =
      ∑ a ∈ J, bit (a.val i = j) * ((branch J i j).card:ℝ) := by
    rw [← sum_mul,bit_sum,sq]
    rfl
  simp_rw [m]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem (a.val i) (mem_univ _) (fun _ _ e => by
    rw [bit_no e.symm,zero_mul]),bit_yes rfl,one_mul,bit_sum]
  rfl

lemma sum_squares (hr : 0 ≤ r) (sep : Tight S (4*r)) (sub : J ⊆ ball S r) :
    ∑ i, ∑ j, ((branch J i j).card:ℝ)^2 ≤
      (J.card:ℝ)*(n+J.card*(n:ℝ)^(804/1000:ℝ)) := by
  let K := (n:ℝ)^(804/1000:ℝ)
  have count (a : A n) (ha : a ∈ J) (b : A n) (hb : b ∈ J) :
      ∑ i, bit (b.val i = a.val i) ≤ bit (b = a)*n + K := by
    rw [bit_sum]
    by_cases e : b = a
    · rw [bit_yes e,one_mul]
      apply le_add_of_le_of_nonneg _ (by unfold K;positivity)
      exact Nat.cast_le.mpr (by simpa using card_le_univ (univ.filter (fun i => b.val i = a.val i)))
    rw [bit_no e,zero_mul,zero_add]
    have h : a⁻¹*b ∈ ball S (4*r) := ball_mono (by linarith : r+r ≤ 4*r)
      (mem_ball_mul hr hr (mem_ball_inv (sub ha)) (sub hb))
    apply le_trans _ (sep _ h (fun w => e (inv_mul_eq_one.mp w).symm)).le
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    rw [mem_fixed]
    exact a.val.symm_apply_eq.mpr (mem_filter.mp hi).2
  simp_rw [sum_squares_one]
  rw [sum_comm]
  apply le_trans (b:=∑ _a ∈ J, ((n:ℝ)+J.card*K)) _ (by rw [sum_const,nsmul_eq_mul])
  apply sum_le_sum
  intro a ha
  rw [sum_comm]
  apply (sum_le_sum (count a ha)).trans
  rw [sum_add_distrib,←sum_mul,sum_eq_single_of_mem a ha (fun _ _ e => bit_no e),
    bit_yes rfl,one_mul,sum_const,nsmul_eq_mul]

lemma popular_hits (J : Finset (A n)) (t : ℝ) :
    hits J (popular J t) * ((J.card:ℝ)*t) ≤ ∑ i, ∑ j, ((branch J i j).card:ℝ)^2 := by
  unfold hits
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← branch_cost,sum_mul]
  refine (sum_le_sum fun j hj => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mem_filter.mp hj).2.le (by positivity)

lemma first_scale (hn : Large n) (hr : 0 ≤ r) (sep : Tight S (4*r))
    (sub : J ⊆ ball S r) (big : (n:ℝ) ≤ J.card) :
    hits J (popular J ((n:ℝ)^(-139/1000:ℝ))) ≤
      (n:ℝ) * J.card * (n:ℝ)^(-(567/10000):ℝ) := by
  have np := hn.pos
  have jp := np.trans_le big
  have top : 2 * (n:ℝ)^(804/1000:ℝ) ≤ (n:ℝ)*(n:ℝ)^(-(567/10000):ℝ)*(n:ℝ)^(-139/1000:ℝ) := by
    have p : 2 ≤ (n:ℝ)^(3/10000:ℝ) := by
      rw [rpow_def_of_pos np]
      exact le_trans (by linarith only [hn.log]) (Real.add_one_le_exp _)
    apply (mul_le_mul_of_nonneg_right p (rpow_pos_of_pos np (804/1000)).le).trans
    rw [←rpow_add np,mul_comm (n:ℝ),←rpow_add_one np.ne',←rpow_add np]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have cap : (n:ℝ) ≤ J.card * (n:ℝ)^(804/1000:ℝ) :=
    big.trans (le_mul_of_one_le_right (by positivity) (one_le_rpow hn.one.le (by norm_num)))
  apply le_of_mul_le_mul_right _ (show 0 < (J.card:ℝ)*(n:ℝ)^(-139/1000:ℝ) by positivity)
  apply (popular_hits _ _).trans
  apply (sum_squares hr sep sub).trans
  linarith only [mul_le_mul_of_nonneg_left cap jp.le,
    mul_le_mul_of_nonneg_left top (sq_nonneg (J.card:ℝ))]

end Babai.Alt.Tails
end
end

section
/- Quantitative/Multiscale.lean -/
/-!
# Combining the list estimates at many scales

For a one-letter probability p truncate the factor p^b at a threshold t^b.
The cost of lowering the threshold from u to t is at most u^b times
the mass of the atoms above t. Summing these costs allows one fixed
positive b in both tuple tails.
-/

open Finset Real Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Tails
open Classical Rates

variable {n h m j : ℕ} {J B S : Finset (A n)} {H b t u X r θ a ρ σ : ℝ}

def clipped (J : Finset (A n)) (b t : ℝ) :=
  ∑ i, ∑ j, ((branch J i j).card:ℝ) *
    min (((branch J i j).card:ℝ)^b) (((J.card:ℝ)*t)^b)

lemma first_clip (H : ℝ) (hb : 0 ≤ b) (hu : 1 ≤ u) (J : Finset (A n)) :
    ∑ i, ∑ j, potential H b (branch J i j) ≤ clipped J b u := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have sub := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (branch_sub J i j))).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg J.card) hu)
  rw [min_eq_left (rpow_le_rpow (by positivity) sub hb)]
  exact mul_le_of_le_one_left (by positivity) (bit_le _)

lemma last_clip (J : Finset (A n)) (ht : 0 ≤ t) (b : ℝ) :
    clipped J b t ≤ n * t^b * ((J.card:ℝ)*(J.card:ℝ)^b) := by
  unfold clipped
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg (α:=ℝ) (branch J i j).card)).trans_eq ?_
  simp only [← sum_mul,branch_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) ht]
  ring

lemma clamp_ineq {p v w : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) (hb : 0 ≤ b) :
    p*min (p^b) (w^b) ≤ p*min (p^b) (v^b) + p*bit (v < p)*w^b := by
  by_cases e : v < p
  · rw [bit_yes e,mul_one]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hp).trans
      (le_add_of_nonneg_left (mul_nonneg hp (le_min (by positivity) (by positivity))))
  rw [bit_no e,mul_zero,zero_mul,add_zero,min_eq_left (rpow_le_rpow hp (not_lt.mp e) hb)]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hp

lemma clipped_add (J : Finset (A n)) (ht : 0 < t) (hb : 0 ≤ b) :
    clipped J b u ≤ clipped J b t + hits J (popular J t) * ((J.card:ℝ)*u)^b := by
  have e (i : Fin n) :
      ∑ j, ((branch J i j).card:ℝ)*bit ((J.card:ℝ)*t < (branch J i j).card) =
      ∑ x ∈ J, bit (x.val i ∈ popular J t i) := by
    rw [← branch_cost]
    unfold popular
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    split <;> rename_i h
    · rw [bit_yes h,mul_one]
    rw [bit_no h,mul_zero]
  unfold clipped hits
  simp_rw [← e]
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun j _ => clamp_ineq (by positivity) (by positivity) hb

lemma clipped_step (hu : 0 ≤ u) (ht : 0 < t) (hb : 0 ≤ b)
    (h : AvoidLists B H t⁻¹ X) (big : H ≤ (J.card:ℝ)) (sub : J ⊆ B) (hH : 0 < H)
    (saving : X * u^b ≤ (n:ℝ)^(-b)) :
    clipped J b u ≤ clipped J b t + n * (n:ℝ)^(-b) * ((J.card:ℝ)*(J.card:ℝ)^b) := by
  have hit := h J sub big (popular J t) (width (hH.trans_le big) ht)
  refine (clipped_add J ht hb).trans (add_le_add_right ?_ _)
  refine (mul_le_mul_of_nonneg_right hit (by positivity : 0 ≤ ((J.card:ℝ)*u)^b)).trans ?_
  rw [mul_rpow (Nat.cast_nonneg _) hu]
  have q := mul_le_mul_of_nonneg_left saving
    (show 0 ≤ (n:ℝ) * ((J.card:ℝ)*(J.card:ℝ)^b) by positivity)
  linarith only [q]

def momentPower : ℝ := 567/10000
def edge (j : ℕ) : ℝ := if j = 0 then 861/1000 else (1099/1000)/((j:ℝ)+1)
def weight (j : ℕ) : ℝ := (979/10^4)/((j:ℝ)+1)
def cutoffAtom (n j : ℕ) := atomCap n (edge j)

lemma edge_pos (j : ℕ) : 0 < edge j := by unfold edge;split <;> positivity
lemma weight_pos (j : ℕ) : 0 < weight j := by unfold weight;positivity

lemma saving_step (hn : 1 ≤ n) (j : ℕ) :
    listLoss n (weight (j+1)) * cutoffAtom n j ^ momentPower ≤ (n:ℝ)^(-momentPower) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [listLoss,cutoffAtom,atomCap,← rpow_mul np.le,← rpow_add np]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
  unfold weight edge momentPower
  by_cases u : j = 0
  · subst j; norm_num
  simp only [ite_eq_right u]
  push_cast
  field_simp
  linarith only [Nat.one_le_cast (α:=ℝ) |>.mpr (show 1 ≤ j by omega)]

lemma clipped_chain (hn : 1 ≤ n) (hH : 0 < H)
    (high : ∀ J ⊆ B, H ≤ (J.card:ℝ) → hits J (popular J ((n:ℝ)^(-139/1000:ℝ))) ≤
      (n:ℝ)*J.card*(n:ℝ)^(-momentPower))
    (hitsBound : ∀ j, j < m →
      AvoidLists B H (cutoffAtom n (j+1))⁻¹ (listLoss n (weight (j+1)))) (sub : J ⊆ B)
    (big : H ≤ (J.card:ℝ)) :
    ∑ i, ∑ j, potential H momentPower (branch J i j) ≤
      clipped J momentPower (cutoffAtom n m) +
        (m+1:ℝ) * (n * (n:ℝ)^(-momentPower) * ((J.card:ℝ)*(J.card:ℝ)^momentPower)) := by
  have hb : 0 ≤ momentPower := by norm_num [momentPower]
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  induction m with
  | zero =>
    have a : cutoffAtom n 0 = (n:ℝ)^(-139/1000:ℝ) := by
      unfold cutoffAtom atomCap edge
      norm_num
    rw [Nat.cast_zero,zero_add,one_mul,a]
    apply (first_clip H hb (le_refl 1) J).trans
    apply (clipped_add J (rpow_pos_of_pos np _) hb).trans
    apply add_le_add le_rfl
    rw [mul_one]
    apply (mul_le_mul_of_nonneg_right (high J sub big) (by positivity : 0 ≤ (J.card:ℝ)^momentPower)).trans
    exact le_of_eq (by ring)
  | succ m ih =>
    have u : 0 ≤ cutoffAtom n m := by unfold cutoffAtom atomCap;positivity
    have t : 0 < cutoffAtom n (m+1) := by unfold cutoffAtom atomCap;positivity
    have e := clipped_step u t hb (hitsBound m (by omega)) big sub hH (saving_step hn m)
    rw [Nat.cast_succ]
    linarith only [e,ih (fun j hj => hitsBound j (by omega))]

def clipCost (n m : ℕ) :=
  (n:ℝ) * (cutoffAtom n m ^ momentPower + (m+1:ℝ)*(n:ℝ)^(-momentPower))

theorem multiscale (hn : 1 ≤ n) (hH : 0 < H)
    (high : ∀ J ⊆ B, H ≤ (J.card:ℝ) → hits J (popular J ((n:ℝ)^(-139/1000:ℝ))) ≤
      (n:ℝ)*J.card*(n:ℝ)^(-momentPower))
    (hitsBound : ∀ j, j < m →
      AvoidLists B H (cutoffAtom n (j+1))⁻¹ (listLoss n (weight (j+1)))) :
    OneStep B H momentPower (clipCost n m) := by
  intro J sub big
  have t : 0 ≤ cutoffAtom n m := by unfold cutoffAtom atomCap;positivity
  unfold clipCost
  linarith only [clipped_chain hn hH high hitsBound sub big,last_clip J t momentPower]

/-- One packing experiment for each successive atom threshold. -/
lemma pack_scale {μ : Law (ball S r)} (hn : Large n) (ht : 0 ≤ θ) (mc : (m:ℝ)+1 ≤ 10^6) (cost : θ*((m:ℝ)+1) ≤ 9/10)
    (hR : 0 ≤ r) (sep : Tight S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (g : volume S (4*r) ≤ (1+θ/100)*volume S r)
    (l : log (n:ℝ) ≤ θ*volume S r/100) (hj : j < m) :
    AvoidLists (ball S r) (closeCut θ (volume S r)) (cutoffAtom n (j+1))⁻¹
      (listLoss n (weight (j+1))) := by
  have k : (↑(j+1:ℕ):ℝ)+1 ≤ (m:ℝ)+1 := add_le_add_left (Nat.cast_le.mpr hj) _
  have pre := (mul_le_mul_of_nonneg_left k ht).trans cost
  have x : weight (j+1) * ((↑(j+1:ℕ):ℝ)+1) = 979/10^4 := div_mul_cancel₀ _ (by positivity)
  have y : edge (j+1) * ((↑(j+1:ℕ):ℝ)+1) = 1099/1000 := by
    rw [edge,ite_eq_right (Nat.succ_ne_zero _)]
    exact div_mul_cancel₀ _ (by positivity)
  have z : Test (j+1) (edge (j+1)) (weight (j+1)) :=
    ⟨k.trans mc,by linarith only [x],by linarith only [y]⟩
  have sz : 4 ≤ n := by have := hn.size;omega
  exact tight_lists_of_budget sz hR sep mix (exp_pos _) (by unfold listLoss;positivity)
    (tight_record_budget (by omega) ht pre l g) (z.tally_cost hn)

structure Ladder (m : ℕ) (θ ρ σ : ℝ) : Prop where
  count : (m:ℝ)+1 ≤ 10^6
  price : θ*(m+1:ℝ) ≤ 9/10
  rho : 0 ≤ ρ
  profit : σ+1/10^12 ≤ momentPower*(ρ-edge m)

namespace Ladder
variable (z : Ladder m θ ρ σ)
include z

lemma fraction (hn : Large n) :
    clipCost n m ≤ (n:ℝ)/2 * (n:ℝ)^(-σ) * ((n:ℝ)^(-(1-ρ)))^momentPower := by
  have np := hn.pos
  have e : (n:ℝ)^(-momentPower) ≤ cutoffAtom n m ^ momentPower := by
    rw [cutoffAtom,atomCap,← rpow_mul np.le]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    unfold momentPower
    linarith only [edge_pos m]
  have room : 2*((m:ℝ)+2) ≤ (n:ℝ)^(1/10^12:ℝ) := by
    rw [rpow_def_of_pos np]
    exact le_trans (by linarith only [hn.log,z.count]) (add_one_le_exp _)
  have g : 2*((m:ℝ)+2) * cutoffAtom n m ^ momentPower ≤
      (n:ℝ)^(-σ) * ((n:ℝ)^(-(1-ρ)))^momentPower := by
    unfold cutoffAtom atomCap
    rw [← rpow_mul np.le,← rpow_mul np.le,← rpow_add np]
    refine (mul_le_mul_of_nonneg_right room (by positivity)).trans ?_
    rw [← rpow_add np]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [z.profit])
  unfold clipCost
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (show 0 ≤ (m+1:ℝ) by positivity)) np.le,
    mul_le_mul_of_nonneg_left g np.le]

lemma fraction_cost (hn : Large n) (hh : 2*h ≤ n) :
    clipCost n m ^ h ≤ slots n h * decay n h σ * (threshold n h ρ)^momentPower := by
  have p := hn.pos
  refine (pow_le_pow_left₀ (by unfold clipCost cutoffAtom atomCap;positivity)
    (z.fraction hn) h).trans ?_
  rw [mul_pow,mul_pow,← rpow_mul_natCast p.le,decay,threshold,
    ← rpow_mul_natCast (show 0 ≤ (n:ℝ)^(-(1-ρ)) by positivity),
    mul_comm momentPower (h:ℝ),rpow_natCast_mul (by positivity),← rpow_mul_natCast p.le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slots_pow hh) (by positivity)) (by positivity)

theorem tail {μ : Law (ball S r)}
    (hn : Large n) (hR : 0 ≤ r)
    (sep : Tight S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (ht : 0 ≤ θ) (g : volume S (4*r) ≤ (1+θ/100)*volume S r)
    (ph : 1 ≤ h) (hh : 2*h ≤ n) (l : (h:ℝ)*log n ≤ θ*volume S r/100)
    (sub : J ⊆ ball S r) (hj : J.Nonempty) (big : exp ((1-θ)*volume S r) ≤ J.card) :
    (Law.uniform hj).Tail (Tuples n h) (threshold n h ρ) (decay n h σ) := by
  have h1 : 1 ≤ n := by have := hn.size;omega
  have sz := (le_mul_of_one_le_left hn.plus.le (Nat.one_le_cast.mpr ph)).trans l
  have enough : (n:ℝ) ≤ closeCut θ (volume S r) := by
    rw [closeCut,←Real.log_le_iff_le_exp hn.pos]
    have small : θ ≤ 9/10 := (le_mul_of_one_le_right ht (by
      linarith only [Nat.cast_nonneg (α:=ℝ) m] : 1 ≤ (m+1:ℝ))).trans z.price
    linarith only [sz,volume_nonneg S r,mul_le_mul_of_nonneg_right small (volume_nonneg S r)]
  have a : ∀ W ⊆ ball S r, closeCut θ (volume S r) ≤ (W.card:ℝ) →
      hits W (popular W ((n:ℝ)^(-139/1000:ℝ))) ≤ (n:ℝ)*W.card*(n:ℝ)^(-momentPower) := by
    intro W set b
    unfold momentPower
    exact first_scale hn hR sep set (enough.trans b)
  have t := multiscale (n:=n) (m:=m) (B:=ball S r) (H:=closeCut θ (volume S r))
    h1 (exp_pos _) a (fun j hj => pack_scale hn ht z.count z.price hR sep mix g sz hj)
  exact t.tail (by unfold clipCost cutoffAtom atomCap;positivity) sub hj
    (by norm_num [momentPower]) (by unfold threshold;positivity)
    (close_terminal h1 z.rho l big) (z.fraction_cost hn hh)

end Ladder
end Babai.Alt.Tails
end
end

section
/- Improved/Tax.lean -/
/-!
# Paying for shorter lists

The tuples and the volume increase each cost at most a ten-thousandth
of the volume. Charge these directly on every rung.
-/
open Finset Real Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Tails
open Classical Rates

variable {n h m j : ℕ} {J B S : Finset (A n)} {H b t u X r θ a ρ σ : ℝ}

def freshCut (θ E : ℝ) := exp ((1-(θ+1/10000))*E)

lemma rapid_budget_log {E D L : ℝ} (h : 0 ≤ E) (_ht : 0 ≤ θ) (hm : (θ+3/10000)*(m+1:ℝ) ≤ 1)
    (l : L ≤ E/10000) (g : D ≤ (1+1/10000)*E) :
    (m:ℝ)*D + 2*L ≤ (m+1:ℝ)*((1-(θ+1/10000))*E) := by
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h,mul_le_mul_of_nonneg_right hm h,
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) m),l]

lemma rapid_record_budget (hn : 1 ≤ n) (ht : 0 ≤ θ) (hm : (θ+3/10000)*(m+1:ℝ) ≤ 1)
    (l : log (n:ℝ) ≤ volume S r/10000)
    (g : volume S (4*r) ≤ (1+1/10000)*volume S r) :
    ((ball S (4*r)).card:ℝ)^m * (n:ℝ)^2 ≤ freshCut θ (volume S r) ^ (m+1) := by
  have c : 0 < ((ball S (4*r)).card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,one_ball _ _⟩)
  unfold freshCut
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp]
  push_cast
  exact rapid_budget_log (volume_nonneg _ _) ht hm l g

lemma rapid_terminal {E : ℝ} (hn : 1 ≤ n)
    (hr : 0 ≤ ρ) (hsize : (h:ℝ)*log n ≤ E/10000) (big : exp ((1-θ)*E) ≤ (J.card:ℝ)) :
    freshCut θ E ≤ (J.card:ℝ)*threshold n h ρ := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have nl : 0 ≤ log (n:ℝ) := log_nonneg (Nat.one_le_cast.mpr hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right big (threshold_nn _ _ _))
  rw [threshold,rpow_def_of_pos hp,← exp_add,freshCut,exp_le_exp]
  linarith only [hsize,
    mul_nonneg hr (mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) nl)]

lemma rapid_pack {μ : Law (ball S r)} (hn : Large n) (ht : 0 ≤ θ) (mc : (m:ℝ)+1 ≤ 10^6) (cost : (θ+3/10000)*((m:ℝ)+1) ≤ 1)
    (hR : 0 ≤ r) (sep : Tight S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (g : volume S (4*r) ≤ (1+1/10000)*volume S r)
    (l : log (n:ℝ) ≤ volume S r/10000) (hj : j < m) :
    AvoidLists (ball S r) (freshCut θ (volume S r)) (cutoffAtom n (j+1))⁻¹
      (listLoss n (weight (j+1))) := by
  have k : (↑(j+1:ℕ):ℝ)+1 ≤ (m:ℝ)+1 := add_le_add_left (Nat.cast_le.mpr hj) _
  have pre := (mul_le_mul_of_nonneg_left k (show 0 ≤ θ+3/10000 by positivity)).trans cost
  have x : weight (j+1) * ((↑(j+1:ℕ):ℝ)+1) = 979/10^4 := div_mul_cancel₀ _ (by positivity)
  have y : edge (j+1) * ((↑(j+1:ℕ):ℝ)+1) = 1099/1000 := by
    rw [edge,ite_eq_right (Nat.succ_ne_zero _)]
    exact div_mul_cancel₀ _ (by positivity)
  have z : Test (j+1) (edge (j+1)) (weight (j+1)) :=
    ⟨k.trans mc,by linarith only [x],by linarith only [y]⟩
  have sz : 4 ≤ n := by have := hn.size;omega
  exact tight_lists_of_budget sz hR sep mix (exp_pos _) (by unfold listLoss;positivity)
    (rapid_record_budget (by omega) ht pre l g) (z.tally_cost hn)

namespace Ladder
variable (z : Ladder m (9/10*(θ+3/10000)) ρ σ)
include z

theorem rapid {μ : Law (ball S r)}
    (hn : Large n) (hR : 0 ≤ r)
    (sep : Tight S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (ht : 0 ≤ θ) (g : volume S (4*r) ≤ (1+1/10000)*volume S r)
    (ph : 1 ≤ h) (hh : 2*h ≤ n) (l : (h:ℝ)*log n ≤ volume S r/10000)
    (sub : J ⊆ ball S r) (hj : J.Nonempty) (big : exp ((1-θ)*volume S r) ≤ J.card) :
    (Law.uniform hj).Tail (Tuples n h) (threshold n h ρ) (decay n h σ) := by
  have h1 : 1 ≤ n := by have := hn.size;omega
  have sz := (le_mul_of_one_le_left hn.plus.le (Nat.one_le_cast.mpr ph)).trans l
  have price : (θ+3/10000)*(m+1:ℝ) ≤ 1 := by linarith only [z.price]
  have enough : (n:ℝ) ≤ freshCut θ (volume S r) := by
    rw [freshCut,←Real.log_le_iff_le_exp hn.pos]
    have small : θ+3/10000 ≤ 1 := (le_mul_of_one_le_right (show 0 ≤ θ+3/10000 by positivity) (by
      linarith only [Nat.cast_nonneg (α:=ℝ) m] : 1 ≤ (m+1:ℝ))).trans price
    linarith only [sz,volume_nonneg S r,mul_le_mul_of_nonneg_right small (volume_nonneg S r)]
  have a : ∀ W ⊆ ball S r, freshCut θ (volume S r) ≤ (W.card:ℝ) →
      hits W (popular W ((n:ℝ)^(-139/1000:ℝ))) ≤ (n:ℝ)*W.card*(n:ℝ)^(-momentPower) := by
    intro W set b
    unfold momentPower
    exact first_scale hn hR sep set (enough.trans b)
  have t := multiscale (n:=n) (m:=m) (B:=ball S r) (H:=freshCut θ (volume S r))
    h1 (exp_pos _) a (fun j hj => rapid_pack hn ht z.count price hR sep mix g sz hj)
  exact t.tail (by unfold clipCost cutoffAtom atomCap;positivity) sub hj
    (by norm_num [momentPower]) (by unfold threshold;positivity)
    (rapid_terminal h1 z.rho l big) (z.fraction_cost hn hh)

end Ladder
end Babai.Alt.Tails
end
end

section
/- Improved/Orthogonal.lean -/
/-!
# Projection onto a harmonic suffix

We work on the ordinary tuple space, extending a function by zero when
its argument meets the prescribed prefix. The projection is for the
counting inner product. Below we will also need bounds in the sup and
sum norms, so we include the symmetry argument explicitly.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

def Valid (P : Tuples n p) (u : Tuples n q → ℝ) := Harmonic u ∧ Avoids P u

lemma Valid.add (a : Valid P u) (b : Valid P v) (t : ℝ) :
    Valid P (fun x => u x + t*v x) := by
  constructor
  · intro i hi e
    funext x
    have l := congrFun (a.1 i hi e) x
    have r := congrFun (b.1 i hi e) x
    simp only [Babai.marginal,Pi.zero_apply] at l r ⊢
    simp_rw [mul_add,mul_left_comm _ t,sum_add_distrib,←mul_sum,l,r,mul_zero,add_zero]
  intro y hy i j e
  exact hy (by dsimp; rw [not_ne_iff.mp (fun h => a.2 y h i j e),
    not_ne_iff.mp (fun h => b.2 y h i j e),mul_zero,add_zero])

lemma valid_zero (P : Tuples n p) : Valid P (0 : Tuples n q → ℝ) := by
  constructor
  · intro _ _ _
    ext
    simp [Babai.marginal]
  exact fun _ h => (h rfl).elim

lemma valid_closed (P : Tuples n p) :
    IsClosed {u : Tuples n q → ℝ | Valid P u} := by
  have e : {u : Tuples n q → ℝ | Valid P u} =
      {u | Harmonic u} ∩ {u | ∀ y i j, P i = y j → u y = 0} := by
    ext u
    exact and_congr_right fun _ => Iff.intro
      (fun a y i j eq => not_ne_iff.mp (fun h => a y h i j eq))
      (fun a y h i j eq => h (a y i j eq))
  rw [e]
  apply IsClosed.inter
  · unfold Harmonic
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    apply isClosed_iInter
    intro e
    apply isClosed_eq _ continuous_const
    apply continuous_pi
    intro y
    exact continuous_finsetSum _ (fun x _ => continuous_const.mul (continuous_apply x))
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply y) continuous_const

lemma bounded (P : Tuples n p) (u : Tuples n q → ℝ) :
    IsCompact {w | Valid P w ∧ energy (u-w) ≤ energy u} := by
  let b : ℝ := √(energy u)
  have cube : IsCompact {w : Tuples n q → ℝ | ∀ i, w i ∈ Set.Icc (u i-b) (u i+b)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  refine cube.of_isClosed_subset ((valid_closed P).inter
    (isClosed_le (energy_continuous.comp (continuous_const.sub continuous_id)) continuous_const)) ?_
  intro w hw i
  have y := abs_le.mp (Real.le_sqrt_of_sq_le (show |(u-w) i|^2 ≤ energy u by rw [sq_abs];exact (coord_sq (u-w) i).trans hw.2))
  simp only [Pi.sub_apply] at y
  unfold b
  exact ⟨by linarith,by linarith⟩

structure Projects (P : Tuples n p) (u w : Tuples n q → ℝ) : Prop where
  sub : Valid P w
  rule : ∀ v, Valid P v → pairing (u-w) v = 0

theorem projects (P : Tuples n p) (u : Tuples n q → ℝ) : ∃ w, Projects P u w := by
  have ne : {w | Valid P w ∧ energy (u-w) ≤ energy u}.Nonempty :=
    ⟨0,valid_zero P,by simp⟩
  obtain ⟨w,hw,minimal⟩ := (bounded P u).exists_isMinOn ne
    (energy_continuous.comp (continuous_const.sub continuous_id)).continuousOn
  have best (v) (b : Valid P v) : energy (u-w) ≤ energy (u-v) := by
    rcases le_total (energy (u-v)) (energy u) with h|h
    · exact minimal (show v ∈ {w | Valid P w ∧ energy (u-w) ≤ energy u} from ⟨b,h⟩)
    exact hw.2.trans h
  refine ⟨w,hw.1,?_⟩
  intro v hv
  apply linear_term (energy_nonneg v)
  intro t
  have a := best _ (Valid.add hw.1 hv t)
  rw [show u - (fun x => w x + t*v x) = fun x => (u-w) x + (-t)*v x by
    ext; simp only [Pi.sub_apply]; ring,energy_sum] at a
  linarith only [a]

lemma Projects.energy_le (a : Projects P u w) : energy w ≤ energy u := by
  have l : pairing u w = energy w := by
    have v := a.rule _ a.sub
    simp only [pairing,Pi.sub_apply,sub_mul,sum_sub_distrib] at v
    rw [←pairing_self]
    exact sub_eq_zero.mp v
  have y := pairing_sq u w
  rw [l] at y
  nlinarith only [y,energy_nonneg u]

lemma Projects.complement (a : Projects P u w) (b : Valid P v) :
    Projects P (v-u) (v-w) := by
  have e : v-w = fun x => v x + (-1)*w x := by ext; simp [sub_eq_add_neg]
  refine ⟨e.symm ▸ b.add a.sub (-1),?_⟩
  intro z hz
  rw [show v-u-(v-w) = -(u-w) by abel]
  simpa only [pairing,Pi.neg_apply,neg_mul,sum_neg_distrib,neg_zero] using
    congrArg Neg.neg (a.rule z hz)

end Diameter250.Split
end
end
