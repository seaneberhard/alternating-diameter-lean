import Quantitative.Scaled

/-!
# More economical short powers

The number of moduli in the period cover is inversely proportional to
the chosen dyadic scale. Keep that same scale in the budget for how
many moduli may be tested at once, so those factors cancel.
-/

noncomputable section -- Babai.Coding
/-! A finite decoding inequality with an explicit exceptional set. -/

open Real
namespace Babai
universe u v w
variable {G : Type u} {H : Type v} {I : Type w}
  {B : Finset G} {C : Finset H} {r s : ℝ}

open Finset
namespace Law
variable (μ : Law B)

theorem cover_four_fifths {D : Finset I} (X : Finset I) (_hD : D ⊆ X)
    (hsmall : 5*D.card ≤ X.card) (hx : 0 < X.card) (P : I → G → Prop)
    [∀ g, DecidablePred fun i => ¬ P i g]
    (hp : ∀ i ∈ X, i ∉ D → μ.prob (fun g => ¬ P i g) ≤ 1/40) :
    1/2 ≤ μ.prob (fun g => 4*(X.filter fun i => ¬ P i g).card ≤ X.card) := by
  classical
  let P' (i : I) g := ¬ P i g
  let Y := X \ D
  have ha : μ.mean (fun g => ((Y.filter fun i => ¬ P i g).card:ℝ)) ≤
      (X.card:ℝ)*(1/40) := by
    rw [μ.mean_count Y P']
    refine le_trans (sum_le_card_nsmul _ _ _ (fun i hi =>
      hp i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by norm_num)
  have hn : 0 < (X.card:ℝ) := by positivity
  let Q := fun g => 4*(X.filter fun i => ¬ P i g).card ≤ X.card
  have hf : ((X.card:ℝ)/20) * μ.prob (fun g => ¬ Q g) ≤ (X.card:ℝ)*(1/40) := by
    refine le_trans (μ.markov (fun _ _ => by positivity) ?_) ha
    intro g _ hg
    have z : X.filter (fun i => ¬ P i g) ⊆ D ∪ (Y.filter fun i => ¬ P i g) := by
      intro i hi
      by_cases hd : i ∈ D
      · exact mem_union_left _ hd
      obtain ⟨hx,e⟩ := mem_filter.mp hi
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hd⟩,e⟩)
    have le := (card_le_card z).trans (card_union_le _ _)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 20)]
    unfold Q at hg
    exact_mod_cast (by omega : X.card ≤ (Y.filter fun i => ¬ P i g).card * 20)
  rw [μ.complement] at hf
  change 1/2 ≤ μ.prob Q
  nlinarith

end Law
end Babai
end

noncomputable section -- Babai.Recovery
/-! Encoding a centraliser pair and a conjugate. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

open Finset
variable {B U : Finset (A n)} {μ : Law B} {q t m : ℕ} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

theorem Sample.relaxed (h : Sample μ (4*m) t q)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : (heavy w 1000000 (25*(4*m))).card ≤ m)
    (hs : 5*(shortCycles w t).card ≤ n) :
    1/2 ≤ (μ.independent μ).prob (Good U w (25*(4*m)) t q a b u) := by
  classical
  have ht (x : Fin n) (_ : x ∈ univ) (hx : x ∉ shortCycles w t) :
      (μ.independent μ).prob (fun p => ¬ Decoded U w (25*(4*m)) t q a b u p x) ≤ 1/40 := by
    simp only [shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx
    exact h.scaled_decode hc ha hb hu hh hx
  have he := (μ.independent μ).cover_four_fifths (univ : Finset (Fin n)) (subset_univ (shortCycles w t))
    (by simpa) (by simpa using h.sc.n_pos) (fun x p => Decoded U w (25*(4*m)) t q a b u p x) ht
  rw [card_univ,Fintype.card_fin] at he
  exact he

theorem Sample.compact {F : Finset (A n)}
    (h : Sample μ (4*m) t q) (hB : B ⊆ ball S r) (hiso : Isolated S (12*r)) (hr : 0 ≤ r)
    (hU : U ⊆ ball S (6*r)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (3*r)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : (heavy w 1000000 (25*(4*m))).card ≤ m) (hs : 5*(shortCycles w t).card ≤ n) :
    U.card * (U.card * F.card) ≤ 2*(ball S (18*r)).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) := Good U w (25*(4*m)) t q d.1 d.2.1 d.2.2
  rw [← card_product,← card_product]
  refine (μ.independent μ).coding X _ E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx
    exact h.relaxed hc hx.1 hx.2.1 (hf u hx.2.2) hh hs
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact word_length hr (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact recover hiso hr hU hx.1 hx.2.1 hy.1 hy.2.1

variable {N : ℕ}

theorem Family.compact (f : Family w N m) (hB : ShortPowers S r w N)
    (hr : 0 ≤ r) (hiso : Isolated S (14*r))
    (hcap : n^10000 ≤ N) (hs : 5*(shortCycles w t).card ≤ n)
    (h : Sample μ (4*m) t q) (hμ : B ⊆ ball S r) :
    ThinCentralizer S w r := by
  obtain ⟨j,hj,hj',he⟩ := f.witness
  let U := commuters S (6*r) w
  let F := conjugates S r (w^j)
  have hU : U ⊆ ball S (6*r) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ d ∈ U, d*w = w*d := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (3*r) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [show 3*r = r+2*r by ring]
    exact conjugate_length hr hr (hB _ hj hj') hv
  have hf : ∀ u ∈ F, (fixed u).card = m := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact (fixed_conjugate v _).trans he
  have hh : (heavy w 1000000 (25*(4*m))).card ≤ m := by
    rw [scale_heavy]
    exact f.few_heavy h.sc.n_pos (by decide : 0 < 10000) hcap
  have hmul := h.compact hμ (hiso.mono (by linarith)) hr hU hc hF hf hh hs
  have ht := conjugates_card S hr (w^j)
  rw [f.sparse.commuters_eq hiso hr hB hj hj'] at ht
  exact (Nat.mul_le_mul_left U.card ht).trans hmul

end Babai.Alt
end


noncomputable section
open Real Finset
namespace Babai.Lengths
variable {t : ℕ}

lemma economical (ht : 2 ≤ t) (large : 100 ≤ log (t:ℝ)) :
    ∃ (H : ℕ) (F : Finset ℕ), 0 < H ∧ 17*log (t:ℝ) ≤ H ∧ (H:ℝ) ≤ 70*log (t:ℝ) ∧
      (H:ℝ)*F.card ≤ 7*t ∧
      (∀ b ∈ F, 0 < b ∧ b ≤ 2^(12*H)*t) ∧
      ∀ a ∈ Ioc 0 t, ∃ b ∈ F, a ∣ b := by
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have lp : 0 < log (t:ℝ) := by linarith only [large]
  obtain ⟨H,hH,hlo,hhi⟩ := select_scale (L:=400*log (t:ℝ)) (by linarith only [large,log_two_high])
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hH.pos
  have lo : 17*log (t:ℝ) ≤ H := by
    linarith only [large,hhi,mul_le_mul_of_nonneg_left log_two_high hp.le]
  have hi : (H:ℝ) ≤ 70*log (t:ℝ) := by
    linarith only [lp,hlo,mul_le_mul_of_nonneg_left log_two_low hp.le]
  have ub : (H:ℝ) ≤ t := by
    have b : 0 ≤ log (t:ℝ)/3+1 := by positivity
    have e := pow_le_pow_left₀ b (add_one_le_exp _) 3
    rw [←exp_nat_mul,show ↑(3:ℕ)*(log (t:ℝ)/3)=log (t:ℝ) by push_cast;ring,Real.exp_log tp] at e
    linarith only [e,hi,lp,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) large 2) lp.le,sq_nonneg (log (t:ℝ))]
  obtain ⟨d⟩ := data_exists hH
  let F := (d.moduli t).filter fun b => 0 < b ∧ b ≤ 2^(12*H)*t
  refine ⟨H,F,hH.pos,lo,hi,?_,fun _ hb => (mem_filter.mp hb).2,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) hp.le) ?_
    have c : ((scales H t).card:ℝ) ≤ Nat.log 2 t + (1:ℝ) := by exact_mod_cast scales_card H t
    have z : 8*((scales H t).card:ℝ) ≤ H := by
      linarith only [lo,c,large,log_nat_bound (N:=t) (by omega),
        mul_le_mul_of_nonneg_left log_two_low (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 t))]
    have m : (H:ℝ)*H*(d.moduli t).card ≤ (6*H+8*((scales H t).card:ℝ))*t :=
      by exact_mod_cast d.size (Nat.cast_le.mp ub)
    apply le_of_mul_le_mul_left _ hp
    linarith only [m,mul_le_mul_of_nonneg_right z tp.le]
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_Ioc.mp ha
  obtain ⟨b,hb,hb0,hd,hb'⟩ := d.serve ha ha'
  exact ⟨b,mem_filter.mpr ⟨hb,hb0,hb'⟩,hd⟩

end Babai.Lengths
end

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}
variable {m N t q K : ℕ} {R : ℝ}

lemma short_scales (hn : 0 < n) (hL : 10^8 ≤ log (n:ℝ))
    (hm : √(n:ℝ) ≤ (m:ℝ)) (hmax : (m:ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    ∃ t q, Scales n m t q ∧ 2 ≤ t ∧ t ≤ n ∧ 2*q ≤ start n ∧
      log (n:ℝ)/100 ≤ log (t:ℝ) ∧ (q:ℝ) ≤ 101/100*log (n:ℝ) := by
  let q := ⌈log (n:ℝ)⌉₊
  have np : (0:ℝ) < n := by positivity
  have lp : 0 ≤ log (n:ℝ) := by linarith
  have lo : log (n:ℝ) ≤ q := Nat.le_ceil _
  have uq : (q:ℝ) ≤ 101/100*log (n:ℝ) := by
    have h : (q:ℝ) < log (n:ℝ) + 1 := Nat.ceil_lt_add_one lp
    linarith
  have lq : 100000 ≤ q := by
    exact_mod_cast (show (100000:ℝ) ≤ q by linarith)
  have mn : 10000*m ≤ n := rare_bound hn hL hmax
  have hq : 101*q ≤ m := by
    have a := pow_le_pow_left₀ (by positivity : 0 ≤ log (n:ℝ)/4+1)
      (add_one_le_exp _) 2
    rw [sq (exp _),← exp_add,show log (n:ℝ)/4 + log (n:ℝ)/4 =
      log (n:ℝ)*(1/2) by ring,← Real.rpow_def_of_pos np,← Real.sqrt_eq_rpow] at a
    have cap : (101:ℝ)*q ≤ m := by
      nlinarith only [a,hm,uq,mul_le_mul_of_nonneg_right hL lp,lp]
    exact_mod_cast cap
  have hs : 2*q ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    have hh := mul_le_mul_of_nonneg_right hL lp
    nlinarith only [uq,lp,hh,pow_le_pow_right₀
      (by linarith : 1 ≤ log (n:ℝ)) (by decide : (2:ℕ) ≤ 4)]
  obtain ⟨t,t1,t2,tm,tm',lg⟩ := mask_time hn (by omega : 1 ≤ q) hq (by omega) hmax
  exact ⟨t,q,⟨by omega,by omega,mn,lq,by omega,lo,tm,tm'⟩,t1,t2,hs,lg,uq⟩

namespace Family
variable (f : Family w N m)
include f

lemma few_shorter (hN : n^10000 ≤ N) (sc : Scales n (4*m) t q)
    (ht : 2 ≤ t) (tn : t ≤ n) (lt : log (n:ℝ)/10 ≤ log (t:ℝ))
    (hL : 10^8 ≤ log (n:ℝ)) (uq : (q:ℝ) ≤ 101/100*log (n:ℝ)) :
    5*(shortCycles w t).card ≤ n := by
  have p : 0 < log (t:ℝ) := Real.log_pos (by exact_mod_cast ht)
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have lp : 0 < log (n:ℝ) := by linarith only [hL]
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ltn := log_le_log tp (Nat.cast_le.mpr tn)
  obtain ⟨H,U,hp,hlo,hhi,hU,hu,hc⟩ := Lengths.economical ht (by linarith only [lt,hL])
  have zp : 0 < (H:ℝ) := Nat.cast_pos.mpr hp
  let D := ⌈900*log (n:ℝ)/(H:ℝ)⌉₊
  have d0 : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have d : 900*log (n:ℝ) ≤ (D:ℝ)*H := (div_le_iff₀ zp).mp (Nat.le_ceil _)
  have du : (D:ℝ)*H ≤ 970*log (n:ℝ) := by
    have c : (D:ℝ) < 900*log (n:ℝ)/(H:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [(lt_div_iff₀ zp).mp (show (D:ℝ)-1 < 900*log (n:ℝ)/(H:ℝ)
      by linarith only [c]),ltn,hhi]
  have z2 : log 2 ≤ 4/5 := by
    have a := Real.log_le_log (by norm_num) (show (2:ℝ) ≤ (11/10:ℝ)^8 by norm_num)
    rw [log_pow] at a
    push_cast at a
    linarith only [a,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11/10)]
  have cap : (2^(12*H)*t)^D ≤ N := by
    refine le_trans ?_ hN
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      ←log_le_log_iff (by positivity) (by positivity),log_pow,
      log_mul (by positivity) tp.ne',log_pow,log_pow]
    push_cast
    linarith only [du,lp,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) D),
      mul_le_mul_of_nonneg_left z2 (show 0 ≤ (D:ℝ)*H by positivity)]
  have hs : shortCycles w t ⊆ U.biUnion fun b => fixed (w^b) := by
    intro x hx
    obtain ⟨a,ha,div⟩ := hc _ (mem_Ioc.mpr ⟨period_pos w x,le_of_lt (mem_filter.mp hx).2⟩)
    exact mem_biUnion.mpr ⟨a,ha,mem_fixed.mpr (period_dvd.mpr div)⟩
  have ha := block_count (U:=U) (f:=fun b => fixed (w^b)) d0
    (fun T hT => f.fixed_union T (fun b hb => hu b (hT hb)) (by positivity) cap)
  have b : (D:ℝ) * (shortCycles w t).card ≤ ((D:ℝ)+U.card)*m := by
    exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card hs)).trans ha
  have hi : (t:ℝ)*(4*m) ≤ 101*(q:ℝ)*n := by exact_mod_cast sc.above
  have lo : (10000:ℝ)*(4*m) ≤ n := by exact_mod_cast sc.rare
  have bound : (U.card:ℝ)*m ≤ (D:ℝ)*n*(199/1000) := by
    apply le_of_mul_le_mul_left _ zp
    linarith only [hi,mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right uq np.le,mul_le_mul_of_nonneg_right d np.le,
      mul_pos lp np]
  rw [add_mul] at b
  have dp := Nat.cast_pos (α:=ℝ) |>.mpr d0
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left _ dp
  linarith only [b,bound,mul_le_mul_of_nonneg_left lo dp.le,mul_pos dp np]

set_option exponentiation.threshold 10000 in
lemma narrow_masked (hN : n^(10000) ≤ N) (hn : 0 < n) (hL : 10^8 ≤ log (n:ℝ))
    (hr : 0 ≤ r) (hB : ShortPowers S r w N) (h : Level S r (start n))
    (sep : Tight S (14*r)) : ThinCentralizer S w r := by
  obtain ⟨a,ha,ha',he⟩ := f.witness
  have mm := (sep _ (ball_mono (by linarith : r ≤ 14*r) (hB a ha ha'))
    (f.nontriv a ha ha')).le
  rw [he] at mm
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have nn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have root : √(n:ℝ) ≤ ↑(4*m:ℕ) := f.root_le.trans (Nat.cast_le.mpr (by omega))
  have small : (↑(4*m:ℕ):ℝ) ≤ (n:ℝ)^(99/100:ℝ) := by
    have room : 4 ≤ (n:ℝ)^(95/1000:ℝ) := by
      rw [rpow_def_of_pos np]
      exact le_trans (by linarith only [hL]) (Real.add_one_le_exp _)
    rw [Nat.cast_mul,Nat.cast_ofNat,show (99:ℝ)/100=95/1000+895/1000 by norm_num,
      Real.rpow_add np]
    exact mul_le_mul room mm (by positivity) (by positivity)
  obtain ⟨t,q,sc,ht,tn,hq,_,uq⟩ := short_scales hn hL root small
  have lt : log (n:ℝ)/10 ≤ log (t:ℝ) := by
    have a : n ≤ t*m := by
      have low : 4*n ≤ 100*q*n := Nat.mul_le_mul_right _ (by have := sc.repeats;omega)
      nlinarith only [low,sc.below]
    have b := (Nat.cast_le (α:=ℝ) |>.mpr a)
    rw [Nat.cast_mul] at b
    have y := Real.log_le_log np (b.trans (mul_le_mul_of_nonneg_left mm (Nat.cast_nonneg _)))
    rw [log_mul (by positivity) (by positivity),log_rpow np] at y
    linarith only [y,hL]
  obtain ⟨μ,hm⟩ := h.sample sc hq
  have small := f.few_shorter hN sc ht tn lt hL uq
  have cap : n^10000 ≤ N := hN
  exact f.compact hB hr ((sep.separated hn).isolated hn hL) cap small hm (Finset.Subset.refl _)

end Family

structure Narrow (S : Finset (A n)) (R : ℝ) (K : ℕ) (w : A n) (m : ℕ) : Prop where
  family : Family w (n^K) m
  powers : ShortPowers S R w (n^K)
  root : √(n:ℝ) ≤ (m:ℝ)
  images : ∀ r ≥ R, Tight S (36*r) → ∀ {t : ℕ} (T : Fin t → Fin n)
    {d : ℕ}, 0 < d → d ≤ n →
    ((listImages S (2*r) T (colour w d)).card:ℝ) ≤ 2 * exp (2*(volume S (36*r) - volume S r))
  increment : ∀ r ≥ R, Tight S (36*r) → ∀ {k : ℕ}, 1 ≤ k →
    (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) → Level S r k →
    volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r)

set_option exponentiation.threshold 10000 in
/-- The exponent K may be fixed once at 10000, independently of all other data. -/
theorem narrow_powers (hK : 10000 ≤ K) (large : 10^8 ≤ log (n:ℝ)) (hn : 0 < n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ R) (h : Level S R (start n)) :
    ∃ w m, Narrow S ((n:ℝ)^(K+10)*R) K w m := by
  have hk : 1 ≤ K := by omega
  have cap : n^(10000) ≤ n^K := Nat.pow_le_pow_right hn hK
  have init : R ≤ (n:ℝ)^(K+10)*R :=
    le_mul_of_one_le_left hr (one_le_pow₀ (Nat.one_le_cast.mpr hn))
  obtain ⟨w,m,f,pow⟩ := choose_family hk hn hL hr h
  refine ⟨w,m,f,pow,f.root_le,?_,?_⟩
  · intro r hs sep t T d hd hd'
    have r0 := hr.trans (init.trans hs)
    have ht := f.narrow_masked cap hn large (by positivity : 0 ≤ 2*r)
      (pow.mono (by linarith)) (h.radius (by linarith)) (sep.mono (by linarith))
    exact f.images (pow.mono hs) r0 (((sep.mono (by linarith)).separated hn).isolated hn large) ht T hd hd'
  intro r hs sep k hk' small lev
  have r0 := hr.trans (init.trans hs)
  have ht := f.narrow_masked cap hn large r0 (pow.mono hs) (h.radius (init.trans hs))
    (sep.mono (by linarith))
  exact f.increment (pow.mono hs) r0 (((sep.mono (by linarith)).separated hn).isolated hn large)
    ht (by linarith) hk' small lev

lemma Narrow.rich (hn : 0 < n) (c : Narrow S R K w m) (hr : R ≤ r) (sep : Tight S (36*r)) :
    Rich S r K w m :=
  ⟨c.family,c.powers.mono hr,c.root,sep.separated hn,fun T => c.images r hr sep T⟩

end Babai.Alt
end
