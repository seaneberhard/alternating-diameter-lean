import Reduction.Transpositions.Count

/-!
# One shortfall forces a square-root fixed set and full tuple ranks
-/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Seed
open Boot

variable {n k d t i j u m K : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B} {g v : A n} {F T U O D : Finset (Fin n)}
  {Y Z : Finset (A n)} {p q : ℕ}

variable {E : ℝ}

/-- The strength of a supply concerns every subfamily as well as the whole set. -/
structure Half (Y : Finset (A n)) (F : Finset (Fin n)) (k : ℕ) : Prop where
  ne : Y.Nonempty
  maps : ∀ v ∈ Y, ∀ x ∈ F, v.val x ∈ F
  lower : 49*log (n:ℝ) ≤ 100*log (F.card:ℝ)
  upper : 100*log (F.card:ℝ) ≤ 51*log (n:ℝ)
  robust : ∀ Z ⊆ Y, Z.Nonempty → ∀ T : Finset (Fin n), T.card = k →
    log (Z.card:ℝ) + (1-1/10^10)*k*log (F.card:ℝ) ≤
      log (Y.card:ℝ)+log (rank T Z:ℝ)

namespace Shortfall
variable (e : Shortfall S r k E)
include e

lemma fits (lb : 49*log (n:ℝ) ≤ 100*log (m:ℝ)) : 1000000*k < m :=
  (Nat.mul_le_mul_left _ (le_max_left k _)).trans_lt
    (e.parent.fits (by linarith only [lb,e.toLarge.plus]))

lemma fixed_lower (hg : g ∈ ball S r) (many : n < 4*(moved g).card)
    (sq : g^2 = 1) (cnt : t ≤ (fixed g).card) (le : t ≤ k)
    (pay : 10^4*E ≤ t*log (n:ℝ)) :
    49*log (n:ℝ) ≤ 100*log ((fixed g).card:ℝ) := by
  have pp : 0 < (t:ℝ) := by
    by_contra! h
    linarith only [pay,e.ls,e.toLarge.plus,mul_nonpos_of_nonpos_of_nonneg h e.toLarge.plus.le]
  have lb := e.lower hg many sq
  have ub := e.upper (long_prime Nat.prime_two sq) many (by decide) (by decide)
    cnt le (lt_of_lt_of_le (Nat.cast_pos.mp pp) cnt)
  rw [Nat.cast_ofNat] at ub
  apply le_of_mul_le_mul_left _ pp
  linarith only [lb,ub,pay,mul_pos pp e.toLarge.plus]

theorem half (hg : g ∈ ball S r) (many : n < 4*(moved g).card)
    (sq : g^2 = 1) (cnt : t ≤ (fixed g).card) (le : t ≤ k)
    (pay : 10^4*E ≤ t*log (n:ℝ)) (paid : 10^15*E ≤ k*log (n:ℝ)) :
    Half (commuters S (6*r) g) (fixed g) k := by
  have lb := e.fixed_lower hg many sq cnt le pay
  have f := e.fits lb
  have km := e.min
  have w := e.wide
  have p := e.rpos
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have np := e.toLarge.plus
  have fixed := (e.log_fixed hg).resolve_right (by omega)
  refine ⟨commuters_ne _ _ _,?_,lb,?_,?_⟩
  · intro v hv x hx
    have c := congrArg (fun z : A n => z.val x) (mem_commuters.mp hv).2
    change v.val (g.val x) = g.val (v.val x) at c
    exact mem_fixed.mpr (c.symm.trans (congrArg v.val (mem_fixed.mp hx)))
  · have u := e.upper (long_prime Nat.prime_two sq) many (by decide) (by decide)
      (a:=0) (Nat.zero_le _) (Nat.zero_le _) (by omega)
    rw [Nat.cast_zero,zero_mul,zero_add,sub_zero,Nat.cast_ofNat] at u
    apply le_of_mul_le_mul_left _ kp
    linarith only [fixed,u,paid,mul_pos kp np]
  intro Z sub ne T tc
  have u : Z.card*n.descFactorial k ≤ (ball S (8*r)).card * rank T Z := by
    have h := rank_mul p.le (s:=6*r) (by positivity) e.law
      (T:=T) (by omega) tc.le (fun _ hv => (mem_commuters.mp (sub hv)).1) ne
    rw [tc] at h
    exact h.trans (Nat.mul_le_mul_right _ (card_le_card (ball_mono (by linarith))))
  have h := log_product (Finset.card_pos.mpr ne) (Nat.descFactorial_pos.mpr (by omega)) u
  have lv := e.lowvol
  unfold volume at lv
  linarith only [fixed,lv,e.ks,h,log_desc (by omega : 0 < k) (by omega : 2*k ≤ n),
    paid,mul_le_mul_of_nonneg_left lb kp.le,mul_pos kp np]

end Shortfall

end Babai.Alt.Seed
