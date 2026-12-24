import Improved.Possibilities

/-!
# The number of relabellings that hit a positive density set
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def hits (U : Finset (Fin n)) (x : Fin n) (v : Fin m → A n) :=
  (univ.filter fun i => (v i).val x ∈ U).card

def tests (j : ℕ) := 20000*j

lemma hit_product (c : ℝ) (U : Finset (Fin n)) (x : Fin n) (v : Fin m → A n) :
    c^hits U x v = ∏ i, (if (v i).val x ∈ U then c else 1) := by
  rw [← Finset.prod_filter,prod_const]
  rfl

lemma baseline (h : Draw μ) (hu : (n:ℝ)/1000 ≤ U.card) (x : Fin n) :
    μ.mean (fun g => if g.val x ∈ U then (1:ℝ)/2 else 1) ≤ 1-1/4000 := by
  have e : (fun g : A n => if g.val x ∈ U then (1:ℝ)/2 else 1) =
      fun g => 1-1/2*bit (g.val x ∈ U) := by
    funext g;by_cases y : g.val x ∈ U <;> simp [y];norm_num
  rw [e,μ.mean_sub,μ.const,μ.scale,← Babai.Law.prob]
  have np := h.tall.pos
  have l : 1/2 ≤ 1-1/(n:ℝ) := by
    have p : 1/(n:ℝ) ≤ 1/2 := by rw [div_le_iff₀ np];linarith only [h.tall.huge]
    linarith only [p]
  have v := (mul_le_mul (div_le_div_of_nonneg_right l np.le) hu
    (by positivity) (by linarith only [show 0 ≤ (1/2:ℝ)/n by positivity,
      div_le_div_of_nonneg_right l np.le])).trans (twoMean h x U).1
  rw [show (1/2:ℝ)/n*(n/1000) = 1/2000 by field_simp;ring] at v
  linarith only [v]

lemma shrink_ge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ 1)
    (hc : (4:ℝ) ≤ 1+(m:ℝ)*c) (cb : b=1+c) (cl : -2 ≤ c) : a^m ≤ 1/4 := by
  have t : 4 ≤ b^m := hc.trans (by rw [cb];exact one_add_mul_le_pow cl m)
  have e := pow_le_one₀ (n:=m) (mul_nonneg ha hb) hab
  rw [mul_pow] at e
  have f := (mul_le_mul_of_nonneg_left t (pow_nonneg ha _)).trans e
  linarith only [f]

lemma shrink : (1-1/4000:ℝ)^20000 ≤ 1/4 :=
  shrink_ge (b:=1+1/4000) (c:=1/4000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl (by norm_num)

lemma few_hits (h : Draw μ) (hu : (n:ℝ)/1000 ≤ U.card) (x : Fin n)
    (hj : 20 ≤ j) :
    (μ.iid (tests j)).prob (fun v => hits U x v < j) ≤ 1/10000 := by
  have c := (μ.iid (tests j)).markov (P:=fun v => hits U x v < j)
    (f:=fun v => (1/2:ℝ)^hits U x v) (r:=(1/2:ℝ)^j)
    (fun _ _ => by positivity)
    (fun _ _ hj => pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le)
  let f := fun g : A n => if g.val x ∈ U then (1:ℝ)/2 else 1
  simp_rw [hit_product] at c
  rw [μ.iid_product (fun _ _g => f _g),prod_const,card_univ,Fintype.card_fin] at c
  have nn : 0 ≤ μ.mean f := μ.lower _ _ fun g _ => by unfold f;split <;> norm_num
  have l := c.trans (pow_le_pow_left₀ nn (baseline h hu x) _)
  rw [tests,pow_mul] at l
  have z := l.trans (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) shrink j)
  rw [show (1/4:ℝ) = (1/2)*(1/2) by norm_num,mul_pow] at z
  exact (le_of_mul_le_mul_left z (by positivity)).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hj).trans (by norm_num))

end Diameter250.Initial.Duo
