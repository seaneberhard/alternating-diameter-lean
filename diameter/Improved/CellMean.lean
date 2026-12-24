import Improved.SieveSet
import Improved.CellSums

/-!
# Two independent graphs with one more common relabelling
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


abbrev Labels (n : ℕ) := (A n × A n) × A n
def leftRows (F : Rows n) (w : Labels n) := label w.2 (label w.1.1 F)
def rightRows (F : Rows n) (w : Labels n) := label w.2 (label w.1.2 F)
def meetRows (F : Rows n) (x y : Fin n) (w : Labels n) :=
  leftRows F w x ∩ rightRows F w y
def depth (F : Rows n) (x y : Fin n) (w : Labels n) := ((meetRows F x y w).card:ℝ)
def labels (μ : Babai.Law B) := (μ.independent μ).independent μ

lemma scaled_pair (h : Draw μ) (xy : x ≠ y) (f : Fin n → Fin n → ℝ)
    (pos : ∀ u v, 0 ≤ f u v) :
    μ.mean (fun g => f (g.val x) (g.val y)) ≤
        2/(n:ℝ)^2*∑ u, ∑ v, f u v := by
  apply (h.twin xy f pos).trans
  have p := h.tall.pos
  have q : (4:ℝ) ≤ n := by linarith only [h.tall.huge]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos _ _)
  exact div_le_div_of_nonneg_right (by linarith only [(div_le_one p).mpr q]) (sq_nonneg _)

lemma depth_first (h : Draw μ) (f : Caps F a) (xy : x ≠ y) :
    (labels μ).mean (depth F x y) ≤ 2*a^2/n := by
  change (μ.independent μ).mean (fun w => μ.mean (fun g =>
    cross (label g (label w.1 F)) (label g (label w.2 F)) x y)) ≤ _
  apply (μ.independent μ).cap
  intro w _
  simp only [cross_label]
  have np := h.tall.pos
  refine (scaled_pair h xy _ (cross_nn (label w.1 F) (label w.2 F))).trans ?_
  refine (mul_le_mul_of_nonneg_left (cross_le (f.renamed w.1) (f.renamed w.2))
    (by positivity : 0 ≤ 2/(n:ℝ)^2)).trans_eq ?_
  field_simp

lemma depth_second (h : Draw μ) (f : Caps F a) (xy : x ≠ y) :
    (labels μ).mean (fun w => (depth F x y w)^2) ≤
      2/(n:ℝ)^2*(2*n*a^2+8*a^4) := by
  change (μ.independent μ).mean (fun w => μ.mean (fun g =>
    (cross (label g (label w.1 F)) (label g (label w.2 F)) x y)^2)) ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cross_average h f f)
    (by positivity : 0 ≤ 2/(n:ℝ)^2))
  rw [←(μ.independent μ).scale]
  apply (μ.independent μ).mono
  intro w _
  simp only [cross_label]
  exact scaled_pair h xy (fun u v => (cross (label w.1 F) (label w.2 F) u v)^2)
    (fun _ _ => sq_nonneg _)

abbrev Trial (n : ℕ) := Labels n × A n
def trials (μ : Babai.Law B) := (labels μ).independent μ
def cell (F : Rows n) (W : Finset (Fin n)) (x y : Fin n) (w : Trial n) :=
  meetRows F x y w.1 ∩ pull w.2 W

lemma cell_average (h : Draw μ) (f : Caps F a) (xy : x ≠ y) (W : Finset (Fin n)) :
    (trials μ).mean (fun w => ((cell F W x y w).card:ℝ)^2) ≤
      2*W.card/n * (2*a^2/n) + (2*(W.card:ℝ)^2/(n:ℝ)^2) *
        (2/(n:ℝ)^2*(2*n*a^2+8*a^4)) := by
  change (labels μ).mean (fun w => μ.mean (fun g =>
    ((meetRows F x y w ∩ pull g W).card:ℝ)^2)) ≤ _
  refine ((labels μ).mono (fun w _ => hit_square h (meetRows F x y w) W)).trans ?_
  rw [(labels μ).mean_add,(labels μ).scale,(labels μ).scale]
  exact add_le_add (mul_le_mul_of_nonneg_left (depth_first h f xy) (by positivity))
    (mul_le_mul_of_nonneg_left (depth_second h f xy) (by positivity))

lemma square_price {N K A s w : ℝ} (np : 0 < N) (kp : 1 ≤ K) (ap : 0 < A)
    (sp : 0 < s) (wp : 0 ≤ w) (eq : A*s=N) (hu : w ≤ K*s^2) (b : s^2 ≤ K*N) :
    2*w/N * (2*A^2/N) + (2*w^2/N^2) * (2/N^2*(2*N*A^2+8*A^4)) ≤ 50*K^3 := by
  have k0 : 0 ≤ K := by linarith
  have v : 2*w/N * (2*A^2/N) + (2*w^2/N^2) * (2/N^2*(2*N*A^2+8*A^4)) ≤
      2*(K*s^2)/N * (2*A^2/N) + (2*(K*s^2)^2/N^2) * (2/N^2*(2*N*A^2+8*A^4)) := by
    gcongr
  have p : s^2/N ≤ K := (div_le_iff₀ np).mpr b
  have r : 2*(K*s^2)/N * (2*A^2/N) + (2*(K*s^2)^2/N^2) *
      (2/N^2*(2*N*A^2+8*A^4)) = 4*K+8*K^2*(s^2/N)+32*K^2 := by
    rw [←eq]
    field_simp
    ring
  rw [r] at v
  linarith only [v,mul_le_mul_of_nonneg_left p (sq_nonneg K),
    pow_le_pow_right₀ kp (by decide : (2:ℕ) ≤ 3),le_self_pow₀ kp (by decide : (3:ℕ) ≠ 0),
    pow_nonneg k0 3]

lemma cell_moment {K : ℝ} (h : Draw μ) (f : Caps F a) (xy : x ≠ y)
    (kp : 1 ≤ K) (ap : 0 < a) (sp : 0 < s) (eq : a*s=n)
    (hu : (W.card:ℝ) ≤ K*s^2) (b : s^2 ≤ K*n) :
    (trials μ).mean (fun w => ((cell F W x y w).card:ℝ)^2) ≤ 50*K^3 :=
  (cell_average h f xy W).trans
    (square_price h.tall.pos kp ap sp (Nat.cast_nonneg _) eq hu b)

end Diameter250.Initial.Duo
