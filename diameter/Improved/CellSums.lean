import Improved.RowProduct

/-!
# The first two sums of intersection sizes
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


/-- Two separate row indices, with the same column labels. -/
def cross (F J : Rows n) (x y : Fin n) := ((F x ∩ J y).card:ℝ)

lemma cross_bits (F J : Rows n) (x y : Fin n) :
    cross F J x y = ∑ z, bit (z ∈ F x)*bit (z ∈ J y) := by
  unfold cross
  rw [←cardBits]
  simp only [mem_inter,bit_and]

lemma cross_label (g : A n) (F J : Rows n) (x y : Fin n) :
    cross (label g F) (label g J) x y = cross F J (g.val x) (g.val y) := by
  rw [cross,cross,label,label,pull_inter,pull_size]

lemma cross_nn (F J : Rows n) (x y : Fin n) : 0 ≤ cross F J x y :=
  Nat.cast_nonneg _

lemma exchange_three (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  rw [sum_comm (f := fun k i => ∑ j, f i j k)]
  exact sum_congr rfl fun i _ => sum_comm

lemma exchange_four (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  rw [exchange_three (fun i j k => ∑ l, f i j k l)]
  exact sum_congr rfl fun k _ => exchange_three (fun i j l => f i j k l)

lemma cross_sum (F J : Rows n) :
    ∑ i, ∑ j, cross F J i j = ∑ y, ((col F y).card:ℝ)*(col J y).card := by
  simp_rw [cross_bits]
  rw [exchange_three (fun i j k => bit (k ∈ F i)*bit (k ∈ J j))]
  apply sum_congr rfl
  intro y _
  rw [←cardBits,←cardBits,sum_mul]
  simp only [mul_sum,in_col]

lemma cross_square (F J : Rows n) :
    ∑ i, ∑ j, (cross F J i j)^2 =
      ∑ x, ∑ y, common (col F) x y * common (col J) x y := by
  have eq (i j : Fin n) : (cross F J i j)^2 =
      ∑ x, ∑ y, bit (x ∈ F i)*bit (x ∈ J j)*(bit (y ∈ F i)*bit (y ∈ J j)) := by
    rw [cross_bits,sq,sum_mul]
    simp only [mul_sum]
  simp_rw [eq]
  rw [exchange_four (fun i j x y =>
    bit (x ∈ F i)*bit (x ∈ J j)*(bit (y ∈ F i)*bit (y ∈ J j)))]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [common_eq,common_eq,sum_mul]
  simp only [mul_sum,in_col]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

lemma cross_le (f : Caps F a) (g : Caps J a) :
    ∑ i, ∑ j, cross F J i j ≤ n*a^2 := by
  rw [cross_sum]
  have e (x : Fin n) : ((col F x).card:ℝ)*(col J x).card ≤ a^2 := by
    rw [sq]
    exact mul_le_mul (f.inn x) (g.inn x) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (f.inn x))
  simpa only [card_univ,Fintype.card_fin] using sum_real_upper univ (fun x _ => e x)

lemma independent_mul {α β : Type*} {D : Finset α} {E : Finset β}
    (u : Babai.Law D) (v : Babai.Law E) (f : α → ℝ) (g : β → ℝ) :
    (u.independent v).mean (fun w => f w.1 * g w.2) = u.mean f * v.mean g := by
  change u.mean (fun x => v.mean (fun y => f x * g y)) = _
  simp_rw [v.scale]
  simp_rw [mul_comm _ (v.mean g),u.scale]

lemma diag_bound (h : Draw μ) (f : Caps F a) (x y : Fin n) :
    μ.mean (fun g => common (col (label g F)) x y) ≤ bit (x=y)*a+2*a^2/n := by
  simp only [label_col]
  by_cases xy : x = y
  · rw [bit_yes xy,one_mul]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply μ.cap
    intro g _
    subst y
    rw [common,inter_self]
    exact (f.flip.renamed g).out x
  rw [bit_no xy,zero_mul,zero_add]
  exact commonMean h f.flip xy

lemma cross_average (h : Draw μ) (f : Caps F a) (j : Caps J a) :
    (μ.independent μ).mean (fun w =>
        ∑ x, ∑ y, (cross (label w.1 F) (label w.2 J) x y)^2) ≤
      2*n*a^2+8*a^4 := by
  simp_rw [cross_square]
  let L (x y : Fin n) := bit (x=y)*a+2*a^2/n
  let M (x y : Fin n) := bit (x=y)*(2*a^2)+8*a^4/(n:ℝ)^2
  have u (x y : Fin n) : (μ.independent μ).mean (fun w =>
        common (col (label w.1 F)) x y * common (col (label w.2 J)) x y) ≤ M x y := by
    rw [independent_mul μ μ (fun g => common (col (label g F)) x y)
      (fun g => common (col (label g J)) x y)]
    have b : 0 ≤ μ.mean (fun g => common (col (label g J)) x y) :=
      μ.lower _ _ (fun _ _ => common_nn _ _ _)
    have c : 0 ≤ L x y := b.trans (diag_bound h j x y)
    refine (mul_le_mul (diag_bound h f x y) (diag_bound h j x y) b c).trans ?_
    unfold M
    rw [show 8*a^4/(n:ℝ)^2 = 2*(2*a^2/n)^2 by rw [div_pow];ring]
    by_cases xy : x = y
    · rw [bit_yes xy,one_mul,one_mul]
      linarith only [sq_nonneg (a-2*a^2/n)]
    rw [bit_no xy,zero_mul,zero_add,zero_mul,zero_add]
    linarith only [sq_nonneg (2*a^2/n)]
  rw [(μ.independent μ).linear_sum univ (fun x w =>
    ∑ y, common (col (label w.1 F)) x y * common (col (label w.2 J)) x y)]
  have upper : ∑ x, ∑ y, M x y = 2*n*a^2+8*a^4 := by
    have np := h.tall.pos
    have e (x : Fin n) : ∑ y, bit (x=y) = 1 := by
      simpa [eq_comm] using cardBits ({x} : Finset (Fin n))
    simp only [M,sum_add_distrib,←sum_mul,e,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,one_mul]
    field_simp
  apply le_trans _ upper.le
  apply sum_le_sum
  intro x _
  rw [(μ.independent μ).linear_sum univ (fun y w =>
    common (col (label w.1 F)) x y * common (col (label w.2 J)) x y)]
  exact sum_le_sum fun y _ => u x y

end Diameter250.Initial.Duo
