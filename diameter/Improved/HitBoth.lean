import Improved.CellMean

/-!
# Covering by two families of rows
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


def front (F : Rows n) (U : Finset (Fin n)) (g : A n) := cover (label g F) U
def chance (μ : Babai.Law B) (F : Rows n) (U : Finset (Fin n)) (x : Fin n) :=
  μ.prob (fun g => x ∈ front F U g)

lemma sum_chance (μ : Babai.Law B) (F : Rows n) (U : Finset (Fin n)) :
    ∑ x, chance μ F U x = μ.mean (fun g => ((front F U g).card:ℝ)) := by
  simp only [chance,Babai.Law.prob]
  rw [← μ.linear_sum univ (fun x g => bit (x ∈ front F U g))]
  simp only [cardBits]

lemma chance_upper (h : Draw μ) (f : Caps F a) (loops : Loopless F) (ap : 0 < a)
    (U : Finset (Fin n)) (x : Fin n) :
    chance μ F U x ≤ 101/100*(U.card*a/n) := by
  have np := h.tall.pos
  have k : (400:ℝ) ≤ n := by linarith only [h.tall.huge]
  have l : 1+4/(n:ℝ) ≤ 101/100 := by
    rw [←le_sub_iff_add_le',div_le_iff₀ np]
    linarith
  have r : ∀ i ∈ U, μ.prob (fun g => g.val x ∈ F (g.val i)) ≤ 101/100*(a/n) := by
    intro i _
    by_cases eq : i=x
    · subst i
      rw [Babai.Law.prob]
      exact μ.cap _ _ (fun g _ => by rw [bit_no (loops _)]; positivity)
    refine (edgeMean h eq F).trans ?_
    refine (mul_le_mul_of_nonneg_left f.total_max (by positivity :
      0 ≤ (1+4/(n:ℝ))/(n:ℝ)^2)).trans ?_
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l (sq_nonneg _))
      (by positivity : 0 ≤ (n:ℝ)*a)).trans_eq ?_
    field_simp
  exact (μ.union_bound U _ (fun _ _ hx => by
    simpa only [front,in_cover,in_label] using hx) r).trans_eq (by ring)

lemma chance_lower (h : Draw μ) (f : Caps F a)
    (full : (1-1/100:ℝ)*n*a ≤ total F)
    (ap : 0 < a) (small : U.card*a/n ≤ (1:ℝ)/100) :
    95/100*(U.card*a) ≤ ∑ x, chance μ F U x := by
  rw [sum_chance]
  have np := h.tall.pos
  have k : (100:ℝ) ≤ n := by linarith only [h.tall.huge]
  have one : 1/(n:ℝ) ≤ 1/100 := (div_le_iff₀ np).mpr (by linarith)
  apply le_trans _ (spread_lower h f ap.le full U)
  rw [←mul_assoc]
  gcongr
  rw [mul_assoc 2, mul_div_assoc]
  linarith only [small,one]

lemma chance_pair (μ : Babai.Law B) (F : Rows n) (U V : Finset (Fin n)) :
    (μ.independent μ).mean (fun w =>
      ((front F U w.1 ∩ front F V w.2).card:ℝ)) =
      ∑ x, chance μ F U x * chance μ F V x := by
  have e (w : A n × A n) :
      ((front F U w.1 ∩ front F V w.2).card:ℝ) =
      ∑ x, bit (x ∈ front F U w.1)*bit (x ∈ front F V w.2) := by
    rw [←cardBits]
    simp only [mem_inter,bit_and]
  simp_rw [e]
  rw [(μ.independent μ).linear_sum univ (fun x w =>
    bit (x ∈ front F U w.1)*bit (x ∈ front F V w.2))]
  exact sum_congr rfl fun x _ =>
    independent_mul μ μ (fun g => bit (x ∈ front F U g)) (fun g => bit (x ∈ front F V g))

lemma product_lower {u v N : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v) (np : 0 ≤ N)
    {f g : Fin n → ℝ} (Nn : N = n)
    (m : 95/100*u ≤ ∑ i, f i) (m' : 95/100*v ≤ ∑ i, g i)
    (b : ∀ i, f i ≤ 101/100*(u/N)) (b' : ∀ i, g i ≤ 101/100*(v/N)) :
    u*v/(2*N) ≤ ∑ i, f i*g i := by
  let p := 101/100*(u/N)
  let q := 101/100*(v/N)
  have hi (i : Fin n) : q*f i+p*g i-p*q ≤ f i*g i := by
    have a : f i ≤ p := b i
    have c : g i ≤ q := b' i
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]
  have z := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Nn] at z
  have a := mul_le_mul_of_nonneg_left m (show 0 ≤ q by unfold q;positivity)
  have c := mul_le_mul_of_nonneg_left m' (show 0 ≤ p by unfold p;positivity)
  apply le_trans _ z
  refine le_trans ?_ (sub_le_sub (add_le_add a c) le_rfl)
  unfold p q
  rcases np.eq_or_lt with rfl|np
  · simp
  field_simp
  linarith only [mul_nonneg up vp]

lemma double_cover (h : Draw μ) (f : Caps F a) (loops : Loopless F)
    (full : (1-1/100:ℝ)*n*a ≤ total F)
    (ap : 0 < a) (su : U.card*a/n ≤ (1:ℝ)/100) (sv : V.card*a/n ≤ (1:ℝ)/100) :
    U.card*a*(V.card*a)/(2*n) ≤
      (μ.independent μ).mean (fun w => ((front F U w.1 ∩ front F V w.2).card:ℝ)) := by
  rw [chance_pair]
  exact product_lower (by positivity) (by positivity) h.tall.pos.le rfl
    (chance_lower h f full ap su) (chance_lower h f full ap sv)
    (chance_upper h f loops ap U) (chance_upper h f loops ap V)

end Diameter250.Initial.Duo
