import Improved.Brackets

/-!
# Almost full rows and products of relations
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


lemma Caps.total_max (bnd : Caps F a) : total F ≤ n*a := by
  simpa only [card_univ,Fintype.card_fin,total] using sum_real_upper univ
    (fun x _ => bnd.out x)

lemma singleton_density (h : Draw μ) (cap : Caps F a) (_ha : 0 ≤ a)
    (full : (1-e)*n*a ≤ total F) : (1-e-1/(n:ℝ))*a ≤
      (1-1/(n:ℝ))/n*total F := by
  have np := h.tall.pos
  have t := cap.total_max
  field_simp
  linarith only [t,mul_le_mul_of_nonneg_left full np.le]

lemma spread_lower (h : Draw μ) (cap : Caps F a) (ha : 0 ≤ a)
    (full : (1-e)*n*a ≤ total F) (U : Finset (Fin n)) :
    (1-e-1/(n:ℝ)-2*U.card*a/n)*U.card*a ≤
      μ.mean (fun g => ((cover (label g F) U).card:ℝ)) := by
  apply le_trans _ (spreadMean h cap U)
  have t := mul_le_mul_of_nonneg_left (singleton_density h cap ha full)
    (Nat.cast_nonneg (α:=ℝ) U.card)
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [t]

lemma row_loss (h : Draw μ) (cap : Caps F a) (ha : 0 ≤ a)
    (full : (1-e)*n*a ≤ total F) (upper : (U.card:ℝ) ≤ b) :
    U.card*a-(e+1/(n:ℝ)+2*b*a/n)*b*a ≤
      μ.mean (fun g => ((cover (label g F) U).card:ℝ)) := by
  have np := h.tall.pos
  have bn := (Nat.cast_nonneg (α:=ℝ) U.card).trans upper
  have u := cap.total_max
  have np' : 0 ≤ e*a := by
    apply nonneg_of_mul_nonneg_right _ np
    linarith only [full,u]
  have z : 0 ≤ (e+1/(n:ℝ)+2*b*a/n)*a := by
    rw [add_mul,add_mul]
    exact add_nonneg (add_nonneg np' (by positivity)) (by positivity)
  apply le_trans _ (spread_lower h cap ha full U)
  have v : 2*U.card*a/n ≤ 2*b*a/n := by gcongr
  linarith only [mul_le_mul_of_nonneg_left upper z,
    mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (U.card:ℝ)*a)]

lemma add_factor (h : Draw μ) (cap : Caps F a) (ha : 0 ≤ a)
    (full : (1-e)*n*a ≤ total F) (jc : Caps J b) (jf : (1-c)*n*b ≤ total J) :
    ∃ g ∈ B, (1-(c+e+1/(n:ℝ)+2*b*a/n))*n*(b*a) ≤ total (joinRows J (label g F)) := by
  let z := (e+1/(n:ℝ)+2*b*a/n)*b*a
  have u : total J*a-n*z ≤ μ.mean (fun g => total (joinRows J (label g F))) := by
    unfold total joinRows
    rw [μ.linear_sum univ (fun x g => ((cover (label g F) (J x)).card:ℝ))]
    have i := sum_le_sum (s:=univ) (fun x _ =>
      row_loss h cap ha full (jc.out x))
    rw [sum_sub_distrib,←sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at i
    exact i
  obtain ⟨g,hg,t⟩ := maximum μ (fun g => total (joinRows J (label g F)))
  refine ⟨g,hg,le_trans ?_ (u.trans t)⟩
  unfold z
  linarith only [mul_le_mul_of_nonneg_right jf ha]

def diagonal (n : ℕ) : Rows n := fun x => {x}
def loops (F : Rows n) : Rows n := fun x => insert x (F x)
def cut (F : Rows n) : Rows n := fun x => (F x).erase x
def Loopless (F : Rows n) := ∀ x, x ∉ F x

lemma col_loops (F : Rows n) : col (loops F) = loops (col F) := by
  ext
  simp [loops,eq_comm]

lemma Caps.with_loops (h : Caps F a) : Caps (loops F) (a+1) := by
  have q {U : Finset (Fin n)} (x : Fin n) (t : (U.card:ℝ) ≤ a) :
      ((insert x U).card:ℝ) ≤ a+1 := by
    refine le_trans (Nat.cast_le.mpr (card_insert_le _ _)) ?_
    push_cast
    linarith
  refine ⟨fun x => q x (h.out x),?_⟩
  intro x
  rw [col_loops]
  exact q x (h.inn x)

lemma Loopless.total_insert (h : Loopless F) :
    total (loops F) = total F + n := by
  unfold total loops
  simp_rw [card_insert_of_notMem (h _),Nat.cast_add,Nat.cast_one]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma cut_total (F : Rows n) : total F-n ≤ total (cut F) := by
  have t (x : Fin n) : ((F x).card:ℝ)-1 ≤ ((cut F x).card:ℝ) := by
    rw [sub_le_iff_le_add]
    have u : F x ⊆ insert x (cut F x) := by simp [cut]
    exact (Nat.cast_le.mpr ((card_le_card u).trans (card_insert_le _ _))).trans_eq
      (by push_cast; rfl)
  have a := sum_le_sum (s:=univ) (fun x _ => t x)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  exact a

lemma Guarded.with_loops (h : Guarded S r P F J) :
    Guarded S r P (loops F) (loops J) := by
  refine ⟨fun x => insert_subset_insert _ (h.sub x),?_⟩
  intro g hg x y e
  rcases mem_insert.mp e with rfl|t
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (h.act hg t)

lemma Guarded.without_loops (h : Guarded S r P F J) :
    Guarded S r P (cut F) (cut J) := by
  refine ⟨fun x => erase_subset_erase x (h.sub x),?_⟩
  intro g hg x y e
  obtain ⟨p,q⟩ := mem_erase.mp e
  exact mem_erase.mpr ⟨g.val.injective.ne p,h.act hg q⟩

end Diameter250.Initial.Duo
