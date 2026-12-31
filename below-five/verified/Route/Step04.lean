import Route.Step03

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Improved, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Improved/Duet.lean -/
/-!
# Tests on at most two letters
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


/-- The only randomness needed in the construction. -/
structure Draw (μ : Babai.Law B) : Prop where
  tall : Tall n
  one : ∀ x y : Fin n, (1-1/(n:ℝ))/n ≤ μ.prob (fun g => g.val x = y) ∧
    μ.prob (fun g => g.val x = y) ≤ (1+1/(n:ℝ))/n
  two : ∀ {x y : Fin n}, x ≠ y → ∀ u v : Fin n,
    μ.prob (fun g => g.val x = u ∧ g.val y = v) ≤ (1+4/(n:ℝ))/(n:ℝ)^2

def pointTuple (x : Fin n) : Tuples n 1 :=
  ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩

lemma point_event (x y : Fin n) (g : A n) :
    g • pointTuple x = pointTuple y ↔ g.val x = y := by
  constructor
  · exact fun h => congrArg (fun u : Tuples n 1 => u 0) h
  intro h
  exact Function.Embedding.ext fun _ => h

theorem draw_of_level (hn : Tall n) (h : Level S r 2) :
    ∃ μ : Babai.Law (ball S r), Draw μ := by
  obtain ⟨room,μ,mix⟩ := h
  have np := hn.pos
  have n2 : (2:ℝ) ≤ n := by linarith only [hn.huge]
  have eps : precision n 2 ≤ 1/(n:ℝ) := by
    rw [precision,one_div]
    exact inv_anti₀ np (le_self_pow₀ hn.one.le (by decide))
  refine ⟨μ,hn,?_,?_⟩
  · intro x y
    have a := abs_le.mp (Babai.Law.mixes_iff.mp (marginal mix room (by decide : 1 ≤ 2))
      (pointTuple x) (pointTuple y))
    have same : (fun g : A n => if g • pointTuple x = pointTuple y then (1:ℝ) else 0) =
        fun g => bit (g.val x = y) := by
      funext g
      by_cases p : g.val x = y <;> simp [point_event,p]
    erw [same,tuple_card,Nat.descFactorial_one] at a
    unfold Babai.Law.prob
    simp only [div_eq_mul_inv,one_mul] at *
    have b := mul_le_mul_of_nonneg_right eps (inv_nonneg.mpr np.le)
    constructor <;> linarith only [a.1,a.2,b]
  intro x y hxy u v
  by_cases uv : u = v
  · subst v
    have zero : μ.prob (fun g => g.val x = u ∧ g.val y = u) = 0 := by
      rw [Babai.Law.prob,← μ.const 0]
      exact μ.congr fun g _ => bit_no fun p => hxy (g.val.injective (p.1.trans p.2.symm))
    rw [zero]
    positivity
  have a := (abs_le.mp (Babai.Law.mixes_iff.mp mix (pair x y hxy) (pair u v uv))).2
  have same : (fun g : A n => if g • pair x y hxy = pair u v uv then (1:ℝ) else 0) =
      fun g => bit (g.val x = u ∧ g.val y = v) := by
    funext g
    by_cases p : g.val x = u ∧ g.val y = v <;> simp only [pair_eq,bit] <;> simp [p]
  erw [same,tuple_card,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,
    Nat.cast_sub (by have := hn.size; omega),Nat.cast_one] at a
  have hm : 0 < (n:ℝ)-1 := by linarith
  have c : 0 < ((n:ℝ)-1)*n := by positivity
  refine le_trans (b := (1+1/(n:ℝ))/(((n:ℝ)-1)*n)) ?_ ?_
  · unfold Babai.Law.prob
    rw [div_eq_mul_inv]
    linarith only [a,mul_le_mul_of_nonneg_right eps (inv_nonneg.mpr c.le)]
  field_simp
  linarith only [n2]

lemma cardBits {α : Type*} [Fintype α] (E : Finset α) :
    ∑ x, bit (x ∈ E) = (E.card:ℝ) := by
  rw [bit_sum]
  simp

lemma cardWithin {α : Type*} (D E : Finset α) [DecidableEq α] :
    ∑ x ∈ D, bit (x ∈ E) = ((D ∩ E).card:ℝ) := by
  rw [bit_sum]
  congr 2

lemma sum_real_upper {α : Type*} (E : Finset α) {f : α → ℝ}
    (h : ∀ x ∈ E, f x ≤ a) : ∑ x ∈ E, f x ≤ E.card*a := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

lemma sum_real_lower {α : Type*} (E : Finset α) {f : α → ℝ}
    (h : ∀ x ∈ E, a ≤ f x) : E.card*a ≤ ∑ x ∈ E, f x := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

namespace Draw
variable (h : Draw μ)
include h

lemma pick (x : Fin n) (f : Fin n → ℝ) (pos : ∀ u, 0 ≤ f u) :
    (1-1/(n:ℝ))/n * ∑ u, f u ≤ μ.mean (fun g => f (g.val x)) ∧
    μ.mean (fun g => f (g.val x)) ≤ (1+1/(n:ℝ))/n * ∑ u, f u := by
  have a : μ.mean (fun g => f (g.val x)) =
      ∑ u, f u * μ.prob (fun g => g.val x = u) := by
    simp only [Babai.Law.prob, ← μ.scale]
    rw [← μ.linear_sum _ (fun u g => f u * bit (g.val x = u))]
    apply μ.congr
    intro g _
    simp [bit]
  rw [a,mul_sum,mul_sum]
  constructor
  · exact sum_le_sum fun i _ => (mul_comm ..).le.trans
      (mul_le_mul_of_nonneg_left (h.one x i).1 (pos i))
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (h.one x i).2 (pos i)).trans_eq
    (mul_comm ..)

lemma twin (xy : x ≠ y) (f : Fin n → Fin n → ℝ) (pos : ∀ u v, 0 ≤ f u v) :
    μ.mean (fun g => f (g.val x) (g.val y)) ≤ (1+4/(n:ℝ))/(n:ℝ)^2 * ∑ u, ∑ v, f u v := by
  have a : μ.mean (fun g => f (g.val x) (g.val y)) =
      ∑ u, ∑ v, f u v * μ.prob (fun g => g.val x = u ∧ g.val y = v) := by
    have eq (g : A n) : f (g.val x) (g.val y) =
        ∑ u, ∑ v, f u v * bit (g.val x = u ∧ g.val y = v) := by
      rw [sum_eq_single (g.val x)]
      · simp [bit]
      · intro u _ ne
        exact (sum_eq_zero fun v _ => by rw [bit_no fun w => ne w.1.symm,mul_zero])
      · simp
    simp_rw [eq]
    rw [μ.linear_sum univ (fun u g => ∑ v, f u v * bit (g.val x = u ∧ g.val y = v))]
    apply sum_congr rfl
    intro u _
    rw [μ.linear_sum univ (fun v g => f u v * bit (g.val x = u ∧ g.val y = v))]
    simp only [μ.scale,Babai.Law.prob]
  rw [a,mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  exact sum_le_sum fun v _ => (mul_le_mul_of_nonneg_left (h.two xy u v)
    (pos u v)).trans_eq (mul_comm ..)

end Draw

end Diameter250.Initial.Duo
end

/- Improved/Incidence.lean -/
/-!
# Counting incidences and relabelling rows
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


abbrev Rows (n : ℕ) := Fin n → Finset (Fin n)
variable {F F' J J' : Rows n}

def total (F : Rows n) := ∑ x, ((F x).card:ℝ)
def col (F : Rows n) : Rows n := fun y => univ.filter fun x => y ∈ F x
def pull (g : A n) (X : Finset (Fin n)) := univ.filter fun x => g.val x ∈ X
def label (g : A n) (F : Rows n) : Rows n := fun x => pull g (F (g.val x))
def cover (F : Rows n) (X : Finset (Fin n)) := X.biUnion F
def common (F : Rows n) (x y : Fin n) := ((F x ∩ F y).card:ℝ)

@[simp] lemma in_col : x ∈ col F y ↔ y ∈ F x := by simp [col]
@[simp] lemma in_pull : x ∈ pull g U ↔ g.val x ∈ U := by simp [pull]
@[simp] lemma in_label : x ∈ label g F y ↔ g.val x ∈ F (g.val y) := in_pull
@[simp] lemma in_cover : x ∈ cover F U ↔ ∃ i ∈ U, x ∈ F i := mem_biUnion
@[simp] lemma col_col : col (col F) = F := by ext; simp
@[simp] lemma label_col : col (label g F) = label g (col F) := by ext; simp

lemma pull_eq (g : A n) (U : Finset (Fin n)) : pull g U = U.image g.val.symm := by
  ext x
  rw [in_pull,mem_image]
  exact ⟨fun h => ⟨_,h,g.val.symm_apply_apply x⟩,fun ⟨y,hy,e⟩ => by
    rw [←e,g.val.apply_symm_apply]; exact hy⟩

@[simp] lemma pull_size (g : A n) (U : Finset (Fin n)) :
    (pull g U).card = U.card := by
  rw [pull_eq,card_image_of_injective _ g.val.symm.injective]

lemma pull_inter (g : A n) (U V : Finset (Fin n)) :
    pull g U ∩ pull g V = pull g (U ∩ V) := by ext; simp

lemma pull_cover (g : A n) (F : Rows n) (U : Finset (Fin n)) :
    cover (label g F) U = pull g (cover F (U.image g.val)) := by
  ext x
  simp

lemma common_label (g : A n) (F : Rows n) (x y : Fin n) :
    common (label g F) x y = common F (g.val x) (g.val y) := by
  rw [common,common,label,label,pull_inter,pull_size]

lemma pull_subset (g : A n) (h : U ⊆ V) : pull g U ⊆ pull g V :=
  fun _ hi => in_pull.mpr (h (in_pull.mp hi))

lemma label_sub (g : A n) (h : F ≤ J) : label g F ≤ label g J :=
  fun _ => pull_subset g (h _)

lemma cover_sub (h : F ≤ J) (inc : U ⊆ V) : cover F U ⊆ cover J V := by
  intro i hi
  obtain ⟨x,hx,he⟩ := in_cover.mp hi
  exact in_cover.mpr ⟨x,inc hx,h _ he⟩

lemma common_eq (F : Rows n) (x y : Fin n) :
    common F x y = ∑ z, bit (z ∈ F x) * bit (z ∈ F y) := by
  unfold common
  rw [←cardBits]
  simp only [mem_inter,bit_and]

lemma common_nn (F : Rows n) (x y : Fin n) : 0 ≤ common F x y := Nat.cast_nonneg _

lemma card_sum_square {α : Type*} [Fintype α] (F : α → Finset (Fin n)) :
    ∑ i, ∑ j, ((F i ∩ F j).card:ℝ) =
      ∑ y, ((univ.filter fun i => y ∈ F i).card:ℝ)^2 := by
  have one (i j : α) : ((F i ∩ F j).card:ℝ) = ∑ y, bit (y ∈ F i) * bit (y ∈ F j) := by
    rw [←cardBits]
    simp only [mem_inter,bit_and]
  have pair (y : Fin n) :
      ((univ.filter fun i => y ∈ F i).card:ℝ)^2 =
      ∑ i, ∑ j, bit (y ∈ F i)*bit (y ∈ F j) := by
    rw [←bit_sum,sq,sum_mul]
    simp only [mul_sum]
  simp_rw [one,pair]
  rw [sum_comm (s := univ) (t := univ) (f := fun y i => ∑ j, bit (y ∈ F i)*bit (y ∈ F j))]
  exact sum_congr rfl fun _ _ => sum_comm

lemma total_col (F : Rows n) : total (col F) = total F := by
  unfold total
  simp_rw [←cardBits,in_col]
  exact sum_comm

structure Caps (F : Rows n) (a : ℝ) : Prop where
  out : ∀ x, ((F x).card:ℝ) ≤ a
  inn : ∀ x, ((col F x).card:ℝ) ≤ a

namespace Caps
variable (bnd : Caps F a)
include bnd

lemma flip : Caps (col F) a := ⟨bnd.inn,by rw [col_col]; exact bnd.out⟩
lemma down (sub : J ≤ F) : Caps J a := by
  constructor
  · exact fun x => (Nat.cast_le.mpr (card_le_card (sub x))).trans (bnd.out x)
  intro y
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (bnd.inn y)
  exact fun _ hi => in_col.mpr (sub _ (in_col.mp hi))

lemma renamed (g : A n) : Caps (label g F) a := by
  constructor
  · intro x; rw [label,pull_size]; exact bnd.out _
  intro x; rw [label_col,label,pull_size]; exact bnd.inn _

lemma price (U : Finset (Fin n)) : ((cover F U).card:ℝ) ≤ U.card*a := by
  refine le_trans (Nat.cast_le.mpr (card_biUnion_le (s:=U) (t:=F))) ?_
  rw [Nat.cast_sum]
  exact sum_real_upper U (fun i _ => bnd.out i)

lemma common_sum : ∑ x, ∑ y, common F x y ≤ n*a^2 := by
  unfold common
  rw [card_sum_square]
  simpa only [card_univ,Fintype.card_fin,col] using! sum_real_upper univ
    (fun y _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (bnd.inn y) 2)

end Caps

end Diameter250.Initial.Duo
end

/- Improved/UnionBound.lean -/
/-!
# A two-letter estimate for taking neighbours
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


lemma cover_overlap (F : Rows n) (U : Finset (Fin n)) (x : Fin n) :
    ((F x ∩ cover F U).card:ℝ) ≤ ∑ y ∈ U, common F x y := by
  have eq : F x ∩ cover F U = U.biUnion fun y => F x ∩ F y := by
    ext z
    simp only [mem_inter,in_cover,mem_biUnion]
    aesop
  rw [eq]
  exact le_trans (Nat.cast_le.mpr card_biUnion_le) (by rw [Nat.cast_sum]; exact le_rfl)

lemma row_union (F : Rows n) (U : Finset (Fin n)) :
    ∑ x ∈ U, ((F x).card:ℝ) ≤ ((cover F U).card:ℝ)+
      ∑ x ∈ U, ∑ y ∈ U.erase x, common F x y := by
  induction U using Finset.induction_on with
  | empty => simp [cover]
  | @insert x U hx ih =>
    have e : cover F (insert x U) = F x ∪ cover F U := by
      simp only [cover,biUnion_insert]
    have c := Nat.cast_inj (R:=ℝ) |>.mpr (card_union_add_card_inter (F x) (cover F U))
    simp only [Nat.cast_add] at c
    have u : ∑ i ∈ U, ∑ y ∈ U.erase i, common F i y ≤
        ∑ i ∈ U, ∑ y ∈ (insert x U).erase i, common F i y := by
      apply sum_le_sum
      intro i _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (subset_insert _ _))
        (fun y _ _ => common_nn F i y)
    rw [sum_insert hx,sum_insert hx,e,erase_insert hx]
    linarith only [c,ih,u,cover_overlap F U x]

lemma twoMean (h : Draw μ) (x : Fin n) (U : Finset (Fin n)) :
    (1-1/(n:ℝ))/n*U.card ≤ μ.prob (fun g => g.val x ∈ U) ∧
      μ.prob (fun g => g.val x ∈ U) ≤ (1+1/(n:ℝ))/n*U.card := by
  simpa only [cardBits,Babai.Law.prob] using
    h.pick x (fun y => bit (y ∈ U)) (fun _ => bit_pos _)

lemma pairMean (h : Draw μ) (xy : x ≠ y) (U V : Finset (Fin n)) :
    μ.prob (fun g => g.val x ∈ U ∧ g.val y ∈ V) ≤
      (1+4/(n:ℝ))/(n:ℝ)^2*(U.card*V.card) := by
  have e := h.twin xy (fun u v => bit (u ∈ U) * bit (v ∈ V))
    (fun _ _ => mul_nonneg (bit_pos _) (bit_pos _))
  simp only [←mul_sum,←sum_mul,cardBits] at e
  simpa only [Babai.Law.prob,bit_and] using e

lemma edgeMean (h : Draw μ) (xy : x ≠ y) (F : Rows n) :
    μ.prob (fun g => g.val y ∈ F (g.val x)) ≤ (1+4/(n:ℝ))/(n:ℝ)^2*total F := by
  simpa only [Babai.Law.prob,cardBits,total] using
    h.twin xy (fun u v => bit (v ∈ F u)) (fun _ _ => bit_pos _)

lemma commonMean (h : Draw μ) (cF : Caps F a) (xy : x ≠ y) :
    μ.mean (fun g => common (label g F) x y) ≤ 2*a^2/n := by
  simp only [common_label]
  have np := h.tall.pos
  have q : (4:ℝ) ≤ n := by linarith only [h.tall.huge]
  refine (h.twin xy (common F) (common_nn F)).trans ?_
  apply (mul_le_mul_of_nonneg_left cF.common_sum (by positivity :
    0 ≤ (1+4/(n:ℝ))/(n:ℝ)^2)).trans
  have c : 1+4/(n:ℝ) ≤ 2 := by rw [add_comm];linarith only [(div_le_one np).mpr q]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right c (sq_nonneg _))
    (by positivity : 0 ≤ (n:ℝ)*a^2)).trans_eq ?_
  field_simp

lemma spreadMean (h : Draw μ) (cF : Caps F a) (U : Finset (Fin n)) :
    U.card*((1-1/(n:ℝ))/n*total F) - (U.card:ℝ)^2*(2*a^2/n) ≤
      μ.mean (fun g => ((cover (label g F) U).card:ℝ)) := by
  have b := μ.mono (fun g _ => row_union (label g F) U)
  rw [μ.mean_add, μ.linear_sum U (fun x g => ((label g F x).card:ℝ)),
    μ.linear_sum U (fun x g => ∑ y ∈ U.erase x, common (label g F) x y)] at b
  have p : U.card*((1-1/(n:ℝ))/n*total F) ≤
      ∑ x ∈ U, μ.mean (fun g => ((label g F x).card:ℝ)) := by
    apply sum_real_lower
    intro x _
    simp only [label,pull_size]
    exact (h.pick x (fun z => ((F z).card:ℝ)) (fun z => Nat.cast_nonneg _)).1
  have q : ∑ x ∈ U, μ.mean (fun g => ∑ y ∈ U.erase x, common (label g F) x y) ≤
      (U.card:ℝ)^2*(2*a^2/n) := by
    rw [sq,mul_assoc]
    apply sum_real_upper
    intro x _
    rw [μ.linear_sum _ (fun y g => common (label g F) x y)]
    refine (sum_real_upper _ (fun y hy => commonMean h cF
      (Ne.symm (mem_erase.mp hy).1))).trans ?_
    gcongr
    exact erase_subset _ _
  linarith only [b,p,q]

end Diameter250.Initial.Duo
end

/- Improved/Brackets.lean -/
/-!
# Pins needed to preserve a lower and an upper set
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


/-- The permutations on which the pins impose a constraint. -/
def Allowed (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (g : A n) : Prop :=
  g ∈ ball S r ∧ Pins g T

lemma Allowed.mono (h : Allowed S r T g) (a : r ≤ s) (b : P ⊆ T) :
    Allowed S s P g := ⟨ball_mono a h.1,fun x p => h.2 x (b p)⟩

lemma Allowed.turn (h : Allowed S s (pull σ T) g) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : σ ∈ ball S r) (a : s+2*r ≤ t) :
    Allowed S t T (σ*g*σ⁻¹) := by
  refine ⟨ball_mono a (conjugate_length hs hr h.1 hw),?_⟩
  intro x hx
  change σ.val (g.val (σ.val.symm x)) = x
  rw [h.2 _ (by rw [pull_eq]; exact mem_image_of_mem _ hx),σ.val.apply_symm_apply]

lemma turn_letter (σ g : A n) (x : Fin n) :
    (σ*g*σ⁻¹).val (σ.val x) = σ.val (g.val x) := by
  change σ.val (g.val (σ.val.symm (σ.val x))) = _
  rw [σ.val.symm_apply_apply]

lemma pin_union (P Q : Finset (Fin n)) (a : (P.card:ℝ) ≤ r)
    (b : (Q.card:ℝ) ≤ s) : ((P ∪ Q).card:ℝ) ≤ r+s :=
  (Nat.cast_le.mpr (card_union_le _ _)).trans (by rw [Nat.cast_add]; exact add_le_add a b)

structure Guard (S : Finset (A n)) (r : ℝ) (P U V : Finset (Fin n)) : Prop where
  sub : U ⊆ V
  act : ∀ {g}, Allowed S r P g → ∀ {x}, x ∈ U → g.val x ∈ V

structure Guarded (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) (F J : Rows n) : Prop where
  sub : F ≤ J
  act : ∀ {g}, Allowed S r P g → ∀ {x y}, y ∈ F x → g.val y ∈ J (g.val x)

lemma guard_all : Guard S r ∅ univ univ := ⟨le_rfl,fun {_} _ {_} _ => mem_univ _⟩

lemma guard_start (x : Fin n) : Guard S r {x} {x} {x} := by
  refine ⟨le_rfl,?_⟩
  intro g hg y hy
  rw [mem_singleton.mp hy,hg.2 x (mem_singleton_self _)]
  exact mem_singleton_self _

lemma Guard.down (h : Guard S r P U V) (l : s ≤ r) : Guard S s P U V :=
  ⟨h.sub,fun b => h.act (b.mono l Subset.rfl)⟩

lemma Guarded.down (h : Guarded S r P F J) (l : s ≤ r) : Guarded S s P F J :=
  ⟨h.sub,fun b => h.act (b.mono l Subset.rfl)⟩

lemma Guard.move (h : Guard S t P U V) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : σ ∈ ball S r) (a : s+2*r ≤ t) :
    Guard S s (pull σ P) (pull σ U) (pull σ V) := by
  refine ⟨pull_subset σ h.sub,?_⟩
  intro g hg x hx
  have f := h.act (hg.turn hr hs hw a) (in_pull.mp hx)
  rwa [turn_letter,←in_pull] at f

lemma Guarded.move (h : Guarded S t P F J) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : σ ∈ ball S r) (a : s+2*r ≤ t) :
    Guarded S s (pull σ P) (label σ F) (label σ J) := by
  refine ⟨label_sub σ h.sub,?_⟩
  intro g hg x y hx
  have f := h.act (hg.turn hr hs hw a) (in_label.mp hx)
  rwa [turn_letter,turn_letter,←in_label] at f

lemma Guard.meet (h : Guard S r P U V) (e : Guard S r Q W Y) :
    Guard S r (P ∪ Q) (U ∩ W) (V ∩ Y) := by
  refine ⟨inter_subset_inter h.sub e.sub,?_⟩
  intro g hg x hx
  obtain ⟨a,b⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨h.act (hg.mono le_rfl subset_union_left) a,
    e.act (hg.mono le_rfl subset_union_right) b⟩

lemma Guard.step (h : Guard S r P U V) (e : Guarded S r Q F J) :
    Guard S r (P ∪ Q) (cover F U) (cover J V) := by
  refine ⟨cover_sub e.sub h.sub,?_⟩
  intro g hg x hx
  obtain ⟨z,hz,hx⟩ := in_cover.mp hx
  exact in_cover.mpr ⟨_,h.act (hg.mono le_rfl subset_union_left) hz,
    e.act (hg.mono le_rfl subset_union_right) hx⟩

lemma Guarded.row (h : Guarded S r P F J) (x : Fin n) :
    Guard S r (insert x P) (F x) (J x) := by
  refine ⟨h.sub x,?_⟩
  intro g hg y hy
  have a := h.act (hg.mono le_rfl (subset_insert _ _)) hy
  rwa [hg.2 x (mem_insert_self _ _)] at a

def joinRows (F J : Rows n) : Rows n := fun x => cover J (F x)

lemma Guarded.join (h : Guarded S r P F J) (e : Guarded S r Q F' J') :
    Guarded S r (P ∪ Q) (joinRows F F') (joinRows J J') := by
  refine ⟨fun x => cover_sub e.sub (h.sub x),?_⟩
  intro g hg x y hy
  obtain ⟨z,hz,hy⟩ := in_cover.mp hy
  exact in_cover.mpr ⟨_,h.act (hg.mono le_rfl subset_union_left) hz,
    e.act (hg.mono le_rfl subset_union_right) hy⟩

lemma col_join (F J : Rows n) : col (joinRows F J) = joinRows (col J) (col F) := by
  ext u v
  simp only [joinRows,in_col,in_cover]
  exact exists_congr fun z => and_comm

lemma Caps.join (h : Caps F a) (e : Caps J b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Caps (joinRows F J) (a*b) := by
  constructor
  · intro x
    exact (e.price _).trans (mul_le_mul_of_nonneg_right (h.out x) hb)
  intro x
  rw [col_join,mul_comm a b]
  exact (h.flip.price _).trans (mul_le_mul_of_nonneg_right (e.inn x) ha)

end Diameter250.Initial.Duo
end

/- Improved/SieveSet.lean -/
/-!
# Intersections with a relabelled set
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


lemma hit_first (h : Draw μ) (U V : Finset (Fin n)) :
    (1-1/(n:ℝ))/n * V.card * U.card ≤
      μ.mean (fun g => ((U ∩ pull g V).card:ℝ)) ∧
    μ.mean (fun g => ((U ∩ pull g V).card:ℝ)) ≤
      (1+1/(n:ℝ))/n * V.card * U.card := by
  have eq (g : A n) : U ∩ pull g V = U.filter fun x => g.val x ∈ V := by
    ext x
    simp
  simp_rw [eq]
  rw [μ.mean_count _ (fun x g => g.val x ∈ V)]
  constructor
  · rw [mul_comm]
    exact sum_real_lower _ (fun x _ => (twoMean h x V).1)
  rw [mul_comm _ (U.card:ℝ)]
  exact sum_real_upper _ (fun x _ => (twoMean h x V).2)

lemma hit_second (h : Draw μ) (U V : Finset (Fin n)) :
    μ.mean (fun g => ((U ∩ pull g V).card:ℝ)^2) ≤
    μ.mean (fun g => ((U ∩ pull g V).card:ℝ)) +
      (U.card:ℝ)^2 * ((1+4/(n:ℝ))/(n:ℝ)^2*(V.card:ℝ)^2) := by
  have eq (g : A n) : U ∩ pull g V = U.filter fun x => g.val x ∈ V := by
    ext x
    simp
  have np := h.tall.pos
  simp_rw [eq]
  apply μ.second_count _ (fun x g => g.val x ∈ V) (by positivity)
  intro x _ y _ xy
  rw [sq (V.card:ℝ)]
  exact pairMean h xy _ _

lemma hit_square (h : Draw μ) (U V : Finset (Fin n)) :
    μ.mean (fun g => ((U ∩ pull g V).card:ℝ)^2) ≤
    (2*V.card/n)*U.card + (2*(V.card:ℝ)^2/(n:ℝ)^2)*(U.card:ℝ)^2 := by
  have np := h.tall.pos
  have n4 : (4:ℝ) ≤ n := by linarith only [h.tall.huge]
  apply (hit_second h U V).trans
  apply add_le_add
  · apply (hit_first h U V).2.trans
    rw [mul_div_right_comm]
    gcongr
    linarith only [(div_le_one np).mpr h.tall.one.le]
  rw [mul_comm, mul_div_right_comm 2]
  gcongr
  linarith only [(div_le_one np).mpr n4]

lemma hit_variance (h : Draw μ) (U V : Finset (Fin n)) :
    μ.mean (fun g => (((U ∩ pull g V).card:ℝ)-(U.card:ℝ)*V.card/(n:ℝ))^2) ≤
    10*((U.card:ℝ)*V.card/(n:ℝ)) := by
  let z := (U.card:ℝ)*V.card/(n:ℝ)
  let f := fun g : A n => ((U ∩ pull g V).card:ℝ)
  have np := h.tall.pos
  have unn : (U.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ U |>.trans_eq (Fintype.card_fin _))
  have vnn : (V.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ V |>.trans_eq (Fintype.card_fin _))
  have z0 : 0 ≤ z := by unfold z;positivity
  have zn : z ≤ n := by unfold z;rw [div_le_iff₀ np]; gcongr
  have lo : (1-1/(n:ℝ))*z ≤ μ.mean f :=
    le_trans (le_of_eq (by unfold z;ring)) (hit_first h U V).1
  have hi : μ.mean f ≤ (1+1/(n:ℝ))*z :=
    (hit_first h U V).2.trans_eq (by unfold z;ring)
  have sqr : μ.mean (fun g => (f g)^2) ≤ μ.mean f+(1+4/(n:ℝ))*z^2 :=
    (hit_second h U V).trans_eq (by unfold f z;ring)
  have eq (g : A n) : (f g-z)^2 = (f g)^2-(2*z)*f g+z^2 := by ring
  change μ.mean (fun g => (f g-z)^2) ≤ 10*z
  simp_rw [eq]
  rw [μ.mean_add,μ.mean_sub,μ.const,μ.scale]
  have w : z^2/n ≤ z := (div_le_iff₀ np).mpr (by nlinarith only [z0,zn])
  have t : z/n ≤ z := div_le_self z0 h.tall.one.le
  have l := mul_le_mul_of_nonneg_left lo z0
  simp only [div_eq_mul_inv] at sqr hi w t l
  linarith only [sqr,hi,l,w,t,z0]

end Diameter250.Initial.Duo
end

/- Improved/RowProduct.lean -/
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
end

/- Improved/CellSums.lean -/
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
end

/- Improved/CellMean.lean -/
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
end

/- Improved/HitBoth.lean -/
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
end

/- Improved/CellCover.lean -/
/-!
# Expected size of a union of cells
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


def both (F : Rows n) (U V : Finset (Fin n)) (w : Labels n) :=
  cover (leftRows F w) U ∩ cover (rightRows F w) V

def reached (F : Rows n) (U V W : Finset (Fin n)) (w : Trial n) :=
  both F U V w.1 ∩ pull w.2 W

lemma reached_iff {w : Trial n} :
    z ∈ reached F U V W w ↔ ∃ x ∈ U, ∃ y ∈ V, z ∈ cell F W x y w := by
  simp only [reached,both,mem_inter,in_cover,cell,meetRows]
  constructor
  · rintro ⟨⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩,m⟩
    exact ⟨x,hx,y,hy,⟨ex,ey⟩,m⟩
  rintro ⟨x,hx,y,hy,⟨ex,ey⟩,m⟩
  exact ⟨⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩,m⟩

lemma relabelling (F : Rows n) (U V : Finset (Fin n)) (i j g : A n) :
    (both F U V ((i,j),g)).card =
      (front F (U.image g.val) i ∩ front F (V.image g.val) j).card := by
  unfold both leftRows rightRows
  rw [pull_cover g _ U,pull_cover g _ V,pull_inter,pull_size]
  rfl

lemma first_coverage (h : Draw μ) (f : Caps F a) (loops : Loopless F)
    (full : (1-1/100:ℝ)*n*a ≤ total F)
    (ap : 0 < a) (su : U.card*a/n ≤ (1:ℝ)/100) (sv : V.card*a/n ≤ (1:ℝ)/100) :
    U.card*a*(V.card*a)/(2*n) ≤
      (labels μ).mean (fun w => ((both F U V w).card:ℝ)) := by
  change _ ≤ (μ.independent μ).mean (fun t => μ.mean (fun g => ((both F U V (t,g)).card:ℝ)))
  rw [(μ.independent μ).swap μ (fun t g => ((both F U V (t,g)).card:ℝ))]
  apply μ.lower
  intro g _
  have c := double_cover (U:=U.image g.val) (V:=V.image g.val)
    h f loops full ap (by rwa [card_image_of_injective _ g.val.injective])
      (by rwa [card_image_of_injective _ g.val.injective])
  rw [card_image_of_injective _ g.val.injective,
    card_image_of_injective _ g.val.injective] at c
  exact c.trans_eq ((μ.independent μ).congr fun ⟨i,j⟩ _ =>
    congrArg (Nat.cast : ℕ → ℝ) (relabelling F U V i j g).symm)

lemma raw_coverage (h : Draw μ) (f : Caps F a) (loops : Loopless F)
    (full : (1-1/100:ℝ)*n*a ≤ total F)
    (ap : 0 < a) (su : U.card*a/n ≤ (1:ℝ)/100) (sv : V.card*a/n ≤ (1:ℝ)/100)
    (W : Finset (Fin n)) :
    (1/2)/(n:ℝ)*W.card*(U.card*a*(V.card*a)/(2*n)) ≤
      (trials μ).mean (fun w => ((reached F U V W w).card:ℝ)) := by
  have np := h.tall.pos
  have n2 : (2:ℝ) ≤ n := by linarith only [h.tall.huge]
  have b : 1/2 ≤ 1-1/(n:ℝ) := by
    linarith only [(div_le_iff₀ np).mpr (by linarith only [n2] : (1:ℝ) ≤ 1/2*n)]
  change _ ≤ (labels μ).mean (fun l => μ.mean (fun g =>
    ((both F U V l ∩ pull g W).card:ℝ)))
  refine le_trans (mul_le_mul_of_nonneg_left
    (first_coverage h f loops full ap su sv) (by positivity :
      0 ≤ (1/2)/(n:ℝ)*W.card)) ?_
  rw [←(labels μ).scale]
  apply (labels μ).mono
  intro w _
  apply le_trans _ (hit_first h (both F U V w) W).1
  gcongr

lemma cell_coverage {K : ℝ} (h : Draw μ) (f : Caps F a) (loops : Loopless F)
    (full : (1-1/100:ℝ)*n*a ≤ total F)
    (ap : 0 < a) (kp : 1 ≤ K) (sp : 0 < s) (eq : a*s=n)
    (su : 100*(U.card:ℝ) ≤ s) (sv : 100*(V.card:ℝ) ≤ s)
    (big : s^2 ≤ K*W.card) :
    (U.card:ℝ)*V.card/(4*K) ≤
      (trials μ).mean (fun w => ((reached F U V W w).card:ℝ)) := by
  have np := h.tall.pos
  have k0 : 0 < K := by linarith
  have cap (y : ℝ) (a' : 100*y ≤ s) : y*a/n ≤ 1/100 := by
    rw [div_le_iff₀ np,←eq]
    linarith only [mul_le_mul_of_nonneg_left a' ap.le]
  apply le_trans _ (raw_coverage h f loops full ap (cap _ su) (cap _ sv) W)
  refine le_trans (b:= (1/2)/(n:ℝ)*(s^2/K) * (U.card*a*(V.card*a)/(2*n))) ?_ ?_
  · rw [←eq]
    field_simp
    norm_num
  gcongr
  exact (div_le_iff₀ k0).mpr (by rwa [mul_comm])

end Diameter250.Initial.Duo
end

/- Improved/Possibilities.lean -/
/-!
# Upper bounds for new sets of possible images
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


/-- Possible images by individual words. No closure under products is assumed. -/
def imagesAt (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (x : Fin n) :=
  univ.filter fun y => ∃ g, Allowed S r T g ∧ g.val x = y

@[simp] lemma in_images : y ∈ imagesAt S r T x ↔ ∃ g, Allowed S r T g ∧ g.val x = y := by
  simp [imagesAt]

lemma Allowed.image (h : Allowed S r T g) (x : Fin n) :
    g.val x ∈ imagesAt S r T x := in_images.mpr ⟨g,h,rfl⟩

lemma images_le (h : ∀ g, Allowed S r T g → g.val x ∈ U) :
    imagesAt S r T x ⊆ U := by
  intro y hy
  obtain ⟨g,hg,rfl⟩ := in_images.mp hy
  exact h g hg

def limited (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (M : ℝ) :=
  univ.filter fun x => ((imagesAt S r T x).card:ℝ) ≤ M

@[simp] lemma in_limited : x ∈ limited S r T a ↔ ((imagesAt S r T x).card:ℝ) ≤ a := by
  simp [limited]

lemma pin_limited (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) :
    T ⊆ limited S r T 1 := by
  intro x hx
  exact in_limited.mpr ((Nat.cast_le.mpr (card_le_card
    (images_le (S:=S) (r:=r) (T:=T) (x:=x) (U:={x})
      (fun _ hg => mem_singleton.mpr (hg.2 _ hx))))).trans (by simp))

variable {K M : ℝ}

/-- The graph and the set live at the same scale. -/
structure Kit (S : Finset (A n)) (r a s K b : ℝ) where
  μ : Babai.Law (ball S r)
  draw : Draw μ
  pos : 0 ≤ r
  width : 0 < a
  scale : 0 < s
  factor : a*s=n
  one : 1 ≤ K
  F : Rows n
  J : Rows n
  W : Finset (Fin n)
  Y : Finset (Fin n)
  P : Finset (Fin n)
  Q : Finset (Fin n)
  valid : Guarded S (18*r) P F J
  stable : Guard S (18*r) Q W Y
  cap : Caps J a
  simple : Loopless F
  enough : (1-1/100:ℝ)*n*a ≤ total F
  lo : s^2 ≤ K*W.card
  hi : (Y.card:ℝ) ≤ K*s^2
  cost : (P.card:ℝ)+Q.card ≤ b

namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}

def guards (w : Trial n) :=
  (pull w.1.2 (pull w.1.1.1 D.P) ∪ pull w.1.2 (pull w.1.1.2 D.P)) ∪ pull w.2 D.Q

lemma price (w : Trial n) : ((D.guards w).card:ℝ) ≤ 2*b := by
  unfold guards
  apply le_trans (pin_union _ _ (pin_union _ _ le_rfl le_rfl) le_rfl)
  simp only [pull_size]
  linarith only [D.cost,Nat.cast_nonneg (α:=ℝ) D.Q.card]

lemma valid_for (hw : w ∈ ((ball S r ×ˢ ball S r) ×ˢ ball S r) ×ˢ ball S r)
    (h : Allowed S (10*r) (D.guards w) g) {u : Fin n}
    (e : u ∈ cell D.F D.W x y w) :
    g.val u ∈ cell D.J D.Y (g.val x) (g.val y) w := by
  simp only [mem_product] at hw
  have p := D.pos
  have f := D.valid.move p (by linarith : 0 ≤ 16*r) hw.1.1.1 (by linarith)
  have j := D.valid.move p (by linarith : 0 ≤ 16*r) hw.1.1.2 (by linarith)
  have ft : Guarded S (10*r) _ _ _ :=
    f.move p (by linarith) hw.1.2 (by linarith)
  have jt : Guarded S (10*r) _ _ _ :=
    j.move p (by linarith) hw.1.2 (by linarith)
  have st : Guard S (10*r) _ _ _ :=
    D.stable.move p (by linarith) hw.2 (by linarith)
  unfold cell meetRows leftRows rightRows at e ⊢
  simp only [mem_inter] at e ⊢
  exact ⟨⟨ft.act (h.mono le_rfl (subset_union_left.trans subset_union_left)) e.1.1,
    jt.act (h.mono le_rfl (subset_union_right.trans subset_union_left)) e.1.2⟩,
    st.act (h.mono le_rfl subset_union_right) e.2⟩

lemma implied (hw : w ∈ ((ball S r ×ˢ ball S r) ×ˢ ball S r) ×ˢ ball S r)
    (ne : x ≠ y) (e : z ∈ cell D.F D.W x y w) :
    imagesAt S (10*r) (T ∪ D.guards w) z ⊆
      (imagesAt S (10*r) T x).biUnion fun i =>
        ((imagesAt S (10*r) T y).erase i).biUnion fun j => cell D.J D.Y i j w := by
  apply images_le
  intro g hg
  have t : Allowed S (10*r) T g := hg.mono le_rfl subset_union_left
  refine mem_biUnion.mpr ⟨_,t.image x,mem_biUnion.mpr ⟨g.val y,?_,?_⟩⟩
  · exact mem_erase.mpr ⟨g.val.injective.ne ne.symm,t.image y⟩
  exact D.valid_for hw (hg.mono le_rfl subset_union_right) e

lemma determined (hw : w ∈ ((ball S r ×ˢ ball S r) ×ˢ ball S r) ×ˢ ball S r)
    (ne : x ≠ y) (e : z ∈ cell D.F D.W x y w) :
    ((imagesAt S (10*r) (T ∪ D.guards w) z).card:ℝ) ≤
      ∑ i ∈ imagesAt S (10*r) T x,
        ∑ j ∈ (imagesAt S (10*r) T y).erase i, ((cell D.J D.Y i j w).card:ℝ) := by
  have k := (card_le_card (D.implied (T:=T) hw ne e)).trans card_biUnion_le
  apply (Nat.cast_le.mpr k).trans
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  exact (Nat.cast_le.mpr card_biUnion_le).trans_eq (by rw [Nat.cast_sum])

end Kit

end Diameter250.Initial.Duo
end

/- Improved/HitSample.lean -/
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
end

/- Improved/SmallLists.lean -/
/-!
# A weighted bound for the survival of an ordered pair
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


def vote (Z : ℝ) (F : Rows n) (x y : Fin n) (g : A n) :=
  1 + Z * bit (g.val y ∈ F (g.val x))

lemma vote_mean (h : Draw μ) (xy : x ≠ y) (hz : 0 < a)
    (d : ∀ u, ((F u).card:ℝ) ≤ n/a) :
    μ.mean (vote a F x y) ≤ 4 := by
  have c := h.twin xy (fun u v => bit (v ∈ F u)) (fun _ _ => bit_pos _)
  simp only [cardBits] at c
  have np := h.tall.pos
  have f := (sum_real_upper univ (f:=fun u => ((F u).card:ℝ)) fun u _ => d u)
  rw [card_univ,Fintype.card_fin] at f
  have e := c.trans (mul_le_mul_of_nonneg_left f (by positivity))
  unfold vote
  rw [μ.mean_add,μ.const,μ.scale]
  have j := mul_le_mul_of_nonneg_left e hz.le
  rw [show a*((1+4/(n:ℝ))/(n:ℝ)^2*(n*(n/a))) = 1+4/n by field_simp] at j
  have b : 4/(n:ℝ) ≤ 1 := by rw [div_le_iff₀ np];linarith only [h.tall.huge]
  linarith only [j,b]

def shortRows (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (a : ℝ) : Rows n :=
  fun x => if x ∈ limited S (10*r) T (n/a) then imagesAt S (10*r) T x else ∅

lemma short_cap (hp : 0 < a) (x : Fin n) :
    ((shortRows S r T a x).card:ℝ) ≤ n/a := by
  unfold shortRows
  split
  · exact in_limited.mp ‹_›
  simpa using (by positivity : (0:ℝ) ≤ n/a)

def collect (T : Finset (Fin n)) (v : Fin m → A n) :=
  univ.biUnion (fun i => pull (v i) T)

lemma collect_bound (T : Finset (Fin n)) (v : Fin m → A n) :
    ((collect T v).card:ℝ) ≤ m*(T.card:ℝ) := by
  have h : (collect T v).card ≤ m*T.card :=
    card_biUnion_le.trans (by simp)
  exact_mod_cast h

lemma listed {v : Fin m → A n} (hv : v ∈ pool (ball S r) m)
    (hr : 0 ≤ r) (h : y ∈ imagesAt S (8*r) (collect T v) x)
    (i : Fin m) (hit : (v i).val x ∈ limited S (10*r) T (n/a)) :
    (v i).val y ∈ shortRows S r T a ((v i).val x) := by
  obtain ⟨g,hg,rfl⟩ := in_images.mp h
  have sub : pull (v i) T ⊆ collect T v := subset_biUnion_of_mem (fun i => pull (v i) T) (mem_univ i)
  have e := (hg.mono le_rfl sub).turn hr (by positivity) (pool_mem.mp hv i)
    (show 8*r+2*r ≤ 10*r by linarith)
  simpa [shortRows,hit] using e.image ((v i).val x)

end Diameter250.Initial.Duo
end
