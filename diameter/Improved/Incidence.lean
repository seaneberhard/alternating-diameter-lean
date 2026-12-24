import Improved.Duet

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
