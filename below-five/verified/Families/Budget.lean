import Families.Tree
import Families.Disk

/-!
# Budgets of the successive pin sets
-/
open Finset Real Equiv Filter Babai.Alt ShortNormal WeightedTree Ten.Law Copies Pinned
open scoped Classical
noncomputable section
namespace Families
variable {n e h i r : ℕ} {α : Type} [Fintype α] {d : Gauge (A n)} {t p β δ : ℝ}
  {B : α → Set (Fin n)} {H K : Subgroup (A n)} {f : H →* Perm α}
  {X Y : Finset (Fin n)} {P T : Finset α} {y : α}

open BatchCost
structure Node (base : Finset (Fin n)) (D M : ℕ) where
  pins : Finset (Fin n)
  level : ℕ
  contains : base ⊆ pins
  size : pins.card ≤ base.card + level*M
  next : level ≤ 2*D

namespace Node
variable {D M : ℕ}

def root (base : Finset (Fin n)) (D M : ℕ) : Node base D M :=
  ⟨base,0,le_rfl,by simp,Nat.zero_le _⟩

variable (x : Node X D M)

def child (Z : Finset (Fin n)) (hz : Z.card ≤ M) (low : x.level < 2*D) : Node X D M where
  pins := x.pins ∪ Z
  level := x.level+1
  contains := x.contains.trans subset_union_left
  size := (card_union_le _ _).trans (by rw [Nat.succ_mul,← add_assoc]; exact Nat.add_le_add x.size hz)
  next := low

theorem room : x.pins.card ≤ X.card + 2*D*M :=
  x.size.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ x.next) _)

theorem extra (Z : Finset (Fin n)) (hz : Z.card ≤ M) :
    (x.pins ∪ Z).card ≤ X.card + 2*D*M + M :=
  (card_union_le _ _).trans (Nat.add_le_add x.room hz)

end Node
omit [Fintype α] in
theorem seed (C : Chart B H f 1) (supply : Plenty H d p)
    (enough : num n 2.5 < num n 3.998)
    (price : 3*(n:ℝ)^(p+0.0005) ≤ t)
    (space : (X.card:ℝ)+Vacancy.width n ≤ log (n:ℝ)^(2.996:ℝ))
    (Z : Finset α) (size : Z.card ≤ Vacancy.width n) :
    Done (Subgroup.closure (allowed H d p X)) d ((n:ℝ)^(p+0.0005)) t (letters B Z) := by
  obtain ⟨Y,small,fix⟩ := C.lock Z
  rw [mul_one] at small
  have bound : ((X ∪ Y).card:ℝ) ≤ (log (n:ℝ))^(2.996:ℝ) := by
    refine le_trans ?_ space
    exact_mod_cast (card_union_le X Y).trans (Nat.add_le_add_left (small.trans size) _)
  refine ⟨(allowed H d p (X ∪ Y)).toFinset,?_,?_⟩
  · rw [Set.toFinset_card]
    exact enough.trans_le (supply _ bound)
  intro g hg
  have mem := Set.mem_toFinset.mp hg
  exact ⟨Subgroup.subset_closure (allowed_sub subset_union_left mem),
    fix _ mem.1 (fun _ h => mem.2.2 _ (subset_union_right h)),by linarith only [mem.2.1,price]⟩

#print axioms seed
end Families
end

/-!
# Displacement and pinning budgets in the family-valued tree
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n k : ℕ} {p β δ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W : Set (A n)} {ξ : SumSpace (A n) k}

def fee (n : ℕ) (p η : ℝ) := WeightedTree.bill ((n:ℝ)^(p+0.002)) (height n (target n η))

theorem fee_le {η : ℝ} (s : Sizes n) (pos : 0 ≤ η) :
    16*fee n p η ≤ 4096*(n:ℝ)^(p+2*η+0.005) := by
  have a := zero_lt_one.trans_le s.one
  unfold fee
  rw [rpow_add a,show p+2*η+0.005=p+(2*η+0.005) by ring,rpow_add a p]
  have h := mul_le_mul_of_nonneg_left (paid s.one s.big pos)
    (rpow_nonneg (Nat.cast_nonneg n) p)
  unfold WeightedTree.bill at h ⊢
  linarith only [h]

theorem cost (s : Sizes n) (spare : 6*log (n:ℝ)^2 ≤ (n:ℝ)^(0.002:ℝ)) :
    2*((((depth n+1)*((depth n+1)*steps n 0.10)):ℕ):ℝ)*(n:ℝ)^(p+0.0005)
      ≤ (n:ℝ)^(p+0.103) := by
  have a := zero_lt_one.trans_le s.one
  have pos := s.far.pos
  have d : (depth n:ℝ)+1 ≤ log (n:ℝ) := by linarith only [pos,depth_le s.one s.big]
  have bound := upperSteps s.one (show (0:ℝ) ≤ 0.10 by norm_num)
  push_cast
  calc
    _ ≤ 2*(log (n:ℝ)*(log (n:ℝ)*(3*(n:ℝ)^(0.10:ℝ))))*(n:ℝ)^(p+0.0005) := by gcongr
    _ = 6*log (n:ℝ)^2*(n:ℝ)^(0.10:ℝ)*(n:ℝ)^(p+0.0005) := by ring
    _ ≤ (n:ℝ)^(0.002:ℝ)*(n:ℝ)^(0.10:ℝ)*(n:ℝ)^(p+0.0005) := by gcongr
    _ ≤ _ := by
      rw [← rpow_add a,← rpow_add a]
      exact rpow_le_rpow_of_exponent_le s.one (by linarith)

theorem allowed_size (s : Sizes n) (extra : 10014*scale n ≤ log (n:ℝ)^(2.996:ℝ)) :
    10008*log (n:ℝ)^2+2*depth n*Vacancy.width n+Vacancy.width n ≤ log (n:ℝ)^(2.996:ℝ) := by
  have h : log (n:ℝ)^(1.9954:ℝ) ≤ scale n :=
    rpow_le_rpow_of_exponent_le s.far.large (by norm_num)
  linarith only [s.M.2,h,s.square,s.extra,extra]

structure Funds (n : ℕ) (p β δ z : ℝ) : Prop where
  size : Sizes n
  many : Threshold n
  large : num n 2.5 < num n 3.998
  half : 2*(n:ℝ)^β ≤ n
  paid : 16*fee n p (β-δ) ≤ (n:ℝ)^z
  start : 3*(n:ℝ)^(p+0.0005) ≤ (n:ℝ)^(p+0.002)
  distance : 2*((((depth n+1)*((depth n+1)*steps n 0.10)):ℕ):ℝ)*(n:ℝ)^(p+0.0005)
      ≤ (n:ℝ)^(p+0.103)
  budget : 10008*log (n:ℝ)^2+2*depth n*Vacancy.width n+Vacancy.width n ≤ log (n:ℝ)^(2.996:ℝ)

theorem funds (small : β < 1) (le : δ ≤ β) (slack : p+2*(β-δ)+0.005 < z) :
    ∀ᶠ n : ℕ in atTop, Funds n p β δ z := by
  filter_upwards [sizes,threshold,shiftPower small 2,shiftPower slack 4096,
    shiftPower (show p+0.0005 < p+0.002 from by linarith) 3,
    polylog (by norm_num : (0:ℝ)<0.002) 6 2,
    logShift (by norm_num : (2.9954:ℝ)<2.996) 10014] with n s u v w x y b
  rw [rpow_one] at v
  refine ⟨s,u,?_,v,(fee_le s (sub_nonneg.mpr le)).trans w,x,cost s y,allowed_size s b⟩
  rw [num,num,exp_lt_exp]
  exact rpow_lt_rpow_of_exponent_lt (by linarith only [s.big]) (by norm_num)

#print axioms fee_le
#print axioms funds
end Families
end

/-!
# Using the fixed-point test to pay for every commutator
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n k : ℕ} {p β δ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W : Set (A n)} {ξ : SumSpace (A n) k}

def Bound (d : Gauge (A n)) (β z : ℝ) :=
  ∀ g, d.dist g ≤ (n:ℝ)^z → g ≠ 1 → F g < (n:ℝ)^β

namespace Funds
variable (s : Funds n p β δ z)
include s

theorem top : (n:ℝ)^(p+0.0005) ≤ fee n p (β-δ) := by
  have lead := bill_le (U:=(n:ℝ)^(p+0.002)) (by positivity)
    (Nat.zero_le (height n (target n (β-δ))))
  rw [WeightedTree.bill,pow_zero,mul_one] at lead
  exact (rpow_le_rpow_of_exponent_le s.size.one (by linarith :
    p+0.0005 ≤ p+0.002)).trans lead

theorem ok : 0 ≤ fee n p (β-δ) :=
  (rpow_nonneg (Nat.cast_nonneg n) _).trans s.top

theorem range : fee n p (β-δ) ≤ (n:ℝ)^z := by linarith only [s.paid,s.ok]

theorem safe (u : Bound d β z) : Safe d (4*fee n p (β-δ)) := by
  refine ⟨s.size.one,?_⟩
  intro g price ne
  have fixed := u g (by linarith only [s.paid,price]) ne
  linarith only [s.half,fixed,support_eq g]

theorem exclude (a : Prepared H K d p β δ X) (u : Bound d β z) :
    Exclusion H d (4*fee n p (β-δ)) := by
  apply Families.exclude a.sample (rpow_pos_of_pos (zero_lt_one.trans_le s.size.one) β)
  intro g price ne
  exact u g (by linarith only [s.paid,s.ok,price]) ne

theorem size_node {Y : Finset (Fin n)} (base : (Y.card:ℝ) ≤ 10008*log (n:ℝ)^2)
    (i : Node Y (depth n) (Vacancy.width n)) :
    (i.pins.card:ℝ)+Vacancy.width n ≤ log (n:ℝ)^(2.996:ℝ) := by
  have v : (i.pins.card:ℝ) ≤ (Y.card:ℝ) + 2*depth n*Vacancy.width n := by
    exact_mod_cast i.room
  linarith only [s.budget,base,v]

theorem normal (bad : ShortCycles.Remaining W ξ) (hp : p ≤ 1.093) (hz : z ≤ 1.739)
    (Y : Finset (Fin n)) (g : A n)
    (price : (motion ξ).dist g ≤ fee n p (β-δ)) :
    Subgroup.closure (ShortNormal.orbit (allowed H (motion ξ) p Y) {g}) =
      stage (allowed H (motion ξ) p Y) {g} (steps n 0.10) := by
  apply bad.late _ _ (allowed_rev _ _ _ _)
  · rintro y (rfl : y=g)
    exact price.trans (s.range.trans (rpow_le_rpow_of_exponent_le s.size.one hz))
  intro u hu
  exact hu.2.1.trans (rpow_le_rpow_of_exponent_le s.size.one (by linarith only [hp]))

#print axioms safe
#print axioms exclude
#print axioms normal
end Funds
end Families
end
