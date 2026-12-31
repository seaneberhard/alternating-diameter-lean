import Families.Code

/-!
# Counting commutators and all their conjugates

The same recording argument is used twice. In the second pass the
alphabet is much larger than the intermediate threshold.
-/
open Real Finset Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n m q : ℕ} {H K J : Subgroup (A n)} {X : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v : A n} {d : Gauge (A n)} {B R L : ℝ}
local notation "O" => Ten.LocalBreak.orbit

def pairs (U V : Finset (A n)) (f : A n → A n → A n) :=
  (U ×ˢ V).image fun z => f z.1 z.2

theorem mem_pairs {f : A n → A n → A n} :
    a ∈ pairs U V f ↔ ∃ u ∈ U, ∃ v ∈ V, f u v = a := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,m,eq⟩ := mem_image.mp h
    obtain ⟨p,q⟩ := mem_product.mp m
    exact ⟨u,p,v,q,eq⟩
  rintro ⟨u,p,v,q,eq⟩
  exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨p,q⟩,eq⟩

def shift (a b : A n) := b⁻¹*a*b

def collect (U V W : Finset (A n)) := pairs (pairs U V diff) W shift

theorem read_diff (x a b : A n) (e : diff x a = diff x b) : x*(a*b⁻¹)=a*b⁻¹*x := by
  apply (equivComm x a b).mp
  have t := congrArg (fun z => x*z) e
  simpa [diff,mul_assoc] using t

theorem brackets (u : Cheap H d R U) (v : Cheap H d R V) :
    Cheap H d (4*R) (pairs U V diff) := by
  constructor
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_pairs.mp hx
    exact H.mul_mem (H.inv_mem (H.mul_mem (v.1 b hb) (u.1 a ha)))
      (H.mul_mem (u.1 a ha) (v.1 b hb))
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_pairs.mp hx
  have h := d.triangle (b*a)⁻¹ (a*b)
  rw [d.rev] at h
  unfold diff
  linarith only [h,d.triangle b a,d.triangle a b,u.2 a ha,v.2 b hb]

structure Threshold (n : ℕ) : Prop where
  base : (n:ℝ) ≤ num n 2.5
  lower : (n:ℝ)*(n:ℝ)^reach n ≤ num n 2.5
  upper : (n:ℝ)*(num n 2.5)^reach n < num n 3.998

theorem many (s : Threshold n) (safe : Safe d (4*R)) (h : Exclusion H d (4*R))
    (pos : 0 ≤ R) (u : Cheap H d R U) (v : Cheap H d R V) (w : Cheap H d R W)
    (large : num n 2.5 < (U.card:ℝ)) (large' : num n 2.5 < (V.card:ℝ))
    (supply : num n 3.998 ≤ (W.card:ℝ)) :
    num n 2.5 < ((collect U V W).card:ℝ) := by
  have cost : 2*R ≤ 4*R := by linarith only [pos]
  have wide : n < (pairs U V diff).card := by
    have big := Nat.cast_lt.mp (s.base.trans_lt large)
    have u' : Cheap H d (4*R) U :=
      ⟨u.1,fun a ha => (u.2 a ha).trans (by linarith only [pos])⟩
    have code := compress (W:=pairs U V diff) safe h big u' v cost diff read_diff
      (fun a ha b hb => mem_pairs.mpr ⟨a,ha,b,hb,rfl⟩)
    by_contra! small
    have t := code.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _))
    exact large'.not_ge ((by exact_mod_cast t : (V.card:ℝ) ≤ (n:ℝ)*(n:ℝ)^reach n).trans s.lower)
  have record := compress (W:=collect U V W) safe h wide (brackets u v) w cost
    shift (fun x a b => (equivComm x a b).mp) (fun y hy b hb => mem_pairs.mpr ⟨y,hy,b,hb,rfl⟩)
  have up : (W.card:ℝ) ≤ (n:ℝ)*((collect U V W).card:ℝ)^reach n := by exact_mod_cast record
  by_contra! low
  apply (s.upper.trans_le supply).not_ge
  exact up.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) low _)
    (Nat.cast_nonneg _))

#print axioms many
end Families
end
