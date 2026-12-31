import Ten.CouponBound
import Ten.MixedTrace

/-!
# Probability laws under functions and homomorphisms
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Law

variable {G H K : Type*} [Fintype G] [Fintype H] (P Q : Law G)
def map (u : G → H) : Law H where
  w y := ∑ i, if u i = y then P.w i else 0
  nn y := sum_nonneg fun i _ => by split; exact P.nn _; exact le_rfl
  total := by rw [sum_comm]; simpa using P.total

theorem mapMean (u : G → H) (f : H → ℝ) :
    ∑ g, (P.map u).w g * f g = ∑ i, P.w i * f (u i) := by
  simp only [map,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem mapMatrix (u : G → H) (v : H → Perm K) (I : Type*) :
    Twist.matrix I (P.map u).w v = Twist.matrix I P.w (v ∘ u) := by
  apply Matrix.ext
  intro y x
  simpa [Twist.matrix] using mapMean P u (fun g => if ∀ i, y i = v g (x i) then 1 else 0)

variable [Group G] [Group H] (u : G →* H)

theorem mapUnit : (unitLaw G).map u = unitLaw H := by
  apply Coupon.meanExt
  intro f
  rw [mapMean]
  simp [unitLaw]

theorem mapRev : P.rev.map u = (P.map u).rev := by
  apply Coupon.meanExt
  intro f
  rw [mapMean,mean_rev,mean_rev,mapMean]
  simp only [map_inv]

theorem mapProd : (P.prod Q).map u = (P.map u).prod (Q.map u) := by
  apply Coupon.meanExt
  intro f
  rw [mapMean,mean_prod,mean_prod,mapMean]
  simp only [mapMean,map_mul]

theorem mapGram : P.gram.map u = (P.map u).gram := by
  rw [gram,mapProd,mapRev,gram]

theorem mapPower (k : ℕ) : (P.power k).map u = (P.map u).power k := by
  induction k with
  | zero => rw [power,power,mapUnit]
  | succ k ih => rw [power,power,mapProd,ih]

end Ten.Law
end

#print axioms Ten.Law.mapMean
#print axioms Ten.Law.mapMatrix
#print axioms Ten.Law.mapUnit
#print axioms Ten.Law.mapRev
#print axioms Ten.Law.mapProd
#print axioms Ten.Law.mapGram
#print axioms Ten.Law.mapPower
