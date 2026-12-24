import Improved.RootCount

/-!
# Paying for the ambiguity of the root

On a set of conjugators of length at most 3r we can pass from
conjugating a power to conjugating the original element. In an
individual fibre of the power map, only the short centraliser of
the original element and the root count are needed.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n N a : ℕ} {w : A n} {S U : Finset (A n)} {r : ℝ}
open Classical

structure Prepared (S : Finset (A n)) (r : ℝ) (w : A n) (N : ℕ) : Prop where
  room : Room n
  pos : 0 ≤ r
  sep : Tight S (14*r)
  balance : Balanced w
  upper : N ≤ n^3
  powers : ShortPowers S r w N

namespace Prepared
variable (pr : Prepared S r w N)
include pr

lemma compare (sub : U ⊆ ball S (3*r)) (ha : 0 < a) (ha' : a ≤ N) :
    (U.image (signal w)).card ≤ rootFactor n * (U.image (signal (w^a))).card := by
  have r0 := pr.pos
  have u := root_count (Y:=U.image (signal w)) pr.room (by positivity : 0 ≤ 7*r)
    (pr.sep.mono (by linarith)) ha (ha'.trans pr.upper) (by
      intro v hv
      obtain ⟨z,_,rfl⟩ := mem_image.mp hv
      exact pr.balance.signal z) (by
        intro v hv d hd e
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
        rw [signal,conj_pow,show 7*r = r+2*(3*r) by ring]
        exact conjugate_length r0 (by positivity) (pr.powers _ hd (e.trans ha')) (sub hz))
  rw [image_image,show ((fun v : A n => v^a) ∘ signal w) = signal (w^a) by
    ext1 v
    rw [Function.comp_apply,signal,signal,conj_pow]] at u
  exact u

lemma conjugates_bound (ha : 0 < a) (ha' : a ≤ N) :
    (ball S r).card ≤ (commuters S (6*r) w).card *
      (rootFactor n * (conjugates S r (w^a)).card) := by
  have r0 := pr.pos
  exact (conjugates_card _ r0 w).trans (Nat.mul_le_mul_left _
    (pr.compare (ball_mono (by linarith : r ≤ 3*r)) ha ha'))

lemma fibre {I : Type*} {T : Finset I} (f : I → A n)
    (ha : 0 < a) (ha' : a ≤ N) (short : ∀ i ∈ T, f i ∈ ball S (3*r))
    (inj : Set.InjOn f ↑T)
    (same : ∀ i ∈ T, ∀ j ∈ T, (f i)⁻¹*w^a*f i = (f j)⁻¹*w^a*f j) :
    T.card ≤ (commuters S (6*r) w).card * rootFactor n := by
  let U := T.image fun i => (f i)⁻¹
  have small : U ⊆ ball S (3*r) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_ball_inv (short i hi)
  have one : (U.image (signal (w^a))).card ≤ 1 := by
    rw [card_le_one]
    intro y hy z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨v',hv',rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv'
    simpa only [signal,inv_inv] using same i hi j hj
  have cost := (pr.compare small ha ha').trans (Nat.mul_le_mul_left _ one)
  rw [mul_one] at cost
  have r0 := pr.pos
  refine le_trans (card_le_mul_card_image_of_maps_to
    (f:=fun i => signal w (f i)⁻¹) (s:=T) (t:=U.image (signal w))
    (fun i hi => mem_image.mpr ⟨_,mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩) _ ?_) (Nat.mul_le_mul_left _ cost)
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  refine card_le_card_of_injOn (fun j => f j * (f i)⁻¹) ?_ ?_
  · intro j hj
    obtain ⟨hT,eq⟩ := mem_filter.mp hj
    refine mem_commuters.mpr ⟨?_,commute_of_same_conjugate ?_⟩
    · rw [show 6*r=3*r+3*r by ring]
      exact mem_ball_mul (by positivity) (by positivity) (short _ hT) (mem_ball_inv (short _ hi))
    simpa only [signal,inv_inv] using eq
  intro x hx y hy e
  exact inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mul_right_cancel e)

end Prepared
end Diameter250.Code
