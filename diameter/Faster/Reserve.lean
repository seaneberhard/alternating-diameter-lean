import Quantitative.Broad

/-!
# Reserving labels for a quadratic number of coordinates

The reserve of Reduction.Sections spends |F| / q² per step. Even 4k ≤ q²
leaves three quarters of F at the start. The intersection estimate in
Quantitative.Broad provides q^14 possible pins, enough for the larger block.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n k m b : ℕ} {S : Finset (A n)} {F D W P : Finset (Fin n)} {r R q : ℝ}

abbrev ReserveFast (q : ℝ) (F D : Finset (Fin n)) (k : ℕ) := Reserve q F D k

lemma ReserveFast.mono (e : ReserveFast q F D k) (l : m ≤ k) :
    ReserveFast q F D m := Reserve.mono e l

lemma reserve_full_fast (t : Size n q) (hk : 4*(k:ℝ) ≤ q^2) :
    ReserveFast q F univ k := by
  unfold ReserveFast Reserve allowance
  rw [inter_univ]
  have z : (k:ℝ)*(q^2)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos t.pos 2)]
    linarith only [hk,Nat.cast_nonneg (α:=ℝ) k]
  linarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) F.card)]

theorem wide_prepare_fast (t : Size n q) (orig : WidePhase S r q W F) (p : 0 ≤ r) (h : r ≤ R)
    (f : q^214 ≤ (F.card:ℝ)) (a : WidePhase S R q D P) (sub : P ⊆ F)
    (e : ReserveFast q F D k) (bq : 4*(b:ℝ) ≤ q^2) (mk : m < k) :
    ∃ (D' : Finset (Fin n)) (X : Tuples n b), labels X ⊆ D ∧
      P ∪ labels X ⊆ F ∧ WidePhase S (7*R) q D' (P ∪ labels X) ∧ ReserveFast q F D' m := by
  obtain ⟨_,B,μ,g,u,hb,z,w,i,j,l,c⟩ := a
  have gain := u.enough t (inter_subset_right (s₁:=F)) (inter_subset_left (s₂:=fixed g))
    (Reserve.wide_many e t f) l (by decide : 14 ≤ 14) (by decide)
  have loss := wide_few_lost t u orig.1 j c f
  obtain ⟨v,hv,y,mv⟩ := μ.avoid_two gain loss (by norm_num)
  have big := not_not.mp y
  have pins : (b:ℝ) ≤ q^14 :=
    (show (b:ℝ) ≤ q^2 by linarith only [bq,Nat.cast_nonneg (α:=ℝ) b]).trans
      (pow_le_pow_right₀ t.one (by decide))
  obtain ⟨X,hX⟩ := pin_in _ (Nat.cast_le (α:=ℝ) |>.mp (pins.trans big))
  have rx := p.trans h
  let Y := back v g
  have yr : Y ∈ ball S (3*R) := by
    rw [show 3*R = R+2*R by ring]
    exact back_length rx rx (hb hv) w
  have sf : labels X ⊆ F := fun _ hx => (mem_inter.mp (mem_intersect.mp (hX hx)).1).1
  have zf : P ∪ labels X ⊆ F := union_subset sub sf
  refine ⟨Many.back W Y.val,X,fun _ hx => (mem_inter.mp (mem_intersect.mp (hX hx)).1).2,
    zf,?_,Reserve.next e mk (not_not.mp mv)⟩
  rw [show 7*R = R+2*(3*R) by ring]
  apply orig.shift h p yr (by positivity)
  intro x hx
  have fixedY : x ∈ fixed Y := by
    rw [back_fixed]
    rcases mem_union.mp hx with a|b
    · rw [z _ hv _ a]
      exact i a
    exact (mem_inter.mp (mem_intersect.mp (hX b)).2).2
  rw [Many.back_mem,mem_fixed.mp fixedY]
  exact zf hx

end Diameter250.Faster
