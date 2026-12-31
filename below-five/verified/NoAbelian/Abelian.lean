import NoAbelian.Greedy
import Ten.PeriodClasses

/-!
# The cost of a commuting marking
-/
open Finset Ten.Law
open scoped Classical
noncomputable section
namespace NoAbelian
variable {G : Type*} [Group G] {Y : Set G} {S : Finset G} {h i : ℕ} {d : Gauge G} {A B : ℝ}
open Subgroup
variable {H : Subgroup G} [IsMulCommutative H] {g x : G}

theorem factor (hg : g ∈ H) (sub : (S:Set G) ⊆ H)
    (hx : x ∈ Subgroup.closure (insert g (S:Set G))) :
    ∃ a ∈ zpowers g, ∃ b ∈ Subgroup.closure (S:Set G), a*b=x := by
  have left : zpowers g ≤ H := zpowers_le.mpr hg
  have right := (Subgroup.closure_le _).mpr sub
  have comm : ∀ a ∈ zpowers g, ∀ b ∈ Subgroup.closure (S:Set G), b*a=a*b :=
    fun _ ha _ hb => mem_centralizer_iff.mp (le_centralizer H (left ha)) _ (right hb)
  induction hx using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl|hu
    · exact ⟨_,mem_zpowers _,_,Subgroup.one_mem _,mul_one _⟩
    exact ⟨_,Subgroup.one_mem _,_,Subgroup.subset_closure hu,one_mul _⟩
  | one => exact ⟨_,Subgroup.one_mem _,_,Subgroup.one_mem _,one_mul _⟩
  | mul _ _ _ _ ih ik =>
    obtain ⟨u,hu,v,hv,rfl⟩ := ih
    obtain ⟨w,hw,z,hz,rfl⟩ := ik
    exact ⟨_,Subgroup.mul_mem _ hu hw,_,Subgroup.mul_mem _ hv hz,by
      rw [mul_assoc,mul_assoc,←mul_assoc w,←comm w hw v hv,mul_assoc]⟩
  | inv _ _ ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := ih
    exact ⟨_,Subgroup.inv_mem _ hu,_,Subgroup.inv_mem _ hv,by
      rw [mul_inv_rev,comm _ (Subgroup.inv_mem _ hu) _ (Subgroup.inv_mem _ hv)]⟩

theorem diameter [Finite G] (pos : 0 ≤ A) (sub : (S:Set G) ⊆ H)
    (bounds : ∀ g ∈ S, d.dist g ≤ A ∧ (orderOf g:ℝ) ≤ B)
    (hx : x ∈ Subgroup.closure (S:Set G)) :
    d.dist x ≤ S.card*B*A := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    simp only [coe_empty,Subgroup.closure_empty,mem_bot] at hx
    rw [hx,d.unit,card_empty,Nat.cast_zero,zero_mul,zero_mul]
  | @insert g S ng ih =>
    rw [coe_insert] at sub hx
    have l : g ∈ H := sub (Set.mem_insert _ _)
    have r : (S:Set G) ⊆ H := (Set.subset_insert _ _).trans sub
    obtain ⟨a,ha,b,hb,rfl⟩ := factor l r hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp ha)
    obtain ⟨speed,ord⟩ := bounds g (mem_insert_self _ _)
    have prev := ih r (fun u hu => bounds _ (mem_insert_of_mem hu)) hb
    have top : (i:ℝ) ≤ B := (Nat.cast_le.mpr (mem_range.mp hi).le).trans ord
    have price : d.dist (g^i) ≤ B*A :=
      (Ten.Centres.powGauge _ _ _).trans
        ((mul_le_mul_of_nonneg_left speed (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right top pos))
    rw [card_insert_of_notMem ng,Nat.cast_succ]
    exact (d.triangle _ _).trans (by linarith only [prev,price])

#print axioms factor
#print axioms diameter
end NoAbelian
end
