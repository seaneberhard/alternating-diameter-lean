import RegularCells.Fixed

/-!
# Counting fixed points after transporting a cyclic subgroup
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}

local notation "Fix" => Ten.Passage.Reduce.fixed

theorem exists_fixed (prime : p.Prime) (hb : b ∈ J) (pow : b^p = 1)
    (miss : ¬p ∣ (orbit J x).card) : ∃ y ∈ orbit J x, b.val y = y := by
  have fixed : b ∈ keep J (orbit J x) :=
    mem_keep.mpr ⟨hb,fun _ => ((Respect.whole J x).iff hb).symm⟩
  let t : keep J (orbit J x) := ⟨b,fixed⟩
  have h : action J _ t ^ (p^1) = 1 := by
    rw [pow_one,←map_pow,show t^p=1 from Subtype.ext pow,map_one]
  have : Fact p.Prime := ⟨prime⟩
  have k : ¬p ∣ Fintype.card (orbit J x) := by rwa [Fintype.card_coe]
  obtain ⟨y,e⟩ := Perm.exists_fixed_point_of_prime k h
  exact ⟨y.val,y.property,congrArg (fun w : orbit J x => w.val) e⟩

theorem transport_bound (s : Context J H K) (hg : g ∈ H) (prime : p.Prime) (hb : b ∈ J)
    (pow : b^p = 1) (miss : ¬p ∣ (orbit J x).card * (returning K g x).totient) :
    (returning K g x)^2 ≤ (orbit J x ∩ Fix b).card * (cell H K x).card := by
  obtain ⟨y,hy,fx⟩ := exists_fixed prime hb pow (fun e => miss (dvd_mul_of_dvd_left e _))
  obtain ⟨a,ha,rfl⟩ := (mem_orbit _ _ _).mp hy
  let w := a⁻¹*b*a
  have hw : w ∈ J := J.mul_mem (J.mul_mem (J.inv_mem ha) hb) ha
  have hp : w^p = 1 := by
    have e := map_pow (MulAut.conj a⁻¹) b p
    rw [pow,map_one,MulAut.conj_apply,inv_inv] at e
    exact e.symm
  have keep : w.val x = x := by
    change a.val.symm (b.val (a.val x)) = _
    rw [fx,a.val.symm_apply_apply]
  have step := cell_fixed s hg prime hw hp keep (fun e => miss (dvd_mul_of_dvd_right e _))
  refine step.trans (Nat.mul_le_mul_right _ ?_)
  apply card_le_card_of_injOn a.val _ a.val.injective.injOn
  intro z hz
  obtain ⟨sub,f⟩ := mem_inter.mp hz
  refine mem_inter.mpr ⟨Respect.whole J x a ha _ sub,Ten.Passage.Reduce.memFixed.mpr ?_⟩
  have t := Ten.Passage.Reduce.memFixed.mp f
  change a.val.symm (b.val (a.val z)) = z at t
  rwa [Equiv.symm_apply_eq] at t

def marker (J K : Subgroup (A n)) (g : A n) (x : Fin n) :=
  (orbit J x).card * (returning K g x).totient

theorem positive (J K : Subgroup (A n)) (g : A n) (x : Fin n) :
    0 < marker J K g x :=
  Nat.mul_pos (ShortNormal.orbits_ne J x) (Nat.totient_pos.mpr (returning_pos K g x))

theorem marker_le (J K : Subgroup (A n)) (g : A n) (x : Fin n) :
    (marker J K g x:ℝ) ≤ (n:ℝ)^(2:ℝ) := by
  have bound (T : Finset (Fin n)) : T.card ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin _)
  rw [rpow_two,pow_two,marker,Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr (bound _)) (Nat.cast_le.mpr
    ((Nat.totient_le _).trans (bound _))) (by positivity) (by positivity)

#print axioms exists_fixed
#print axioms transport_bound
#print axioms marker_le
end RegularCells
end
