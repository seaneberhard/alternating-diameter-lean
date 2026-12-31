import Ten.MaskTests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Removing the random test from the list of exits

Only tuple estimates up to length 4096 are required. If the
elementary abelian group has too many letters in large orbits
we keep the coset, including its original size and radius.
-/

open Real Filter Equiv Finset
open scoped Classical Topology
noncomputable section
namespace Ten.Three

theorem priceSmall (C : ℝ) : ∀ᶠ n : ℕ in atTop, bothCosts C n ≤ 0.0001 := by
  have a := (tendsto_rpow_neg_atTop (by norm_num : 0 < (0.028:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b := (tendsto_rpow_neg_atTop (by norm_num : 0 < (4:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t : Tendsto (fun n : ℕ => bothCosts C n) atTop (𝓝 0) := by
    simpa only [bothCosts,Function.comp_apply,mul_zero,add_zero] using
      (((a.const_mul C).const_mul 8).add ((b.const_mul (longCost C)).const_mul 4))
  exact (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.0001))).mono fun _ h => le_of_lt h

theorem fixedSmall : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(0.85:ℝ) ≤ 1e-18*n := by
  have a := (tendsto_rpow_neg_atTop (by norm_num : 0 < (0.15:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [a.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1e-18)),
    eventually_ge_atTop 1] with n h hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [show (0.85:ℝ) = -0.15 + 1 by norm_num,rpow_add np,rpow_one]
  exact mul_le_mul_of_nonneg_right (le_of_lt h) np.le

theorem relabel :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {σ : Law H} {J : Subgroup H},
      Prescribes σ id (Fin n) → Ab2 J → Cut J (Fin n) (orbitLimit (Fin n)) →
      ClearChance σ admissible J := by
  filter_upwards [priceSmall mapCost,fixedSmall,eventually_ge_atTop 1] with n c f hn
  intro H σ J h a cut
  refine clearOfSpread h.spread (by unfold mapCost; positivity) ?_ (lowOfLarge f)
    stable a cut ?_
  · rw [Fintype.card_fin]
    exact_mod_cast hn
  · exact (congrArg (fun k : ℕ => bothCosts mapCost k) (Fintype.card_fin n)).trans_le c

end Ten.Three

namespace Ten.Interval.Row

open Ten.Involution Ten.Centres Ten.Three

universe u
variable {p : Plan} (r : Row p) {n t : ℕ} {H : Subgroup (Perm (Fin n))}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting H E) (ξ : E)

def Wide (t : ℕ) (W : ℝ) : Prop :=
  ∃ J : Subgroup H, Ab2 J ∧
    Thick (zone a ξ (r.R*W)) J ((n:ℝ)^((r.Z/3)*t)) ∧
    1e-12*(n:ℝ) < ((largeOrbits J (Fin n) ((n:ℝ)^(0.493:ℝ))).card:ℝ)

theorem fromFailure {σ : Law H} {W : ℝ} (mix : Prescribes σ id (Fin n))
    (ok : ∀ {H : Subgroup (Perm (Fin n))} {σ : Law H} {J : Subgroup H},
      Prescribes σ id (Fin n) → Ab2 J → Cut J (Fin n) (orbitLimit (Fin n)) →
      ClearChance σ admissible J)
    (ex : r.FailedTest a ξ σ t W) : r.Wide a ξ t W := by
  obtain ⟨J,sq,cm,thick,bad⟩ := ex
  have b : Ab2 J := ⟨sq,cm⟩
  refine ⟨J,b,thick,?_⟩
  have f : ¬Cut J (Fin n) (orbitLimit (Fin n)) := fun q => bad (ok mix b q)
  unfold Cut orbitLimit at f
  rw [Fintype.card_fin] at f
  exact lt_of_not_ge f

theorem splitExit :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {t : ℕ} {g : H} {W : ℝ} {σ : Law H}, 0 < t → 0 < W →
    σ.rev = σ → σ.inside (a.gauge ξ) (0.00005*(r.R*W)) → Prescribes σ id (Fin n) →
    r.Exit a ξ g t W →
    Hit a ξ p.β W ∨ HeavyPower (zone a ξ (10^12*W)) g r.J (fibres n t) ∨
      manyFixed a ξ W ∨ r.Wide a ξ t W := by
  have room := (tendsto_rpow_atTop (by norm_num : 0 < (0.001:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [relabel,eventually_ge_atTop 1,room.eventually
    (eventually_ge_atTop (10^7:ℝ))] with n ok hn enough
  intro H E _ _ a ξ t g W σ ht hw sym small mix ex
  rcases r.cubeExit a ξ (by exact_mod_cast hn) ht enough hw sym small ex with h|h|h|f
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr (r.fromFailure a ξ mix ok f)))

end Ten.Interval.Row
end

/-!
## The three-factor proposition and the remaining exits

The inputs for the masking law are explicit. In particular its
tuple estimates have a fixed maximum length independent of n.
-/

open Real Filter Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

open Ten.Involution
universe u

theorem cosetLaw :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {σ : Law H} {J : Subgroup H} {x : H} {U : Finset H} {W : ℝ},
    0 < W → σ.rev = σ → σ.inside (a.gauge ξ) (0.00005*W) → Prescribes σ id (Fin n) →
    Ab2 J → ((largeOrbits J (Fin n) ((n:ℝ)^(0.493:ℝ))).card:ℝ) ≤ 1e-12*n →
    U.Nonempty → (∀ g ∈ U, g ∈ J) → (∀ g ∈ U, (a.gauge ξ).dist (x*g) ≤ W) →
    (∀ g ∈ U, ∀ h ∈ U, g ≠ h →
      ((univ.filter fun z : Fin n => g • z = h • z).card:ℝ) < (n:ℝ)^(0.85:ℝ)) →
    GoodLaw a ξ W U.card := by
  filter_upwards [relabel] with n ok
  intro H E _ _ a ξ σ J x U W hw sym small mix j cut ne inside rad low
  have keep : Cut J (Fin n) (orbitLimit (Fin n)) := by
    unfold Cut orbitLimit
    rwa [Fintype.card_fin]
  have h : Labels admissible J (fun g : U => g.val) := by
    refine ⟨j.sq,j.cm,Subtype.val_injective,fun g => inside _ g.prop,?_⟩
    intro g h e
    have diff : g.val ≠ h.val := fun t => e (Subtype.ext t)
    refine ⟨fun k => diff (inv_mul_eq_one.mp k),?_⟩
    have q := low _ g.prop _ h.prop diff
    have b : fixedCount (Fin n) (g.val⁻¹*h.val) =
        (univ.filter fun z : Fin n => g.val • z = h.val • z).card := by
      unfold fixedCount
      apply congrArg Finset.card
      ext z
      simp only [mem_filter,mem_univ,true_and,mul_smul,inv_smul_eq_iff]
      exact eq_comm
    rw [b]
    exact q
  have : Nonempty U := ne.to_subtype
  have result := threeFactors hw sym small x (fun g : U => rad _ g.prop)
    stable h (ok mix j keep)
  rwa [Fintype.card_coe] at result

end Ten.Three

namespace Ten.Interval.Row

open Ten.Three Ten.Centres Ten.Involution
universe u
variable {p : Plan} (r : Row p) {n : ℕ} {H : Subgroup (Perm (Fin n))}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)

def Alternative (g : H) (y w ε : ℝ) : Prop :=
  ∃ v : ℝ, ∃ t : ℕ, ∃ W : ℝ, p.x ≤ v ∧ v < y ∧ (n:ℝ)^v = (t:ℝ) ∧
    0 < W ∧ w ≤ W^2 ∧ W^2 ≤ w*(n:ℝ)^(p.charge v+ε) ∧
    p.Data a ξ t (W^2) ∧
    (Hit a ξ p.β W ∨ HeavyPower (zone a ξ (10^12*W)) g r.J (fibres n t) ∨
      manyFixed a ξ W ∨ r.Wide a ξ t W)

theorem withMasks {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {y w U : ℝ} {g : H} {σ : Law H}, p.x ≤ y → y ≤ p.Y → 0 < w →
    (∀ i : ℕ, (Periods.count (Fin n) g i:ℝ) ≤ U) →
    2*r.J*U*(a.gauge ξ).dist g ≤ r.δ*√w → Reached a ξ p.x w →
    σ.rev = σ → σ.inside (a.gauge ξ) (0.00005*(r.R*√w)) → Prescribes σ id (Fin n) →
    Reached a ξ y (w*(n:ℝ)^(p.charge y+ε)) ∨
      ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ U ∧ (n:ℝ)^(0.49992:ℝ) ≤ fixedCount (Fin n) (g^k) ∧
        r.Alternative a ξ (g^k) y w ε := by
  filter_upwards [r.run.{u} he,r.splitExit.{u},eventually_ge_atTop 1] with n test out hn
  intro H E _ _ a ξ y w U g σ lo hi hw bound near start sym small mix
  rcases test a ξ lo hi hw bound near start with hit|⟨k,pos,le,f,st⟩
  · exact .inl hit
  obtain ⟨v,t,W,hx,hy,eq,hw',lb,price,data,ex⟩ := st
  have ht : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_eq (rpow_pos_of_pos
    (by exact_mod_cast (show 0 < n from hn)) v) eq)
  have s : σ.inside (a.gauge ξ) (0.00005*(r.R*W)) := by
    have q := (sqrt_le_sqrt lb).trans_eq (sqrt_sq hw'.le)
    have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q r.radPos.le)
      (by norm_num : (0:ℝ) ≤ 0.00005)
    exact fun x h => (small x h).trans e
  exact .inr ⟨k,pos,le,f,v,t,W,hx,hy,eq,hw',lb,price,data,out a ξ ht hw' sym s mix ex⟩

end Ten.Interval.Row
end

#print axioms Ten.Three.relabel
#print axioms Ten.Interval.Row.splitExit
#print axioms Ten.Three.cosetLaw
#print axioms Ten.Interval.Row.withMasks
