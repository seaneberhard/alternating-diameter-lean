import Reduction.ReadGridRun
import Reduction.ReadPlainClosure
import Reduction.ReadPlainMatrix

/-! §4. Follow the modular grid from a single pin, retaining all earlier pins.
The relabelling law and the generators can use permutations of either parity.
Only the numerical grid and score estimates are reused from the previous run. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain.Grid
open Babai.Alt.Opening
open Babai.Alt.Reading.Grid (Fits Branch matrices step_size space_for_score
  selections stride index mesh discrete_scales)

variable {n a N s b j : ℕ} {H R d ρ m L : ℝ} {S : Finset (Perms n)}
  {P W : Finset (Fin n)}

/-- A column experiment is specified *before* selecting a favourable outcome.
The only probabilistic inputs are the individual hit rates and the pair bound.
The sets obtained by closing the hit columns may depend on the whole draw. -/
def Experiment (S : Finset (Perms n)) (R : ℝ) (a : ℕ) (P : Finset (Fin n))
    (p : ℝ) (J I : Type) [Fintype J] [Fintype I] : Prop :=
  ∃ Ω : Type, ∃ B : Finset Ω, ∃ μ : Law B, ∃ X Y : J → I → Ω → Prop,
    (∀ w ∈ B, ∀ y x, X y x w → Y y x w) ∧
    (∀ y x, 9/10*p ≤ μ.prob (X y x)) ∧
    (∀ y x, μ.prob (Y y x) ≤ 30*p) ∧
    (∀ u v : J × I, u ≠ v →
      μ.prob (fun w => Y u.1 u.2 w ∧ Y v.1 v.2 w) ≤ (60*p)^2) ∧
    ∀ w ∈ B, ∃ Z D : Finset (Fin n),
      Z.card ≤ P.card + 2*a + 1 ∧ P ⊆ Z ∧ Plain.Preserved S R Z D ∧
      columns X w ≤ (D.card:ℝ) ∧ (D.card:ℝ) ≤ columns Y w

/-- One score applied to the size after closure. No separate favourable
events for lower and upper sizes are selected. -/
theorem advance {J I : Type} [Fintype J] [Fintype I]
    (hr : 9900 ≤ ρ) (hn : (N:ℝ)*ρ=L) (hs : s < N) (hd : 0 < d)
    (lo : ρ ≤ (s:ℝ)*ρ - log d) (hi : (s:ℝ)*ρ - log d < 2*ρ)
    (hm : Fits ρ m b) (hj : 0 < j)
    (br : Branch N s b j L m (matrices ρ m d b s) (Fintype.card J) (Fintype.card I))
    (sample : Experiment S R a P (d/exp L) J I) :
    ∃ Z D : Finset (Fin n),
      Z.card ≤ P.card + 2*a + 1 ∧ P ⊆ Z ∧ Plain.Preserved S R Z D ∧
      Fits ρ D.card j := by
  classical
  obtain ⟨Ω,B,μ,X,Y,sub,lower,upper,pairs,closed⟩ := sample
  choose! Z D valid using closed
  have hp : 0 ≤ ρ := by linarith only [hr]
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have gap : exp ρ ≤ exp (j*ρ) := exp_le_exp.mpr (le_mul_of_one_le_left hp j1)
  have space := space_for_score hp hn hs hm br
  obtain ⟨base,round,_⟩ := step_size hr hn hs hd lo hi hm hj br
  obtain ⟨ht,small⟩ := score_load (load:=(Fintype.card I:ℝ)*(d/exp L)) (c:=(Fintype.card J:ℝ))
    (T:=(Fintype.card J:ℝ)*Fintype.card I*(d/exp L)) hr
    (mul_assoc _ _ _) (Nat.cast_nonneg _) gap space base round
  obtain ⟨w,hw,low,high⟩ := select_closed_columns μ X Y (fun w => ((D w).card:ℝ))
    rfl ht small sub (fun w hw => (valid w hw).2.2.2) lower upper pairs
  obtain ⟨pc,extend,preserve,_⟩ := valid w hw
  obtain ⟨u,v⟩ := score_next_size base round low high
  exact ⟨Z w,D w,pc,extend,preserve,by norm_num at u ⊢; exact u.le,
    by norm_num at v ⊢; exact v.le⟩

/-- The branch experiments are independent of the eventual choice of
the best score. In particular we ask for no postselection estimate. -/
theorem run_from_columns [NeZero n] (hH : 10000 ≤ H)
    (hL : 100000*H ≤ log (n:ℝ)) (ht : 100000*H ≤ ((a+2:ℕ):ℝ))
    (hd : 1/30 ≤ d) (du : d ≤ (n:ℝ)/10^12)
    (grow : ∀ P W : Finset (Fin n), Plain.Preserved S R P W →
      ∀ M : ℕ, (Fin M ↪ Slot.Pick a 2) →
        Experiment S R a P (d/n) (Fin n) (↥W × Fin M))
    (cut : ∀ P W : Finset (Fin n), Plain.Preserved S R P W →
      ∀ M : ℕ, (Fin M ↪ Slot.Pick a 2) →
        Experiment S R a P (d/n) ↥W (Fin M)) :
    ∃ P W : Finset (Fin n), P.card ≤ 1 + ⌈log (n:ℝ)/H⌉₊ * (2*a+1) ∧
      Plain.Preserved S R P W ∧ (W.card:ℝ) ≤ n/10 ∧
      exp (-4*H) ≤ (W.card:ℝ)*(d/n) ∧ (W.card:ℝ)*(d/n) ≤ 1/10^10 := by
  classical
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have dp : 0 < d := by linarith only [hd]
  let U : Finset (Fin n) := {0}
  have card : U.card = 1 := card_singleton _
  have init : Plain.Preserved S R U U := by
    intro g _ pins x hx
    rw [pins x hx]
    exact hx
  by_cases hu : d < exp (log (n:ℝ) - 3*H)
  · let N := ⌈log (n:ℝ)/H⌉₊
    let ρ := log (n:ℝ)/(N:ℝ)
    let s := ⌈log d / ρ⌉₊ + 1
    obtain ⟨_,hρ,hρH,hn⟩ := mesh hH hL
    obtain ⟨_,hs,lo,hi⟩ := stride hH hρ hρH hn hd hu
    obtain ⟨t,tn,_,_,_,steps,finish⟩ := discrete_scales hH hL hd hu
    have hr : 9900 ≤ ρ := by
      change 99/100*H ≤ ρ at hρ
      linarith only [hH,hρ]
    have ha : 100000*ρ ≤ ((a+2:ℕ):ℝ) := by
      change ρ ≤ H at hρH
      linarith only [hρH,ht]
    have follow (i : ℕ) (it : i ≤ t) :
        ∃ P W : Finset (Fin n), P.card ≤ 1 + i*(2*a+1) ∧
          Plain.Preserved S R P W ∧ Fits ρ W.card (index N s i) := by
      induction i with
      | zero =>
        refine ⟨U,U,by simp [card],init,?_⟩
        norm_num [Fits, index, card]
      | succ i ih =>
        obtain ⟨P,W,budget,pres,fit⟩ := ih (by omega)
        obtain ⟨next,_,cases⟩ := steps i it
        let M := matrices ρ W.card d (index N s i) s
        obtain ⟨θ⟩ := selections hr ha dp lo hi fit
        have step : ∃ Z D : Finset (Fin n), Z.card ≤ P.card + 2*a + 1 ∧
            P ⊆ Z ∧ Plain.Preserved S R Z D ∧ Fits ρ D.card (index N s (i+1)) := by
          rcases cases with left | right
          · have ex := grow P W pres M θ
            rw [← exp_log np] at ex
            refine advance hr hn hs dp lo hi fit next ?_ ex
            left
            exact ⟨left.1,left.2,by rw [Fintype.card_fin,exp_log np],
              by rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul]⟩
          · have ex := cut P W pres M θ
            rw [← exp_log np] at ex
            refine advance hr hn hs dp lo hi fit next ?_ ex
            right
            exact ⟨right.1,right.2,by rw [Fintype.card_coe],by rw [Fintype.card_fin]⟩
        obtain ⟨Z,D,bound,_,saved,size⟩ := step
        refine ⟨Z,D,?_,saved,size⟩
        rw [Nat.succ_mul]
        omega
    obtain ⟨P,W,budget,pres,fit⟩ := follow t le_rfl
    have last := finish W.card fit
    rw [exp_log np, mul_div_assoc] at last
    exact ⟨P,W,budget.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ tn.le) _),
      pres,last⟩
  · have h : exp (-4*H) ≤ d/n := by
      apply (le_div_iff₀ np).mpr
      rw [show exp (-4*H)*(n:ℝ) = exp (log (n:ℝ) - 4*H) by
        rw [sub_eq_add_neg, show -(4*H) = -4*H by ring,exp_add,exp_log np,mul_comm]]
      exact (exp_le_exp.mpr (by linarith only [hH] : log (n:ℝ)-4*H ≤ log (n:ℝ)-3*H)).trans
        (le_of_not_gt hu)
    have l : 10 ≤ (n:ℝ) := by linarith only [hd,du]
    have up : d/n ≤ 1/10^10 := (div_le_iff₀ np).mpr (by linarith only [du,np])
    refine ⟨U,U,by simp [card],init,?_⟩
    rw [card,Nat.cast_one,one_mul]
    exact ⟨by linarith only [l],h,up⟩

open Classical Slot

/-- §4 with the concrete array and conjugated closure. The word used for
relabeling is drawn in B ⊆ ball S r. All closure paths cost at most n(2R),
so the same r works at every step. -/
theorem run [NeZero n] {k : ℕ} {B : Finset (Perms n)} {r : ℝ} {G G' : Rel n (a+2)}
    (μ : Law B) (hB : B ⊆ ball S r) (hR : 0 ≤ R) (hr : n*(2*R) ≤ r)
    (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n) (ha : 0 < a)
    (mix : μ.Mixes (Tuples n k) (precision n k))
    (dens : (lists n (a+2)).prob G = d/n)
    (fibre : ∀ i x, ((univ.filter fun y => G' (Function.update x i y)).card:ℝ) ≤ 30*d)
    (c : Plain.Carries S r G G') (hH : 10000 ≤ H)
    (hL : 100000*H ≤ log (n:ℝ)) (ht : 100000*H ≤ ((a+2:ℕ):ℝ))
    (hd : 1/30 ≤ d) (du : d ≤ (n:ℝ)/10^12) :
    ∃ P W : Finset (Fin n), P.card ≤ 1 + ⌈log (n:ℝ)/H⌉₊ * (2*a+1) ∧
      Plain.Preserved S R P W ∧ (W.card:ℝ) ≤ n/10 ∧
      exp (-4*H) ≤ (W.card:ℝ)*(d/n) ∧ (W.card:ℝ)*(d/n) ≤ 1/10^10 := by
  have transfer : ∀ g ∈ ball S (3*r), ∀ P x y, arc G P x y →
      arc G' (g ∘ P) (g x) (g y) := by
    intro g hg P x y hit
    exact Plain.arc_move c hg hit
  apply run_from_columns hH hL ht hd du
  · intro T U pres M θ
    obtain ⟨single,cap,pair⟩ := Plain.Matrix.wide_bounds hn hk room ha mix dens fibre U θ
    refine ⟨Plain.Matrix.Outcome n a,_,Plain.Matrix.draw a μ,
      Plain.Matrix.wide U θ (arc G),Plain.Matrix.wide U θ (arc G'),?_,single,cap,pair,
      Plain.Closure.expand hR hr hB transfer pres θ⟩
    intro w _ y x hit
    exact c.sub _ hit
  · intro T U pres M θ
    obtain ⟨single,cap,pair⟩ := Plain.Matrix.narrow_bounds hn hk room ha mix dens fibre U θ
    refine ⟨Plain.Matrix.Outcome n a,_,Plain.Matrix.draw a μ,
      Plain.Matrix.narrow U θ (arc G),Plain.Matrix.narrow U θ (arc G'),?_,single,cap,pair,
      Plain.Closure.shrink hR hr hB transfer pres θ⟩
    intro w _ y x hit
    exact c.sub _ hit

#print axioms run

end Babai.Alt.Reading.Plain.Grid
end

