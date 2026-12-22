import Reduction.ReadGrid
import Reduction.ReadScore
import Reduction.ReadClosure
import Reduction.ReadMatrix

/-! §4. Starting with one pin, follow the modular grid until the first return.
We score the actual closed sets, retaining the earlier pins and the original
word radius throughout. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Grid
open Opening

variable {n a N s b j : ℕ} {H R d ρ m L : ℝ} {S : Finset (A n)}
  {P W : Finset (Fin n)}

/-- A column experiment is specified *before* selecting a favourable outcome.
The only probabilistic inputs are the individual hit rates and the pair bound.
The sets obtained by closing the hit columns may depend on the whole draw. -/
def Experiment (S : Finset (A n)) (R : ℝ) (a : ℕ) (P : Finset (Fin n))
    (p : ℝ) (J I : Type) [Fintype J] [Fintype I] : Prop :=
  ∃ Ω : Type, ∃ B : Finset Ω, ∃ μ : Law B, ∃ X Y : J → I → Ω → Prop,
    (∀ w ∈ B, ∀ y x, X y x w → Y y x w) ∧
    (∀ y x, 9/10*p ≤ μ.prob (X y x)) ∧
    (∀ y x, μ.prob (Y y x) ≤ 30*p) ∧
    (∀ u v : J × I, u ≠ v →
      μ.prob (fun w => Y u.1 u.2 w ∧ Y v.1 v.2 w) ≤ (60*p)^2) ∧
    ∀ w ∈ B, ∃ Z D : Finset (Fin n),
      Z.card ≤ P.card + 2*a + 1 ∧ P ⊆ Z ∧ Slot.Preserved S R Z D ∧
      columns X w ≤ (D.card:ℝ) ∧ (D.card:ℝ) ≤ columns Y w

/-- For the sharper score we need load at most 10⁻⁵. In either branch
the number of columns exceeds the target by a factor at least exp ρ / 10⁶. -/
lemma space_for_score {M c x : ℝ} (hp : 0 ≤ ρ) (hn : (N:ℝ)*ρ=L)
    (hs : s < N) (hm : Fits ρ m b) (br : Branch N s b j L m M c x) :
    exp (j*ρ) * exp ρ ≤ 1000000*c := by
  rw [← exp_add]
  rcases br with ⟨lt,jb,rfl,_⟩ | ⟨_,jb,rfl,_⟩
  · have h : (j:ℝ)+1 ≤ N := by exact_mod_cast (show j+1 ≤ N by omega)
    have l : j*ρ + ρ ≤ L := by
      linarith only [hn,mul_le_mul_of_nonneg_right h hp]
    linarith only [exp_le_exp.mpr l,exp_pos L]
  · have h : (j:ℝ)+1 ≤ b := by exact_mod_cast (show j+1 ≤ b by omega)
    have l : j*ρ + ρ ≤ b*ρ := by
      linarith only [mul_le_mul_of_nonneg_right h hp]
    linarith only [exp_le_exp.mpr l,hm.1]

/-- One score applied to the size after closure. No separate favourable
events for lower and upper sizes are selected. -/
theorem advance {J I : Type} [Fintype J] [Fintype I]
    (hr : 9900 ≤ ρ) (hn : (N:ℝ)*ρ=L) (hs : s < N) (hd : 0 < d)
    (lo : ρ ≤ (s:ℝ)*ρ - log d) (hi : (s:ℝ)*ρ - log d < 2*ρ)
    (hm : Fits ρ m b) (hj : 0 < j)
    (br : Branch N s b j L m (matrices ρ m d b s) (Fintype.card J) (Fintype.card I))
    (sample : Experiment S R a P (d/exp L) J I) :
    ∃ Z D : Finset (Fin n),
      Z.card ≤ P.card + 2*a + 1 ∧ P ⊆ Z ∧ Slot.Preserved S R Z D ∧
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

/-- The grid uses the same two-column array width at every step. -/
lemma selections (hr : 9900 ≤ ρ) (ht : 100000*ρ ≤ ((a+2:ℕ):ℝ))
    (hd : 0 < d) (lo : ρ ≤ (s:ℝ)*ρ-log d) (hi : (s:ℝ)*ρ-log d < 2*ρ)
    (hm : Fits ρ m b) :
    Nonempty (Fin (matrices ρ m d b s) ↪ Slot.Pick a 2) := by
  have h := matrix_room hr ht hd lo hi hm
  apply Function.Embedding.nonempty_of_card_le
  simpa [Slot.Pick, Fintype.card_fun] using h.le

/-- The branch experiments are independent of the eventual choice of
the best score. In particular we ask for no postselection estimate. -/
theorem run_from_columns [NeZero n] (hH : 10000 ≤ H)
    (hL : 100000*H ≤ log (n:ℝ)) (ht : 100000*H ≤ ((a+2:ℕ):ℝ))
    (hd : 1/30 ≤ d) (du : d ≤ (n:ℝ)/10^12)
    (grow : ∀ P W : Finset (Fin n), Slot.Preserved S R P W →
      ∀ M : ℕ, (Fin M ↪ Slot.Pick a 2) →
        Experiment S R a P (d/n) (Fin n) (↥W × Fin M))
    (cut : ∀ P W : Finset (Fin n), Slot.Preserved S R P W →
      ∀ M : ℕ, (Fin M ↪ Slot.Pick a 2) →
        Experiment S R a P (d/n) ↥W (Fin M)) :
    ∃ P W : Finset (Fin n), P.card ≤ 1 + ⌈log (n:ℝ)/H⌉₊ * (2*a+1) ∧
      Slot.Preserved S R P W ∧ (W.card:ℝ) ≤ n/10 ∧
      exp (-4*H) ≤ (W.card:ℝ)*(d/n) ∧ (W.card:ℝ)*(d/n) ≤ 1/10^10 := by
  classical
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have dp : 0 < d := by linarith only [hd]
  let U : Finset (Fin n) := {0}
  have card : U.card = 1 := card_singleton _
  have init : Slot.Preserved S R U U := by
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
          Slot.Preserved S R P W ∧ Fits ρ W.card (index N s i) := by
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
            P ⊆ Z ∧ Slot.Preserved S R Z D ∧ Fits ρ D.card (index N s (i+1)) := by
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
theorem run [NeZero n] {k : ℕ} {B : Finset (A n)} {r : ℝ} {G G' : Rel n (a+2)}
    (μ : Law B) (hB : B ⊆ ball S r) (hR : 0 ≤ R) (hr : n*(2*R) ≤ r)
    (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n) (ha : 0 < a)
    (mix : μ.Mixes (Tuples n k) (precision n k))
    (dens : (lists n (a+2)).prob G = d/n)
    (fibre : ∀ i x, ((univ.filter fun y => G' (Function.update x i y)).card:ℝ) ≤ 30*d)
    (c : Carries S r G G') (hH : 10000 ≤ H)
    (hL : 100000*H ≤ log (n:ℝ)) (ht : 100000*H ≤ ((a+2:ℕ):ℝ))
    (hd : 1/30 ≤ d) (du : d ≤ (n:ℝ)/10^12) :
    ∃ P W : Finset (Fin n), P.card ≤ 1 + ⌈log (n:ℝ)/H⌉₊ * (2*a+1) ∧
      Slot.Preserved S R P W ∧ (W.card:ℝ) ≤ n/10 ∧
      exp (-4*H) ≤ (W.card:ℝ)*(d/n) ∧ (W.card:ℝ)*(d/n) ≤ 1/10^10 := by
  have transfer : ∀ g ∈ ball S (3*r), ∀ P x y, arc G P x y →
      arc G' (g.val ∘ P) (g.val x) (g.val y) := by
    intro g hg P x y hit
    exact Slot.Build.arc_move c hg hit
  apply run_from_columns hH hL ht hd du
  · intro T U pres M θ
    obtain ⟨single,cap,pair⟩ := Matrix.wide_bounds hn hk room ha mix dens fibre U θ
    refine ⟨Matrix.Outcome n a,_,Matrix.draw a μ,
      Matrix.wide U θ (arc G),Matrix.wide U θ (arc G'),?_,single,cap,pair,
      Closure.expand hR hr hB transfer pres θ⟩
    intro w _ y x hit
    exact c.sub _ hit
  · intro T U pres M θ
    obtain ⟨single,cap,pair⟩ := Matrix.narrow_bounds hn hk room ha mix dens fibre U θ
    refine ⟨Matrix.Outcome n a,_,Matrix.draw a μ,
      Matrix.narrow U θ (arc G),Matrix.narrow U θ (arc G'),?_,single,cap,pair,
      Closure.shrink hR hr hB transfer pres θ⟩
    intro w _ y x hit
    exact c.sub _ hit

#print axioms run

open Boot

/-- The whole orbit of the stride uses only a linear number of pins
even when the level lies above log n. -/
lemma pin_cost (hn : Large n) (ha : a ≤ Boot.first n) (hh : 10000 ≤ H)
    (upper : 100000*H ≤ log (n:ℝ)) (reach : min (a:ℝ) (log (n:ℝ)) ≤ 100002*H) :
    ((1 + ⌈log (n:ℝ)/H⌉₊ * (2*a+1) : ℕ):ℝ) ≤ 10^36 * log (n:ℝ) := by
  let N := ⌈log (n:ℝ)/H⌉₊
  have hp : 0 < H := by linarith only [hh]
  have lp : 0 < log (n:ℝ) := hn.plus
  have h : ((N:ℝ)-1)*H < log (n:ℝ) := by
    rw [← lt_div_iff₀ hp]
    have z : (N:ℝ) < log (n:ℝ)/H + 1 := Nat.ceil_lt_add_one (div_pos lp hp).le
    linarith only [z]
  have charge : 2*(a:ℝ)+1 ≤ 10^33*H := by
    rcases le_total (a:ℝ) (log (n:ℝ)) with c | c
    · rw [min_eq_left c] at reach
      linarith only [reach,hh]
    · rw [min_eq_right c] at reach
      linarith only [reach,hh,Slot.first_bound hn ha]
  have z := mul_le_mul_of_nonneg_left charge (Nat.cast_nonneg (α:=ℝ) N)
  push_cast
  change 1 + (N:ℝ) * (2*(a:ℝ)+1) ≤ _
  linarith only [z,h,hh,upper]

#print axioms pin_cost

end Babai.Alt.Reading.Grid
end

