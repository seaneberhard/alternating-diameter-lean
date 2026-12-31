import Lifting.TwoScales
import Route.Step08

/-!
# The projected action of the unit-radius supply

The proof uses the restriction construction from Improved.Lift and
Improved.Projection. The cost of the short letters here is two, and
the larger alphabet enters only at the end of a word.
-/
open Real Equiv Filter Finset Babai Babai.Alt Babai.Alt.Slot Vtlean.NonVN
open Diameter250 Diameter250.Initial Diameter250.Later
open Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace StartLaw

variable {n k m t d j b : ℕ} {R r : ℝ} {D : Ten.Law.Gauge (A n)}
    {S B : Finset (A n)} {g : A n} {I P : Finset (Fin n)} {G H : Arcs n}

open Equiv.Perm
theorem three (hn : Tall n) (h : Separate S B) (mix : Level B 1 2) (top : 3 ≤ stop n) :
    Grows B (1+(3*(10*1)+3*(10*1))) 3 (Tri.margin n^5*1) := by
  by_contra fail
  have f := hn.plus
  obtain ⟨P,G,H,d,q,t⟩ := scaled_obstruction (k:=1) (r:=10*1) hn
    (Tri.margin_size hn).1 (by unfold fine;positivity : 0 < fine n) (finer hn)
    (Tri.margin_size hn).2 (by push_cast;linarith only [spare_delta hn]) top
    (by norm_num) zero_le_one (Grows.base (by decide) mix) le_rfl fail
  obtain ⟨ν,e⟩ := Duo.draw_of_level hn mix
  obtain ⟨T,c,w⟩ := Duo.clipped e zero_le_one q t
  obtain ⟨g,hg,p,m⟩ := h.escape hn T (c.trans_lt (Duo.allowance_lt hn))
  rw [UnitTri.anchor,mul_one] at hg
  exact m.not_ge (w g ⟨ball_mono (by norm_num : (1:ℝ) ≤ 8*1) (h.includeShort hg),p⟩)

variable (e : Active I m)

def available (S : Finset (A n)) := e.restrictSet (ball S 2)

theorem liftProduct (l : List (A m))
    (h : ∀ a ∈ l, a ∈ available e S ∨ a⁻¹ ∈ available e S) :
    e.extend l.prod ∈ ball S ((l.length:ℝ)*2) := by
  induction l with
  | nil => rw [List.prod_nil,map_one];exact one_ball _ _
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    have ha : e.extend a ∈ ball S 2 := by
      rcases h.1 with u|u
      · exact e.restrict_iff.mp u
      simpa only [map_inv,inv_inv] using mem_ball_inv (e.restrict_iff.mp u)
    rw [List.prod_cons,map_mul,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact mem_ball_mul (by positivity) (by positivity) ha (ih h.2)

theorem liftWords (h : Separate S B) (le : m ≤ n) {g : A m}
    (small : g ∈ ball (available e S) ((m:ℝ)*2)) : e.extend g ∈ ball B 1 := by
  obtain ⟨l,a,c,rfl⟩ := (mem_ball_iff (by positivity)).mp small
  apply h.cover
  apply ball_mono _ (liftProduct e l a)
  linarith only [c,Nat.cast_le (α:=ℝ) |>.mpr le]

theorem reducedEscape (h : Separate S B) (hn : Tall n) (hm : Tall m) (le : m ≤ n)
    (small : I.card ≤ stop n) : ShortEscape (available e S) := by
  intro T cap
  obtain ⟨g,hg,p,a⟩ := h.fixer hn _ (e.pin_cost hn hm le small cap)
  have u := e.undo (v:=g) (fun i hi => p i (mem_union_left _ hi))
  have hit : e.project g ∈ available e S := e.restrict_iff.mpr (by rwa [u])
  refine ⟨e.project g,subset_ball (by norm_num) hit,?_,?_⟩
  · intro i hi
    apply e.injective_letter
    rw [← e.extends_on,u]
    exact p _ (mem_union_right _ (mem_image_of_mem _ hi))
  have b := e.support (e.project g)
  rw [u] at b
  exact le.trans_lt (a.trans_le (Nat.mul_le_mul_left _ b))

theorem reducedShifts (h : Separate S B) (le : m ≤ n)
    (a : Full B 1 k P G H d) :
    Shifts (available e S) ((m:ℝ)*2) (e.restrictSet (ball B 1)) (e.rest P)
      (e.graph G) (e.graph H) := by
  intro v hv g hg pin x y he
  let w := v*g*v⁻¹
  have hw : e.extend w ∈ ball B (3*1) := by
    unfold w
    rw [map_mul,map_mul,map_inv]
    exact ball_mono (by norm_num : (1:ℝ)+2*1 ≤ 3*1)
      (conjugate_length zero_le_one zero_le_one (liftWords e h le hg) (e.restrict_iff.mp hv))
  have fix : Pins (e.extend w) P := by
    intro z hz
    by_cases zi : z ∈ I
    · exact e.extends_off w _ zi
    obtain ⟨i,rfl⟩ := e.covers zi
    rw [e.extends_on]
    apply congrArg e.letter
    change v.val (g.val (v.val.symm i)) = i
    rw [pin _ (mem_image_of_mem _ (e.rest_mem.mpr hz)),apply_symm_apply]
  have s := a.acts _ hw fix (e.edge.mp he)
  have move (i : Fin m) : (e.extend w).val (e.letter (v.val i)) = e.letter (v.val (g.val i)) := by
    rw [e.extends_on]
    change e.letter (v.val (g.val (v.val.symm (v.val i)))) = _
    rw [symm_apply_apply]
  rw [move,move] at s
  exact e.edge.mpr s

end StartLaw
end

#print axioms StartLaw.three
#print axioms StartLaw.liftProduct
#print axioms StartLaw.liftWords
#print axioms StartLaw.reducedEscape
#print axioms StartLaw.reducedShifts

/-!
## Expansion and transport of a full block at the cost of a fixed alphabet

This is the induction of Improved.Block with separate displacement
allowances for shifts and for the sampling law.
-/
open Real Equiv Filter Finset Babai Babai.Alt Babai.Alt.Slot Vtlean.NonVN
open Diameter250 Diameter250.Initial Diameter250.Later
open Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace StartLaw

variable {n k m t d j b : ℕ} {R r : ℝ} {D : Ten.Law.Gauge (A n)}
    {S B : Finset (A n)} {g : A n} {I P : Finset (Fin n)} {G H : Arcs n}

theorem extendOnce {L : ℕ} (hn : Tall n) (amp : Ample n) (h : Separate S B)
    (low : 4 ≤ b) (mix : Level B 1 b) (above : b < k+2) (locality : k+2 ≤ b+width n)
    (top : k+2 ≤ stop n) (hR : 0 ≤ R) (large : 1 ≤ L)
    (gap : Grows B R (k+1) L) : Grows B (R+(3*1+3*1)) (k+2) (toll*L) := by
  by_contra miss
  obtain ⟨P,G,H,d,q⟩ := obstruction hn top zero_le_one hR gap large miss
  have p := q.pins
  obtain ⟨I,sub,size⟩ := exists_subset_card_eq (by omega : b-4 ≤ P.card)
  let m := Fintype.card {x : Fin n // x ∉ I}
  let e : Active I m := (Fintype.equivFin _).symm
  have total : m + I.card = n := by
    unfold m
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
    have y := mix.1
    omega
  have near := ample_size hn (by omega : I.card ≤ stop n) total
  have hm := amp m near
  have lm : m ≤ n := by omega
  obtain ⟨ν,hν⟩ := e.sampling hn hm lm (by omega : I.card+4 ≤ b) mix
  have z := e.diagram q sub hm total (by have := width_le hm near hn;omega)
  let o : Scene (available e S) ((m:ℝ)*2) :=
    ⟨_,_,_,_,_,ν,z,reducedShifts e h lm q,le_rfl,hν⟩
  exact o.impossible (reducedEscape e h hn hm lm (by omega))

theorem extendSeveral (hn : Tall n) (amp : Ample n) (h : Separate S B) (low : 4 ≤ b)
    (mix : Level B 1 b) (locality : j ≤ width n) (top : b+j ≤ stop n) :
    Grows B (1+6*(j:ℝ)) (b+j) (toll^j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero,pow_zero,Nat.add_zero]
    exact Grows.base (by omega) mix
  | succ j ih =>
    have prev : Grows B (1+6*(j:ℝ)) (b+j) (toll^j) := ih (by omega) (by omega)
    rw [pow_succ',Nat.cast_succ,
      show 1+6*((j:ℝ)+1) = (1+6*(j:ℝ)) + (3*1+3*1) by ring,
      show b+(j+1)=b+j-1+2 by omega]
    rw [show b+j=b+j-1+1 by omega] at prev
    intro X Y push small
    exact extendOnce (k:=b+j-1) hn amp h low mix (by omega) (by omega) (by omega)
      (by positivity) (pow_pos toll_pos j) prev push small

theorem widthEnough (_hn : Tall n) : blockH n ≤ width n := by
  have u : (blockH n:ℝ) ≤ sqrtLog n/10 := Nat.floor_le (by have := sqrtLog_nn n;positivity)
  have v : sqrtLog n ≤ (root n:ℝ) := Nat.le_ceil _
  have z : 4*blockH n ≤ root n := by
    exact_mod_cast (show 4*(blockH n:ℝ) ≤ root n by linarith)
  unfold width
  omega

theorem targetFits (hn : Tall n) : targetH n ≤ stop n := by
  apply max_le
  · refine le_trans ?_ (root_stop hn)
    have f := widthEnough hn
    unfold width at f
    have := root_big hn
    omega
  rw [stop,ht hn]
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  have hi : 0 ≤ log (log (n:ℝ)) := by linarith only [hn.deep]
  exact div_le_div_of_nonneg_right (by linarith only [hn.plus]) hi

theorem priceBlock (hn : Tall n) :
    step n^width n ≤ pathCost n := by
  have l : width n ≤ root n := Nat.div_le_self _ _
  rw [step,← exp_nat_mul,pathCost,scaleExp,exp_le_exp]
  change _ ≤ 1000000*√(log (n:ℝ))
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr l,root_hi hn,Nat.cast_nonneg (α:=ℝ) (root n)]

theorem reachSeveral (hn : Tall n) (amp : Ample n) (h : Separate S B) (low : 4 ≤ b)
    (mix : Level B 1 b) (locality : j ≤ blockH n) (top : b+j ≤ stop n) :
    Reaches (ball B (pathCost n)) (Tuples n (b+j)) := by
  have loc := locality.trans (widthEnough hn)
  have gap : Grows B (1+6*(j:ℝ)) (b+j) (toll^j) := extendSeveral hn amp h low mix loc top
  have big : height n ≤ (width n:ℝ) := by
    have v : root n ≤ 5*width n := by
      unfold width
      have := root_big hn
      omega
    have u : (root n:ℝ) ≤ 5*width n := by exact_mod_cast v
    linarith only [u,root_lo hn,lowerH hn]
  have c : ((b+j:ℕ):ℝ) ≤ log (n:ℝ) :=
    (Nat.cast_le.mpr top).trans (by linarith only [short_stop hn,hn.plus])
  apply (gap.transport hn (by positivity) c).mono
  exact ball_mono ((pay_block_aux toll_pos toll_log hn loc big).trans (priceBlock hn))

end StartLaw
end

#print axioms StartLaw.extendOnce
#print axioms StartLaw.extendSeveral
#print axioms StartLaw.widthEnough
#print axioms StartLaw.targetFits
#print axioms StartLaw.priceBlock
#print axioms StartLaw.reachSeveral

/-!
## The local transports for the three volume regimes
-/
open Real Equiv Filter Finset Babai Babai.Alt Babai.Alt.Slot Vtlean.NonVN
open Diameter250 Diameter250.Initial Diameter250.Later
open Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace StartLaw

variable {n k m t d j b : ℕ} {R r : ℝ} {D : Ten.Law.Gauge (A n)}
    {S B : Finset (A n)} {g : A n} {I P : Finset (Fin n)} {G H : Arcs n}

theorem firstTransports (hn : Tall n) (pay : 122*(countH n:ℝ) ≤ pathCost n)
    (steps : Grows B r k (Tri.margin n^5*1)) (pos : 0 ≤ r)
    (cost : r ≤ 61) (small : k ≤ stop n) :
    Reaches (ball B (pathCost n)) (Tuples n k) := by
  have c : (k:ℝ) ≤ log (n:ℝ) :=
    (Nat.cast_le.mpr small).trans (by linarith only [short_stop hn,hn.plus])
  apply (steps.transport hn pos c).mono
  apply ball_mono
  have e : countSteps n (Tri.margin n^5*1) = countH n := by
    rw [countSteps,countH,Nat.mul_one,Nat.cast_pow]
    rfl
  rw [e]
  linarith only [pay,mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) (countH n))]

theorem localTransport (hn : Tall n) (amp : Ample n) (h : Separate S B)
    (pay : 122*(countH n:ℝ) ≤ pathCost n)
    (step : localLevels n k t) (mix : Level B 1 k) :
    Reaches (ball B (pathCost n)) (Tuples n t) := by
  have small := (localEnd step).trans (targetFits hn)
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨a,c,d,_⟩
  · exact firstTransports hn pay (three hn h mix small) (by norm_num) (by norm_num) small
  · exact firstTransports hn pay (four hn h mix small) (by norm_num) (by norm_num) small
  have q := reachSeveral (j:=t-k) hn amp h a mix (by omega) (by omega)
  rwa [Nat.add_sub_of_le c] at q

theorem transports : ∀ᶠ n : ℕ in atTop, OnTransports n := by
  filter_upwards [eventually_tall,eventually_ample,roomSmallLetters,shortPathCost] with n hn amp fit pay
  intro D _ q seed k t R r _ step tuned
  have sep := separateLetters r fit.1 fit.2 q seed (by linarith only [hn.L])
  have room := hn.toLarge.room ((stop_first hn).trans (Babai.Alt.Boot.first_stage hn.toLarge).top)
  have tk := (localEnd step).trans (targetFits hn)
  have kt : k ≤ t := by rcases step with h|h|h <;> omega
  have mix := oneLetter tuned (by omega)
  exact readTransport ((rpow_nonneg (Nat.cast_nonneg _) _).trans r)
    (zero_le_one.trans (path_ge _)) (by omega) (localTransport hn amp sep pay step mix)

end StartLaw
end

#print axioms StartLaw.firstTransports
#print axioms StartLaw.localTransport
#print axioms StartLaw.transports
