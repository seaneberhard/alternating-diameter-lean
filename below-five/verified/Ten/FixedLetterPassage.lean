import Ten.PrepareTemplate
import Ten.RoutingCatalogue

section
/-!
# The data retained on finding a permutation with many fixed letters
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W u x y z s α β P B M Q ε : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

def Signal (D : Law.Gauge L) (R α B : ℝ) :=
  ∃ g : L, D.dist g ≤ 10^15*R ∧ g ≠ 1 ∧
    (((n:ℝ)^α ≤ F g ∧ (g*g ≠ 1 ∨ 1-α ≤ B)) ∨ (n:ℝ)^(0.85:ℝ) ≤ F g)

theorem signalOfExit (h : Hit ρ ξ α R ∨ manyFixed ρ ξ R) :
    Signal (ρ.gauge ξ) R α B := by
  rcases h with ⟨g,c,a,f⟩ | ⟨g,c,a,f⟩
  · have ne : g ≠ 1 := by intro e; simp [e] at a
    exact ⟨g,c,ne,.inl ⟨f.le,.inl (by rwa [← pow_two])⟩⟩
  exact ⟨g,c,a,.inr f⟩

theorem signalOfFixed (h : D.dist g ≤ 10^15*R) (ng : g ≠ 1)
    (f : (n:ℝ)^α ≤ F g) (b : 1-α ≤ B) : Signal D R α B :=
  ⟨g,h,ng,.inl ⟨f,.inr b⟩⟩

theorem Signal.raise (h : Signal D R α B) (le : R ≤ S) : Signal D S α B := by
  obtain ⟨w,dw,v⟩ := h
  exact ⟨w,dw.trans (mul_le_mul_of_nonneg_left le (by positivity)),v⟩

theorem prepareSignal (ps : 1/2 < s) (ss : s ≤ 0.85) (gap : β < 2*s-1)
    (sp : s < 1-P) (a : 0 < α) (b : α ≤ 1) (h : β < α)
    (hb : 0 ≤ B) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L} {R : ℝ}
      {p : Law L}, Ready p D R → 0 ≤ R → Signal D R α B →
      Found D (R*(n:ℝ)^(B+ε)) β P := by
  have c := prepare ps (by linarith) gap sp a b h hb (half_pos e)
  have d := prepare ps (by linarith) gap sp (by norm_num : (0:ℝ) < 0.85)
    (by norm_num) (by linarith) hb (half_pos e)
  filter_upwards [c,d,largePower (half_pos e) (10^15),eventually_ge_atTop 1]
    with n ca cb price hn
  rintro L D R p ready hr ⟨g,dg,ng,opt⟩
  have inc : R ≤ R*(n:ℝ)^(ε/2) :=
    le_mul_of_one_le_right hr (by linarith only [price])
  have dist : D.dist g ≤ R*(n:ℝ)^(ε/2) :=
    dg.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left price hr)
  have eq : R*(n:ℝ)^(ε/2)*(n:ℝ)^(B+ε/2)=R*(n:ℝ)^(B+ε) := by
    rw [mul_assoc,← rpow_add (by positivity),show ε/2+(B+ε/2)=B+ε by ring]
  rw [← eq]
  rcases opt with ⟨many,ok⟩|many
  · exact ca (ready.enlarge inc) (hr.trans inc) ng dist many (ok.imp_right Or.inr)
  exact cb (ready.enlarge inc) (hr.trans inc) ng dist many (.inr (.inl ss))

end Ten.Passage
end

/-!
## Concatenating transfers while paying for the preparation once
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W u x y z s α β P B M Q ε : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

theorem Seed.Gain.future (h : Seed.Gain.{v} β P y M) : Future.{v} u β P y M := by
  intro ε he
  filter_upwards [h ε he] with n step
  intro L E _ _ ρ ξ p g R s
  exact step (p:=p) (h:=g) ⟨s.even,s.ready,s.positive,s.template,s.short⟩

theorem Future.next (e : Future.{v} u β P x M) (a : Future.{v} x β P y Q)
    (lo : 0 ≤ M) (hi : 0 ≤ Q) : Future.{v} u β P y (M+Q) := by
  intro ε he
  filter_upwards [e _ (half_pos he),a _ (half_pos he),eventually_ge_atTop 1] with n h t hn
  intro L E _ _ ρ ξ p g R s
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have k := purseBase np R (show 0 ≤ M+ε/2 by linarith)
  have l : R ≤ √(purse n R (M+ε/2)) := le_sqrt_of_sq_le k
  rcases h s with stop|tr
  · exact .inl (fun x hx => (stop x hx).trans (purseMono np R (by linarith)))
  have z : Source ρ ξ p g (√(purse n R (M+ε/2))) x β P :=
    ⟨s.even,s.ready.enlarge l,sqrt_nonneg _,tr.weaken
      (sq_sqrt ((sq_nonneg _).trans k)).ge,s.template,s.short.trans l⟩
  have out := t z
  rwa [Seed.purseCompose (zero_lt_one.trans_le np),
    show M+ε/2+(Q+ε/2)=M+Q+ε by ring] at out

theorem scalePurse (hn : 0 < (n:ℝ)) (R B M : ℝ) :
    purse n (R*(n:ℝ)^B) M = purse n R (B+M) := by
  unfold purse
  rw [mul_pow,← rpow_mul_natCast (Nat.cast_nonneg _),mul_assoc,← rpow_add hn]
  push_cast
  ring_nf

def Credit (ρ : Acting L E) (ξ : E) (u W : ℝ) := u = 0 ∨ Reached ρ ξ u W

theorem Credit.weaken (c : Credit ρ ξ u W) (le : W ≤ S) : Credit ρ ξ u S :=
  c.imp_right (fun t => t.weaken le)

theorem Credit.trace (c : Credit ρ ξ u (R^2)) (ready : Ready p (ρ.gauge ξ) R)
    (l : 1 ≤ Start.first n) (h : Start.first n ≤ n) (le : 2*R ≤ S) (rh : 0 ≤ R) :
    Reached ρ ξ u (S^2) := by
  have b : 4*R^2 ≤ S^2 := by nlinarith only [pow_le_pow_left₀ (by positivity) le 2]
  rcases c with rfl|tr
  · exact ⟨Start.first n,by rw [rpow_zero];exact_mod_cast l,h,ready.trace.weaken b⟩
  exact tr.weaken (by nlinarith)

end Ten.Passage
end

#print axioms Ten.Passage.signalOfExit
#print axioms Ten.Passage.signalOfFixed
#print axioms Ten.Passage.prepareSignal
#print axioms Ten.Passage.Seed.Gain.future
#print axioms Ten.Passage.Future.next
#print axioms Ten.Passage.scalePurse
#print axioms Ten.Passage.Credit.trace
end

section
/-!
# The full passage from a fixed-letter test to a higher trace or short three-cycles
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W u x y z s α β P B M Q ε : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

def Pass (u α B y M : ℝ) := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {R : ℝ},
      L ≤ alternatingGroup (Fin n) → Ready p (ρ.gauge ξ) R → 0 ≤ R →
      Credit ρ ξ u (R^2) → Signal (ρ.gauge ξ) R α B →
      Outcome ρ ξ y (purse n R (M+ε))

theorem Pass.weak (q : Pass.{v} u α B y M) (h : M ≤ Q) : Pass.{v} u α B y Q := by
  intro ε he
  filter_upwards [q ε he,eventually_ge_atTop 1] with n a hn
  intro L E _ _ ρ ξ p R even ready hr tr sg
  exact (a even ready hr tr sg).weaken (purseMono (by exact_mod_cast hn) _ (add_le_add h le_rfl))

theorem Future.pass (q : Future.{v} u β P y M)
    (ps : 1/2 < s) (ss : s ≤ 0.85) (gap : β < 2*s-1) (sp : s < 1-P)
    (a : 0 < α) (b : α ≤ 1) (h : β < α) (hb : 0 ≤ B) (hm : 0 ≤ M) :
    Pass.{v} u α B y (B+M) := by
  intro ε he
  filter_upwards [prepareSignal ps ss gap sp a b h hb (half_pos he),q _ (half_pos he),
    Start.smallFinish.{v} he,firstSize,largePower (half_pos he) 2,eventually_ge_atTop 1]
    with n prep go finish sz price hn
  intro L E _ _ ρ ξ p R even ready rh tr sg
  let S := R*(n:ℝ)^(B+ε/2)
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le np
  have l : 2*R ≤ S := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (price.trans (rpow_le_rpow_of_exponent_le np (by linarith))) rh
  have inc : R ≤ S := by linarith
  have sp : 0 ≤ S := rh.trans inc
  have eq : purse n S (M+ε/2) = purse n R (B+M+ε) := by
    rw [show S=R*(n:ℝ)^(B+ε/2) from rfl,scalePurse pn,show B+ε/2+(M+ε/2)=B+M+ε by ring]
  rw [← eq]
  rcases prep ready rh sg with sm|⟨w,temp,dw⟩
  · have ssq : √(S^2) = S := sqrt_sq sp
    have cy := finish ρ ξ even ready (sq_nonneg S) (by rwa [ssq]) (by rwa [ssq])
    exact .inl fun v hv => (cy v hv).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le np (by linarith)) (sq_nonneg _))
  exact go (h:=w) (p:=p) ⟨even,ready.enlarge inc,sp,
    tr.trace ready (by have := sz.1;omega) sz.2.1 l rh,temp,dw⟩

end Ten.Passage
end

/-!
## The two explicit fixed-letter estimates
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W u x y z s α β P B M Q ε : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

namespace Tables
variable {a : ℝ} {c : Offer}

def target (y : ℝ) := (1+y)/2+0.00000001
def spare (y : ℝ) := (1-y)/4-0.00015

theorem route (q : Future.{v} u (target y) (spare y) y M) (pos : 0 < y)
    (top : y ≤ 0.361) (alpha : target y < α) (b : α ≤ 1)
    (hb : 0 ≤ B) (hm : 0 ≤ M) : Pass.{v} u α B y (B+M) := by
  unfold target spare at *
  apply q.pass (s:=(3+y)/4+0.00004) <;> linarith

theorem zero (pos : 0 < y) (top : y ≤ 0.28) (alpha : target y < α) (b : α ≤ 1)
    (hb : 0 ≤ B) : Pass.{v} u α B y (B+2.734494*y) := by
  have h := initial.{v} (β:=target y) (P:=spare y) pos top
    (by unfold target;linarith) (by unfold spare;linarith) (by unfold spare;linarith)
  exact route h.future pos (by linarith) alpha b hb (by positivity)

def bill (c : Offer) (a y : ℝ) := a/2+scaled c.W*(y-a)

theorem billNN (c : Offer) (h : 0 ≤ a) (le : a ≤ y) : 0 ≤ bill c a y := by
  unfold bill scaled
  have := sub_nonneg.mpr le
  positivity

theorem catalogue (hc : c ∈ menu) (top : y ≤ 0.361)
    (alpha : target y < α) (b : α ≤ 1) (hb : 0 ≤ B)
    (m : Move u (target y) (spare y) a (scaled c.e) y (scaled c.B)) :
    Pass.{v} u α B y (B+bill c a y) :=
  route (transfer c hc m) (m.width.trans_lt m.leaves) top alpha b hb (billNN c m.width m.leaves.le)
end Tables

end Ten.Passage
end

#print axioms Ten.Passage.Pass.weak
#print axioms Ten.Passage.Future.pass
#print axioms Ten.Passage.Tables.route
#print axioms Ten.Passage.Tables.zero
#print axioms Ten.Passage.Tables.catalogue
end
