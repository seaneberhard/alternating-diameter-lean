import Ten.OperatorEnergy

/-!
# An invariant for costs across blocks

Budget a x p M w is the squared allowance w at time M for an
independent quotient of p. It bounds both the M-step energy and
M times the one-step energy. A single initial loss of two suffices.
-/

open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten.Acting

open Charge

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting G E) [Fintype G] (x : E) (p q : Law G) (m : ℕ)

def rmsSq : ℝ := ∑ g, p.w g * (a.gauge x).dist g ^ 2

theorem rmsIdentity : a.rmsSq x p = 2*D (a.walk p) x := a.energy p x

def Budget (w : ℝ) : Prop :=
  ∃ b, Cost (a.walk p.gram) x b ∧ 4*m*b ≤ w

theorem firstBudget : a.Budget x p m (2*m*a.rmsSq x p.gram) := by
  refine ⟨_,(a.symGram p).initial (a.gramPositive p) x,?_⟩
  rw [rmsIdentity]
  exact le_of_eq (by ring)

variable {a x p m} {w : ℝ}

theorem Budget.grow (h : a.Budget x p m w) {u : ℝ} (hu : w ≤ u) : a.Budget x p m u := by
  obtain ⟨b,c,d⟩ := h
  exact ⟨b,c,d.trans hu⟩

theorem Budget.cost (h : a.Budget x p m w) : a.rmsSq x p.gram * m ≤ w := by
  obtain ⟨b,c,d⟩ := h
  rw [rmsIdentity]
  linarith only [d,mul_le_mul_of_nonneg_left c.energy (Nat.cast_nonneg (α:=ℝ) m)]

theorem Budget.powers (h : a.Budget x p m w) {i : ℕ} (hi : i ≤ m) :
    a.rmsSq x (p.gram.power i) ≤ w := by
  obtain ⟨b,c,d⟩ := h
  rw [rmsIdentity,walkPow]
  have g : (i:ℝ)*b ≤ (m:ℝ)*b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) c.pos
  linarith only [d,g,(c.power i).energy]

theorem Budget.half (h : a.Budget x p m w) {i : ℕ} (hi : i ≤ m) :
    a.rmsSq x (p.halfLaw (i+i)) ≤ w := by
  rw [Law.half_even]
  exact h.powers hi

end Ten.Acting
end

/-!
## One update with the exact radius factor

The law B may be asymmetric. We use its symmetrization in the update.
The ambient space and all probability weights are arbitrary.
-/

open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten.Acting

open Charge
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting G E} [Fintype G] {x : E} {p q B : Law G} {m j : ℕ} {w f s z : ℝ}

theorem Budget.update (old : a.Budget x p ((j+j)*m) w)
    (hw : 0 ≤ w) (hz : 1-1/10^10 ≤ z) (hu : z ≤ 1)
    (keep : (p.gram.power j).Keeps q z) (sym : q.rev = q)
    (radius : a.rmsSq x B ≤ f^2*w) (hs : 1+2.415*m*f^2 ≤ s) :
    a.Budget x (B.evenPart.prod q) ((j+j)*m) (((↑(j+j:ℕ):ℝ)*s/(1-1/10^8)^2)*w) := by
  obtain ⟨b,hb,price⟩ := old
  have test (v : E) : z*D (a.walk q) v ≤ D (a.walk p.gram ^ j) v := by
    rw [← walkPow]
    exact a.formCompare _ _ keep v
  have next := hb.update (a.symGram p) (a.gramPositive p) j (a.sym q sym)
    (by linarith only [hz] : 1/2 < z) hu test (a.sym _ B.evenSym)
  rw [← evenGramUpdate _ _ _ sym] at next
  have er : 2*D (a.walk B.evenPart) x ≤ f^2*w := by
    rw [← rmsIdentity,rmsSq,B.evenEnergy]
    exact radius
  refine ⟨_,next,?_⟩
  rw [Nat.cast_mul] at price ⊢
  have h := priceStep (Nat.cast_nonneg (α:=ℝ) (j+j)) (Nat.cast_nonneg (α:=ℝ) m)
    hw hz price er hs
  rw [Nat.cast_add,← two_mul] at h ⊢
  exact h

theorem Budget.restrict (old : a.Budget x p ((j+j)*m) w)
    (hw : 0 ≤ w) {W : ℝ} (radius : a.rmsSq x B ≤ f^2*w)
    (hs : 1+2.415*m*f^2 ≤ s) (mass : 1-1/10^10 ≤ (p.halfLaw (j+j)).kept (a.gauge x) W)
    (h : 0 < (p.halfLaw (j+j)).kept (a.gauge x) W) :
    a.Budget x (B.evenPart.prod ((p.halfLaw (j+j)).restrictBall (a.gauge x) W h))
      ((j+j)*m) (((↑(j+j:ℕ):ℝ)*s/(1-1/10^8)^2)*w) := by
  refine old.update hw mass (Law.keptSmall _ _ _) ?_ ?_ radius hs
  · rw [← Law.half_even]
    exact Law.restrictKeeps _ _ _
  · refine Law.restrictSym _ _ ?_ _
    rw [Law.half_even]
    exact Law.symPower _ p.gramSym _

end Ten.Acting
end

/-!
## An accelerated block with trace and energy at both ends

The time, the support radius used for the test, the log-height gain
and the factor in the squared allowance are all explicit. To go from
one block to the next the caller need only supply a new auxiliary law
and verify the fixed-letter test at the new radius.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Burst

open Ten.Involution Ten.Twist

universe u

theorem budgetBlock {m k j : ℕ} (hm : 0 < m) (mh : m ≤ 20000)
    (many : 3*m ≤ k) (times : (j+j)*m = m+k)
    {x Y β G f S : ℝ} (hx : 0 < x) (hy : Y ≤ 1/4) (hb : 1/2 ≤ β)
    (ht : β+0.00003 ≤ 1) (hg : exp (tally (β+0.00003) 0.99999 Y m k) ≤ G)
    (hs : 1+2.415*m*f^2 ≤ S) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : ℕ), (n:ℝ)^x ≤ s → (s:ℝ) ≤ (n:ℝ)^Y →
    ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting H E) (ξ : E) (p B : Law H) {W R : ℝ}, 0 < W → 0 ≤ R →
      a.Budget ξ p ((j+j)*m) (W^2) → a.rmsSq ξ B ≤ f^2*W^2 →
      cosetBound B.w ((n:ℝ)^(-(G*s))) → B.inside (a.gauge ξ) R →
      (∀ u, (a.gauge ξ).dist u ≤ 2*((m+k:ℕ):ℝ)*(R+10^5*W) → u^2 ≠ 1 →
        (fixedCount (Fin n) u:ℝ) ≤ (n:ℝ)^β) →
      traceAt p.gram.w (fun u : H => u.val) s ((j+j)*m) ≤ 2 →
    let C := tally (β+0.00003) 0.99997 x m k / x
    ∃ v : ℕ, ∃ q : Law H, s < v ∧
      (v:ℝ) ≤ (s:ℝ)*exp (tally (β+0.00003) 0.99999 Y m k) ∧
      C ≤ (log (n:ℝ)+C)*(log (log (v:ℝ)) - log (log (s:ℝ))) ∧
      traceAt q.gram.w (fun u : H => u.val) v ((j+j)*m) ≤ 2 ∧
      a.Budget ξ q ((j+j)*m) (((↑(j+j:ℕ):ℝ)*S/(1-1/10^8)^2)*W^2) := by
  filter_upwards [insertBlock hm mh many times hx hy hb ht hg] with n ready
  intro s low high H E _ _ a ξ p B W R hw hr old energy cap near test init
  have le : j ≤ (j+j)*m := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ hm)
  have short := old.half le
  have large := (p.halfLaw (j+j)).keptLarge (a.gauge ξ) hw short
  obtain ⟨h,v,up,length,gain,trace⟩ := ready s low high p B.evenPart (a.gauge ξ) hw hr
    short (B.evenCap (by positivity) cap) (B.evenInside _ near) test init
  exact ⟨v,_,up,length,gain,trace,old.restrict (sq_nonneg _) energy hs large h⟩

end Ten.Burst
end

#print axioms Ten.Acting.firstBudget
#print axioms Ten.Acting.Budget.powers
#print axioms Ten.Acting.Budget.update
#print axioms Ten.Acting.Budget.restrict
#print axioms Ten.Burst.budgetBlock
