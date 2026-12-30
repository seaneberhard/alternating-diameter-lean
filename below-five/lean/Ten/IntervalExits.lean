import Ten.UniformSupply

/-!
# Diagnosing an unsuccessful step

Failure is explained by a fixed-letter test, by a large coset of a
centralizer of a bounded power of h, or by a large elementary abelian
coset for which no suitable auxiliary law can be found.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Interval.Row
open Ten.Centres Ten.Involution

universe u
variable {p : Plan} (r : Row p)
    {n t : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)

def Exit (h : H) (t : ℕ) (W : ℝ) : Prop :=
  Hit a ξ p.β W ∨ HeavyPower (zone a ξ (10^12*W)) h r.J (fibres n t) ∨
  (LargeCube (zone a ξ (r.R*W)) ((n:ℝ)^((r.Z/3)*t)) ∧ ¬r.Supply a ξ t W)

theorem diagnose :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {t k : ℕ} {W U : ℝ} {g : H},
    0 < W → 0 < t → (t:ℝ) ≤ (n:ℝ)^(1/4:ℝ) →
    (k:ℝ) ≤ U → (n:ℝ)^(0.49992:ℝ) ≤ fixedCount (Fin n) (g^k) →
    2*r.J*U*(a.gauge ξ).dist g ≤ r.δ*W →
    p.Data a ξ t (W^2) → ¬p.Input a ξ t (W^2) → r.Exit a ξ (g^k) t W := by
  filter_upwards [combined.{u,0} p.lowerK p.lowerF r.pos r.len r.weighted
    r.bottom r.delays r.cost,eventually_ge_atTop 1] with n combine hn
  intro H E _ _ a ξ t k W U g hw ht low hk many near data fail
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le hp
  have : NeZero r.J := ⟨r.atLeast.ne'⟩
  by_cases test : Hit a ξ p.β W
  · exact .inl test
  have unavail : ¬r.Supply a ξ t W := fun s => fail (r.input a ξ hw test s)
  rcases powerOrMarks a ξ (R:=r.R) (L:=fibres n t) r.few
    (by unfold fibres;positivity) hk near with heavy|mark
  · obtain ⟨j,pos,up,thick⟩ := heavy
    refine .inr (.inl ⟨j,pos,up,thick.expand ?_⟩)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans
      (mul_le_mul_of_nonneg_right (by linarith only [r.small]) hw.le)⟩
  have size := combine hw ht low many data mark
  exact .inr (.inr ⟨(r.uniformOrCube a ξ hp hw size).resolve_left unavail,unavail⟩)

end Ten.Interval.Row
end

/-!
## An interval with concrete alternatives

At every exit the trace data, the absolute squared allowance and a
bound in terms of the actual stopping height are available. The power
of g can be chosen once, independently of the run of the interval.
-/

open Real Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.Interval.Row
open Ten.Centres Ten.Involution

universe u
variable {p : Plan} (r : Row p)
    {n : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)

def Stops (h : H) (y w ε : ℝ) : Prop :=
  ∃ v : ℝ, ∃ t : ℕ, ∃ W : ℝ, p.x ≤ v ∧ v < y ∧ (n:ℝ)^v = (t:ℝ) ∧
    0 < W ∧ w ≤ W^2 ∧ W^2 ≤ w*(n:ℝ)^(p.charge v+ε) ∧
    p.Data a ξ t (W^2) ∧ r.Exit a ξ h t W

theorem runAt {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {y w U : ℝ} {g : H} {k : ℕ}, p.x ≤ y → y ≤ p.Y → 0 < w →
    (k:ℝ) ≤ U → (n:ℝ)^(0.49992:ℝ) ≤ fixedCount (Fin n) (g^k) →
    2*r.J*U*(a.gauge ξ).dist g ≤ r.δ*√w → Reached a ξ p.x w →
    Reached a ξ y (w*(n:ℝ)^(p.charge y+ε)) ∨ r.Stops a ξ (g^k) y w ε := by
  filter_upwards [Plan.alternativeFrom.{u} p he,diagnose.{u} r,eventually_ge_atTop 1]
    with n run detect hn
  intro H E _ _ a ξ y w U g k lo hi hw hk many near start
  rcases run a ξ y w lo hi hw start with finish|stall
  · exact .inl finish
  obtain ⟨v,t,b,lower,upper,eq,floor,price,live,fail⟩ := stall
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < t := Nat.cast_pos.mp (lt_of_lt_of_eq (rpow_pos_of_pos
    (zero_lt_one.trans_le np) v) eq)
  have small := eq.symm.trans_le
    (rpow_le_rpow_of_exponent_le np (upper.le.trans (hi.trans p.hy)))
  have h := near.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt floor) r.positive.le)
  have hb := hw.trans_le floor
  have out := detect a ξ (sqrt_pos.mpr hb) ht small hk many h
    (by rwa [sq_sqrt hb.le]) (by rwa [sq_sqrt hb.le])
  refine .inr ⟨v,t,√b,lower,upper,eq,sqrt_pos.mpr hb,?_,?_,?_,out⟩ <;> rwa [sq_sqrt hb.le]

theorem run {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {y w U : ℝ} {g : H}, p.x ≤ y → y ≤ p.Y → 0 < w →
    (∀ i : ℕ, (Periods.count (Fin n) g i:ℝ) ≤ U) →
    2*r.J*U*(a.gauge ξ).dist g ≤ r.δ*√w → Reached a ξ p.x w →
    Reached a ξ y (w*(n:ℝ)^(p.charge y+ε)) ∨
      ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ U ∧ (n:ℝ)^(0.49992:ℝ) ≤ fixedCount (Fin n) (g^k) ∧
        r.Stops a ξ (g^k) y w ε := by
  filter_upwards [runAt.{u} r he,eventually_ge_atTop 1] with n test hn
  intro H E _ _ a ξ y w U g lo hi hw bound near start
  obtain ⟨k,pos,hk,many⟩ := choosePower g (by exact_mod_cast hn) bound
  exact (test a ξ lo hi hw hk many near start).imp_right fun out => ⟨k,pos,hk,many,out⟩

end Ten.Interval.Row
end

#print axioms Ten.Interval.Row.diagnose
#print axioms Ten.Interval.Row.runAt
#print axioms Ten.Interval.Row.run
