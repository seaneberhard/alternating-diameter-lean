import Copies.Mark

/-!
# Growth forced by a repeated action
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}
open Ten.Passage.Reduce Ten.Law Vtlean.NonVN
variable {q : ℕ} {B p : ℝ} {d : Gauge (A n)} {S : Finset H}

structure Marking (H : Subgroup (A n)) (d : Gauge (A n)) (p : ℝ) : Prop where
  big : ShortNormal.num n 2.9965 < (Nat.card H:ℝ)
  gens : ∃ S : Finset H, Subgroup.closure (S:Set H) = ⊤ ∧ Fast S d p

theorem growth (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {H K : Subgroup (A n)} {m q : ℕ} {B p : ℝ}
      {X : Finset (Fin n)} {d : Gauge (A n)}, Sample H K m q B X →
      Tests d p B → Marking H d p →
      ∃ S : Finset H, Fast S d p ∧ SeriesCost.Wealth S n := by
  filter_upwards [SeriesCost.forced.{0,0} series,eventually_ge_atTop 1] with n rich hn
  intro H K m q B p X d sample tests mark
  obtain ⟨S,gen,fast⟩ := mark.gens
  let _ := sample.copies.stable.act
  refine ⟨S,fast,rich _ gen (sample.ceiling hn tests fast) mark.big X ?_ q ?_ ?_⟩
  · rw [Fintype.card_coe]
    simpa only [Fintype.card_fin] using card_le_univ X
  · rw [Fintype.card_coe]
    exact sample.space
  intro g hg ne
  exact (sample.test g (tests.enough _ (fast.rate hn hg) (fun e => ne (Subtype.ext e)))).le

theorem initial_set (hn : 1 ≤ n) (fast : Fast S d p) (pos : 1 ≤ ShortNormal.low n)
    (cap : ShortNormal.low n + ShortNormal.low n ≤ (n:ℝ)^(0.0005:ℝ)) :
    ∃ W : Finset (A n), W.card = (ball S (ShortNormal.low n)).card ∧
      ∀ g ∈ W, g ∈ H ∧ d.dist g ≤ ShortNormal.low n * (n:ℝ)^p ∧
        d.dist g+d.dist g ≤ (n:ℝ)^(p+0.0005) := by
  refine ⟨(ball S (ShortNormal.low n)).image Subtype.val,card_image_of_injective _
    Subtype.val_injective,?_⟩
  intro g hg
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  have t := fast.cost (zero_le_one.trans pos) hx
  refine ⟨x.property,t,(add_le_add t t).trans ?_⟩
  rw [←add_mul,rpow_add (by exact_mod_cast hn : (0:ℝ) < n),mul_comm ((n:ℝ)^p)]
  exact mul_le_mul_of_nonneg_right cap (by positivity)

#print axioms growth
#print axioms initial_set
end Copies
end
