import PowerPrice

/-! Random short pieces. Split a sampled word into two pieces, with no
independence assumption on them. Average their laws. The Dirichlet cost
is at most four at each bisection, on every finite permutation action. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.WideSplit
open PowerBase BuildWalk

variable {G : Type} [Group G] {S : Finset G} {R : ℕ} {b : Law G}

def Controls (b ζ : Law G) (C : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [MulAction G X], ∀ f : X → ℝ, D b f ≤ C * D ζ f

lemma pieces {g : G} (h : g ∈ ball S ((R:ℝ)+(R:ℝ))) :
    ∃ a b : G, a ∈ ball S (R:ℝ) ∧ b ∈ ball S (R:ℝ) ∧ a*b = g := by
  obtain ⟨w,u,v,rfl⟩ := (mem_ball_iff (by positivity)).mp h
  have len : w.length ≤ R + R := by exact_mod_cast v
  refine ⟨(w.take R).prod,(w.drop R).prod,?_,?_,w.prod_take_mul_prod_drop R⟩
  · refine (mem_ball_iff (by positivity)).mpr ⟨_, fun g hg => u g (List.mem_of_mem_take hg), ?_, rfl⟩
    exact Nat.cast_le.mpr (by rw [List.length_take]; omega)
  · refine (mem_ball_iff (by positivity)).mpr ⟨_, fun g hg => u g (List.mem_of_mem_drop hg), ?_, rfl⟩
    exact Nat.cast_le.mpr (by rw [List.length_drop]; omega)

lemma halve (s : b.support ⊆ ball S ((R:ℝ)+(R:ℝ))) :
    ∃ a : Law G, a.support ⊆ ball S (R:ℝ) ∧ Controls b a 4 := by
  classical
  have pair (g : G) : ∃ x y : G, x ∈ ball S (R:ℝ) ∧ y ∈ ball S (R:ℝ) ∧
      (g ∈ b.support → x*y=g) := by
    by_cases h : g ∈ b.support
    · obtain ⟨x,y,l,r,e⟩ := pieces (s h)
      exact ⟨x,y,l,r,fun _ => e⟩
    exact ⟨1,1,one_ball _ _,one_ball _ _,fun z => (h z).elim⟩
  choose x y l r e using pair
  refine ⟨half (b.map x) (b.map y),half_support ?_ ?_,?_⟩
  · intro g hg
    obtain ⟨z,_,rfl⟩ := Law.mem_support_map.mp hg
    exact l z
  · intro g hg
    obtain ⟨z,_,rfl⟩ := Law.mem_support_map.mp hg
    exact r z
  intro X _ _ f
  let d := fun g : G => ∑ a, (f (g • a) - f a)^2
  have hd (μ : Law G) : μ.ex d = 2 * D μ f := displacement μ f
  have avg : b.ex d ≤ b.ex (fun g => 2 * (d (x g) + d (y g))) := by
    apply b.ex_mono_support
    intro g hg
    have p := PowerDom.D_conv_le (Law.pure (x g)) (Law.pure (y g)) f
    have u := hd (conv (Law.pure (x g)) (Law.pure (y g)))
    have t := hd (Law.pure (x g))
    have v := hd (Law.pure (y g))
    rw [conv_ex, Law.ex_pure, Law.ex_pure, e g hg] at u
    rw [Law.ex_pure] at t v
    linarith only [p,u,t,v]
  have eq := hd (half (b.map x) (b.map y))
  rw [half_ex, Law.ex_map, Law.ex_map] at eq
  rw [Law.ex_const_mul, Law.ex_add, hd] at avg
  linarith only [avg,eq]

theorem dyadic (j : ℕ) (s : b.support ⊆ ball S (((2^j * R : ℕ):ℝ))) :
    ∃ ζ : Law G, ζ.support ⊆ ball S (R:ℝ) ∧ PowerBase.Symm ζ ∧ Controls b ζ (4^j) := by
  induction j generalizing b with
  | zero =>
    simp only [pow_zero, one_mul] at s
    refine ⟨moving b, moving_support s, ?_, ?_⟩
    · intro f
      simp only [moving_ex, inv_inv]
      ring
    intro X _ _ f
    have a := PowerDom.D_inv b f
    unfold D moving at *
    rw [half_ex,pow_zero]
    linarith only [a]
  | succ j ih =>
    rw [show (2^(j+1) * R : ℕ) = 2^j * R + 2^j * R by ring,Nat.cast_add] at s
    obtain ⟨a,h,u⟩ := halve s
    obtain ⟨ζ,l,v,w⟩ := ih h
    refine ⟨ζ,l,v,?_⟩
    intro X _ _ f
    rw [pow_succ]
    linarith only [u f,w f]

end Diameter250.Faster.Independent.WideSplit
end
