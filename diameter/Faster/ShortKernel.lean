import Thirteen.Lift

/-! The ordered-pair argument of Thirteen.Kernel with an arbitrary nonnegative local volume threshold. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster
open Diameter250.XIII
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ} {B : Finset (A n)} {z : Fin n} {q : ℝ}

private abbrev ActivePairs (H : Subgroup (A n)) (z : Fin n) :=
  ↥((orb H z).offDiag)

private lemma activeParts {H : Subgroup (A n)} (a : ActivePairs H z) :
    a.val.1 ∈ orb H z ∧ a.val.2 ∈ orb H z ∧ a.val.1 ≠ a.val.2 := by
  rcases a with ⟨⟨i,j⟩,h⟩
  exact mem_offDiag.mp h

private def activeAction (H : Subgroup (A n)) (z : Fin n) :
    MulAction H (ActivePairs H z) where
  smul g x := ⟨g • x.val, by
    obtain ⟨ha,hb,ne⟩ := activeParts x
    exact mem_offDiag.mpr ⟨stays g.property ha,stays g.property hb,g.val.val.injective.ne ne⟩⟩
  one_smul x := Subtype.ext (one_smul H x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

private lemma active_count (H : Subgroup (A n)) (z : Fin n) :
    (Fintype.card (ActivePairs H z) : ℝ) ≤ (n:ℝ)^2 := by
  have h : Fintype.card (ActivePairs H z) ≤ Fintype.card (Fin n × Fin n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_prod,Fintype.card_fin,← sq] at h
  exact_mod_cast h

theorem short_pair_kernel (t : Size n q) (d : double (gen B) z)
    (e : DenseSet (orb (gen B) z) q) (reach : PairReach B z q) {H : ℝ} (hH : 0 ≤ H)
    (low : volume (mark B) ((2*H+2)*(10^15*pathLength n)) ≤ H) :
    ∃ μ : Babai.Law (markImage (gen B).subtype (ball (mark B)
      ((repetitions n 1:ℝ)*((2*H+2)*(10^15*pathLength n))))), Kernel μ (orb (gen B) z) q := by
  let X := ActivePairs (gen B) z
  letI : MulAction (gen B) X := activeAction (gen B) z
  letI : MulAction.IsPretransitive (gen B) X := by
    constructor
    intro a b
    obtain ⟨ha,hb,ne⟩ := activeParts a
    obtain ⟨hc,hd,ne'⟩ := activeParts b
    obtain ⟨v,hv⟩ := mem_orb.mp (d _ ha _ hb ne _ hc _ hd ne')
    exact ⟨v,Subtype.ext hv⟩
  have paths : Reaches (ball (mark B) (10^15*pathLength n)) X := by
    intro a g
    obtain ⟨ha,hb,ne⟩ := activeParts a
    obtain ⟨hc,hd,ne'⟩ := activeParts (g • a)
    obtain ⟨v,hv,u,w⟩ := reach _ ha _ hb ne _ hc _ hd ne'
    obtain ⟨h,hh,rfl⟩ := lift_ball hv
    exact ⟨h,hh,Subtype.ext (Prod.ext u w)⟩
  have pp := zero_lt_one.trans_le (pathLength_one t.large)
  obtain ⟨ν,mix⟩ := local_mix (X:=X) (S:=mark B) (H:=H) (d:=10^15*pathLength n)
    hH (by positivity) low paths (repetitions n 1)
  have hn := t.large.size
  have np := t.large.pos
  have acc : (2:ℝ)⁻¹^repetitions n 1 * Fintype.card X ≤ (n:ℝ)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (active_count (gen B) z) (by positivity)).trans ?_
    rw [← le_div_iff₀ (by positivity : 0 < (n:ℝ)^2), div_eq_mul_inv]
    exact orb_steps (by omega) (by positivity) le_rfl
  -- Evaluate the uniform mean using the subgroup at the same starting pair.
  have test (f : X → ℝ) (hf : ∀ a, 0 ≤ f a) (a : X) :
      |ν.mean (fun g => f (g • a)) - unif (fun g : gen B => f (g • a))| ≤
        (n:ℝ)⁻¹ * unif (fun g : gen B => f (g • a)) := by
    rw [unif_orbit (G:=gen B) f a]
    exact mix.weaken acc f hf a
  let R : ℝ := (repetitions n 1:ℝ)*((2*H+2)*(10^15*pathLength n))
  let U := markImage (gen B).subtype (ball (mark B) R)
  let μ : Babai.Law U := ν.push (gen B).subtype (fun g hg => (mem_markImage _ _).mpr ⟨g,hg,rfl⟩)
  have inside (v : A n) (hv : v ∈ U) : v ∈ gen B := by
    obtain ⟨g,_,rfl⟩ := (mem_markImage _ _).mp hv
    exact g.property
  have many : 1 < (orb (gen B) z).card := by
    have := e.major t
    omega
  have point (x : Fin n) (hx : x ∈ orb (gen B) z) (y : Fin n) (hy : y ∈ orb (gen B) z) :
      |μ.prob (fun v => v.val x = y) - ((orb (gen B) z).card:ℝ)⁻¹| ≤
        (n:ℝ)⁻¹ * ((orb (gen B) z).card:ℝ)⁻¹ := by
    obtain ⟨b,hb,ne⟩ := Finset.exists_mem_ne many x
    let a : X := ⟨(x,b),mem_offDiag.mpr ⟨hx,hb,ne.symm⟩⟩
    have f := test (fun w => bit (w.val.1 = y)) (fun _ => bit_pos _) a
    change |μ.prob (fun v => v.val x = y) - unif (fun g : gen B => bit (g • x = y))| ≤
      (n:ℝ)⁻¹ * unif (fun g : gen B => bit (g • x = y)) at f
    have hy' : y ∈ orb (gen B) x := by rwa [orb_shift hx]
    rw [random_atom hy',orb_shift hx] at f
    exact f
  obtain ⟨p,l,w⟩ := t.scaled (e.half t)
  refine ⟨μ,e.half t,fun g hg _ hx => stays (inside g hg) hx,?_,?_,?_⟩
  · intro x hx y hy
    have f := (abs_le.mp (point x hx y hy)).1
    rw [div_eq_mul_inv]
    linarith only [f,mul_le_mul_of_nonneg_right (t.negligible 14 (by decide)) (inv_pos.mpr p).le]
  · intro x hx y
    by_cases hy : y ∈ orb (gen B) z
    · apply le_trans _ l
      rw [div_eq_mul_inv]
      linarith only [(abs_le.mp (point x hx y hy)).2]
    rw [μ.zero_prob (P:=fun v => v.val x = y) (fun v hv h => hy (h ▸ stays (inside v hv) hx))]
    positivity
  intro x hx y hy ne r s
  let a : X := ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩⟩
  have up : μ.prob (fun v => v • (x,y) = (r,s)) ≤
      (1+(n:ℝ)⁻¹)/(orb (gen B) (x,y)).card := by
    by_cases h : (r,s) ∈ orb (gen B) (x,y)
    · have f := test (fun b => bit (b.val = (r,s))) (fun _ => bit_pos _) a
      change |μ.prob (fun v => v • (x,y) = (r,s)) -
        unif (fun g : gen B => bit (g • (x,y) = (r,s)))| ≤
        (n:ℝ)⁻¹ * unif (fun g : gen B => bit (g • (x,y) = (r,s))) at f
      rw [random_atom h] at f
      rw [div_eq_mul_inv]
      linarith only [(abs_le.mp f).2]
    rw [μ.zero_prob (P:=fun v => v • (x,y) = (r,s))
      (fun v hv hv' => h (mem_orb.mpr ⟨⟨v,inside v hv⟩,hv'⟩))]
    positivity
  have m := Finset.card_pos.mpr (show (orb (gen B) z).Nonempty from ⟨x,hx⟩)
  rw [orbit_pairs d hx hy ne,offDiag_card,Nat.cast_sub
    (Nat.le_mul_of_pos_right _ m),Nat.cast_mul,← mul_sub_one] at up
  exact (μ.prob_mono fun _ _ h => Prod.ext h.1 h.2).trans (up.trans w)

end Diameter250.Faster
