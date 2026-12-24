import Improved.Scene

/-!
# Many new neighbours

For each point outside W, the chance it has a neighbour in W is at least
the mean count minus the expected number of ordered double hits.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

def before (G : Arcs n) (W : Finset (Fin n)) (σ : Sym n) :=
  univ.filter fun x => ∃ i ∈ W, (σ x,σ i) ∈ G

lemma before_iff {σ : Sym n} :
    x ∈ before G W σ ↔ ∃ i ∈ W, (σ x,σ i) ∈ G := by simp [before]

lemma sdiff_count (G : Arcs n) (W : Finset (Fin n)) (σ : Sym n) :
    (#(before G W σ \ W):ℝ) = ∑ x ∈ Wᶜ, bit (x ∈ before G W σ) := by
  rw [bit_sum]
  congr 2
  ext
  simp [and_comm]

lemma hit_once (G : Arcs n) (W : Finset (Fin n)) (x : Fin n) (σ : Sym n) :
    2*count G W x σ - count G W x σ^2 ≤ bit (x ∈ before G W σ) := by
  by_cases e : x ∈ before G W σ
  · rw [bit_yes e]
    linarith only [sq_nonneg (count G W x σ-1)]
  have b : count G W x σ = 0 :=
    sum_eq_zero fun i hi => bit_no (fun c => e (before_iff.mpr ⟨i,hi,row_iff.mp c⟩))
  rw [b,bit_no e]
  norm_num

lemma before_cap (b : Bounded H d) (W : Finset (Fin n)) (σ : Sym n) :
    (before H W σ).card ≤ W.card*d := by
  apply le_trans (card_le_card_of_injOn σ
    (show Set.MapsTo σ ↑(before H W σ) ↑(W.biUnion fun i => col H (σ i)) from ?_)
    σ.injective.injOn)
  · exact card_biUnion_le.trans ((sum_le_sum (g:=fun _ => d) fun _ _ => b.into _).trans_eq
      (by rw [sum_const,smul_eq_mul]))
  intro x hx
  obtain ⟨i,hi,e⟩ := before_iff.mp hx
  exact mem_biUnion.mpr ⟨i,hi,col_iff.mpr e⟩

lemma expected_total (hn : Tall n) (W : Finset (Fin n)) (d : ℕ) :
    expected W d*n = (W.card:ℝ)*d := by
  rw [expected,mul_assoc,div_mul_cancel₀ _ hn.pos.ne']

lemma Target.chance_before {η : ℝ} {budget : ℕ} (k : Target μ {x} (aim G x) d η)
    (h : Sample μ η budget) (hx : x ∉ W) :
    (1-5*η-4*expected W d)*expected W d ≤
      μ.prob (fun v => x ∈ before G W v.val) := by
  have u := k.mean_hi h (away hx)
  have l := k.mean_lo h (away hx)
  have c := k.second_hi h (away hx)
  apply le_trans _ (μ.mono fun v _ => hit_once G W x v.val)
  rw [μ.mean_sub,μ.scale]
  unfold count
  have z := expected_nn W d
  have t := h.bounds
  have e := mul_le_mul_of_nonneg_right
    (by linarith only [t.2] : 1+3*η ≤ 2) z
  have b := mul_le_mul e (u.trans e) (μ.lower _ _ fun _ _ => tally_nn ..) (by positivity)
  linarith only [b,l,c]

lemma new_neighbours (a : Diagram P G H d) (h : Sample μ)
    (W : Finset (Fin n)) :
    ∃ v ∈ B, (1-5*δ n-5*expected W d)*(expected W d*n) ≤
      (#(before G W v.val \ W):ℝ) := by
  obtain ⟨v,hv,q⟩ := Initial.maximum μ (fun v => (#(before G W v.val \ W):ℝ))
  refine ⟨v,hv,le_trans ?_ q⟩
  have e := sum_le_sum (s:=Wᶜ) fun _ hx => (a.aimG h _).chance_before h (mem_compl.mp hx)
  simp only [sdiff_count,μ.linear_sum Wᶜ (fun x v => bit (x ∈ before G W v.val))]
  apply le_trans _ e
  rw [sum_const,nsmul_eq_mul]
  have c : ((Wᶜ).card:ℝ) = n-(W.card:ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast (by rw [add_comm,card_add_card_compl,Fintype.card_fin] :
      Wᶜ.card + W.card = n)
  rw [c]
  have z := expected_nn W d
  have w : (W.card:ℝ) ≤ expected W d*n := by
    rw [expected_total a.tall]
    exact le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr a.pos)
  linarith only [mul_le_mul_of_nonneg_right w z,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.card) (sq_nonneg (expected W d)),
    mul_nonneg (tiny a.tall).1.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.card) z)]

namespace Scene
variable (o : Scene S r)
include o

theorem expand (b : Preserved S (n:ℝ) T W) :
    ∃ Z U, Advance S T Z U ∧
      (1-5*δ n-5*expected W o.d)*(expected W o.d*n) ≤ (#(U \ W):ℝ) ∧
      U.card ≤ W.card*o.d := by
  obtain ⟨v,hv,m⟩ := new_neighbours o.diag o.sample W
  have shift (g : A n) (hg : g ∈ ball S r) (pin : Pins g (o.P.image v.val.symm))
      (w : ∀ i ∈ W, g.val i ∈ W) (x : Fin n) (hx : x ∈ before o.G W v.val) :
      g.val x ∈ before o.H W v.val := by
    obtain ⟨i,hi,e⟩ := before_iff.mp hx
    exact before_iff.mpr ⟨_,w _ hi,o.shifts hv hg pin e⟩
  obtain ⟨Z,U,q,a,c⟩ := o.make b v (by have := o.pins;omega) shift
  exact ⟨Z,U,q,m.trans (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff a (Subset.refl _)))),
    (card_le_card c).trans (before_cap o.diag.bounded W _)⟩

end Scene

end Diameter250.Initial
