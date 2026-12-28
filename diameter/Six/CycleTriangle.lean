import Six.CycleEnergy

/-! The triangular commutation estimate, paper.tex, lines 226–239. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Six.CycleEnergy
namespace Six.CycleTriangle
variable {n l : ℕ} {H K : Subgroup (A n)} {x y : A n}

def misses (x y : A n) := univ.filter fun z => x.val (y.val z) ≠ y.val (x.val z)

lemma local_bound (hx : ∀ k ∈ K, x*k = k*x) (hy : ∀ h ∈ H, h*y = y*h)
    (comm : ∀ h ∈ H, ∀ k ∈ K, h*k = k*h) :
    (misses x y).card ≤ (changes H x).card + (changes K y).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  by_contra bad
  have a : x.val z ∈ orbit H z := by
    by_contra e
    exact bad (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
  have b : y.val z ∈ orbit K z := by
    by_contra e
    exact bad (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩))
  obtain ⟨g,hg,he⟩ := (mem_orbit _ _ _).mp a
  obtain ⟨k,hk,hk'⟩ := (mem_orbit _ _ _).mp b
  apply (mem_filter.mp hz).2
  calc
    x.val (y.val z) = x.val (k.val z) := by rw [hk']
    _ = k.val (x.val z) := congrArg (fun u : A n => u.val z) (hx k hk)
    _ = k.val (g.val z) := by rw [he]
    _ = g.val (k.val z) := congrArg (fun u : A n => u.val z) (comm g hg k hk).symm
    _ = g.val (y.val z) := by rw [hk']
    _ = y.val (g.val z) := congrArg (fun u : A n => u.val z) (hy g hg)
    _ = y.val (x.val z) := by rw [he]

lemma extend {D : Set (A n)} (h : ∀ x ∈ D, x*y = y*x) :
    ∀ x ∈ Subgroup.closure D, x*y = y*x := by
  have e : Subgroup.closure D ≤ Subgroup.centralizer ({y} : Set (A n)) := by
    refine (Subgroup.closure_le _).mpr ?_
    intro g hg
    exact Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl; exact (h _ hg).symm)
  exact fun _ hg => (Subgroup.mem_centralizer_iff.mp (e hg) y rfl).symm

theorem triangular (X Y : ℕ → A n)
    (cross : ∀ i j, i < j → j < l → X i * Y j = Y j * X i) :
    ∑ i ∈ range l, ((misses (X i) (Y i)).card:ℝ) ≤ 8*n*log (n:ℝ) := by
  let F (i : ℕ) := {x | ∃ j, j < i ∧ X j = x}
  let G (i : ℕ) := {y | ∃ j, i ≤ j ∧ j < l ∧ Y j = y}
  let H i := Subgroup.closure (F i)
  let K i := Subgroup.closure (G i)
  have step (i) (hi : i ∈ range l) :
      ((misses (X i) (Y i)).card:ℝ) ≤
        4*(energy (H (i+1)) - energy (H i)) + 4*(energy (K i) - energy (K (i+1))) := by
    have il := mem_range.mp hi
    have up : H i ≤ H (i+1) :=
      Subgroup.closure_mono (by rintro _ ⟨j,hj,rfl⟩; exact ⟨j,by omega,rfl⟩)
    have down : K (i+1) ≤ K i :=
      Subgroup.closure_mono (by rintro _ ⟨j,hj,hl,rfl⟩; exact ⟨j,by omega,hl,rfl⟩)
    have x : X i ∈ H (i+1) := Subgroup.subset_closure ⟨i,by omega,rfl⟩
    have y : Y i ∈ K i := Subgroup.subset_closure ⟨i,le_rfl,il,rfl⟩
    have a (j : ℕ) (hj : j ≤ i) : ∀ k ∈ K (i+1), X j*k = k*X j := by
      have t : ∀ k ∈ G (i+1), k*X j = X j*k := by
        rintro _ ⟨u,hu,hl,rfl⟩; exact (cross _ _ (by omega) hl).symm
      exact fun k hk => (extend t _ hk).symm
    have b : ∀ h ∈ H i, h*Y i = Y i*h := by
      apply extend
      rintro _ ⟨j,hj,rfl⟩; exact cross _ _ hj il
    have c : ∀ h ∈ H i, ∀ k ∈ K (i+1), h*k=k*h := by
      intro h hh k hk
      apply extend (D:=F i) _ h hh
      rintro _ ⟨j,hj,rfl⟩; exact a _ hj.le _ hk
    refine le_trans ?_ (add_le_add (charge up x) (charge down y))
    exact_mod_cast local_bound (a i le_rfl) b c
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_range_sub (fun i => energy (H i)),sum_range_sub' (fun i => energy (K i))]
  linarith only [(bounds (H 0)).1,(bounds (K l)).1,(bounds (H l)).2,(bounds (K 0)).2]

end Six.CycleTriangle
end
