import Six.CycleFibers

/-! Extracting a family without involutory quotients, paper.tex
lines 248–254. We use maximal independent sets twice. Avoiding a
single vertex when choosing the second set allows us to use only
off-diagonal codegrees.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250
open Six.CycleBreak Six.CycleCentral Six.CycleLarge Six.CycleFlat Six.CycleFibers
namespace Six.CycleIndependent
variable {n : ℕ} {S B D : Finset (A n)}

def Good (F : Finset (A n)) := ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (x⁻¹*y)^2 ≠ 1

lemma dominate (sub : D ⊆ B) : ∃ F ⊆ D, Good F ∧ D ⊆ F.biUnion (near B) := by
  classical
  let U := D.powerset.filter Good
  have empty : ∅ ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Good]⟩
  obtain ⟨F,hF,best⟩ := exists_max_image U Finset.card ⟨_,empty⟩
  obtain ⟨e,ok⟩ := mem_filter.mp hF
  have small := mem_powerset.mp e
  refine ⟨F,small,ok,?_⟩
  intro x hx
  by_contra out
  have no (y) (hy : y ∈ F) : ¬ Bad y x := fun h =>
    out (mem_biUnion.mpr ⟨y,hy,mem_near.mpr ⟨sub hx,h⟩⟩)
  have nf : x ∉ F := fun h => no x h (by simp [Bad])
  have add : insert x F ∈ U := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx small),?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with he|hb
    · exact (ne he.symm).elim
    · exact fun h => no b hb (CycleFibers.reverse h)
    · subst b; exact no a ha
    exact ok a ha b hb ne
  have bigger := best _ add
  rw [card_insert_of_notMem nf] at bigger
  omega

lemma bound (I : Finset (A n)) (Y : A n → Finset (A n)) {M : ℕ}
    (small : I.card ≤ n) (h : ∀ a ∈ I, (Y a).card*n^10 ≤ M) :
    (I.biUnion Y).card*n^10 ≤ n*M := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ small

theorem independent (hn : Room n) (big : n^10 ≤ B.card)
    (common : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (near B x ∩ near B y).card*n^10 ≤ 3*B.card) :
    ∃ F ⊆ B, Good F ∧ n ≤ F.card := by
  classical
  by_contra! bad
  have small (x) (hx : x ∈ B) : (near B x).card*n^10 ≤ n*(3*B.card)+B.card := by
    obtain ⟨F,f,ok,cov⟩ := dominate (erase_subset x B)
    let Y (y) := near B x ∩ near B y
    have u := bound F Y (bad _ (f.trans (erase_subset _ _)) ok).le
      (fun y hy => common x hx y (mem_erase.mp (f hy)).2 (mem_erase.mp (f hy)).1.symm)
    have sub : near B x ⊆ insert x (F.biUnion Y) := by
      intro y hy
      by_cases e : y=x
      · exact mem_insert.mpr (.inl e)
      obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp (cov (mem_erase.mpr ⟨e,(mem_near.mp hy).1⟩))
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨z,hz,mem_inter.mpr ⟨hy,hz'⟩⟩)
    have up := Nat.mul_le_mul_right (n^10) ((card_le_card sub).trans (card_insert_le _ _))
    rw [add_mul,one_mul] at up
    exact up.trans (Nat.add_le_add u big)
  obtain ⟨F,f,ok,cov⟩ := dominate (Subset.refl B)
  have e := bound F (near B) (bad _ f ok).le (fun a ha => small a (f ha))
  have top := (Nat.mul_le_mul_right (n^10) (card_le_card cov)).trans e
  have pos : 0 < B.card := (pow_pos (show 0 < n by have := hn.size; omega) _).trans_le big
  have charge : 3*n^2 + n < n^10 := by
    have h := hn.size
    have a : n^3 ≤ n^10 := Nat.pow_le_pow_right (by omega) (by decide)
    have b : n ≤ n^2 := Nat.le_self_pow (by decide) n
    have c := Nat.mul_le_mul_left (n^2) (show 5 ≤ n by omega)
    rw [pow_succ] at a
    omega
  exact (Nat.mul_lt_mul_of_pos_left charge pos).not_ge
    (top.trans_eq (by ring))

theorem noninv (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (sep : Tight S ((n:ℝ)^3)) (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S (R n))
    (low : Rare S) :
    ∃ F ⊆ ball S (cap n), Good F ∧ n ≤ F.card := by
  obtain ⟨r,hr,hi,f⟩ := flat hn low
  obtain ⟨F,sub,e⟩ := independent hn (many_ball hn rich hr)
    (fun _ hx _ hy ne => common hn gen sep rich hr hi f hx hy ne)
  exact ⟨F,sub.trans (ball_mono hi),e⟩

end Six.CycleIndependent
end
