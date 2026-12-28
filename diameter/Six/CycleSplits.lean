import Six.CycleTriangle

/-! Splitting a shortest conjugator, paper.tex lines 238–240. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250
namespace Six.CycleSplits

variable {n : ℕ} {S : Finset (A n)} {x y g : A n}

lemma exists_break (hn : Room n) (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ g : A n, x*signal y g ≠ signal y g*x := by
  have := simple (n:=n) (by have := hn.size; omega)
  let K := Subgroup.normalClosure ({y} : Set (A n))
  have ny : y ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton y)
  have top : K = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_left (fun h => hy (show y ∈ (⊥ : Subgroup (A n)) from h ▸ ny))
  by_contra! h
  have cross : ∀ z ∈ K, z*x = x*z := by
    apply CycleTriangle.extend
    intro z hz
    obtain ⟨s,hs,he⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    have eq : s = y := hs
    subst s
    obtain ⟨g,rfl⟩ := isConj_iff.mp he
    exact (h g).symm
  have c : x ∈ Subgroup.center (A n) :=
    Subgroup.mem_center_iff.mpr (fun z => cross z (by rw [top]; trivial))
  rw [alternatingGroup.center_eq_bot (α:=Fin n) (by rw [Nat.card_fin]; have := hn.size; omega)] at c
  exact hx c

lemma generated (gen : Subgroup.closure (S : Set (A n)) = ⊤) (g : A n) :
    ∃ d : ℕ, g ∈ ball S d := by
  have hg : g ∈ Subgroup.closure (S : Set (A n)) := by rw [gen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x h => exact ⟨1,subset_ball (by simp) h⟩
  | one => exact ⟨0,one_ball _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i+j,by rw [Nat.cast_add]; exact mem_ball_mul (by positivity) (by positivity) hi hj⟩
  | inv a _ ha =>
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,mem_ball_inv hi⟩

lemma split {d i : ℕ} (hg : g ∈ ball S d) (_hi : i ≤ d) :
    ∃ a ∈ ball S i, ∃ b ∈ ball S (d-i:ℕ), a*b = g := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff (by positivity)).mp hg
  have e := Nat.cast_le.mp hl
  refine ⟨(w.take i).prod,?_,(w.drop i).prod,?_,by rw [←List.prod_append,List.take_append_drop]⟩
  · exact (mem_ball_iff (by positivity)).mpr ⟨_,fun _ h => hw _ (List.mem_of_mem_take h),
      Nat.cast_le.mpr (by rw [List.length_take]; omega),rfl⟩
  exact (mem_ball_iff (by positivity)).mpr ⟨_,fun _ h => hw _ (List.mem_of_mem_drop h),
      Nat.cast_le.mpr (by rw [List.length_drop]; omega),rfl⟩

lemma exchange (a b x y : A n) :
    signal x a⁻¹ * signal y b = signal y b * signal x a⁻¹ ↔
    x * signal y (a*b) = signal y (a*b) * x := by
  have e : Function.Injective (fun z : A n => a*z*a⁻¹) := by
    intro i j h; exact mul_left_cancel (mul_right_cancel h)
  rw [←e.eq_iff]
  simp only [signal,inv_inv,mul_inv_rev,mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left]

lemma shortest (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ d : ℕ, (∃ g ∈ ball S d, x * signal y g ≠ signal y g * x) ∧
      ∃ X Y : ℕ → A n,
        (∀ i j, i < j → j < d → X i * Y j = Y j * X i) ∧
        ∀ i < d, X i*Y i ≠ Y i*X i ∧
          (∃ a ∈ ball S d, X i = signal x a) ∧ (∃ b ∈ ball S d, Y i = signal y b) := by
  classical
  obtain ⟨g,ne⟩ := exists_break hn hx hy
  obtain ⟨k,hk⟩ := generated gen g
  have e : ∃ d : ℕ, ∃ g ∈ ball S d, x * signal y g ≠ signal y g * x := ⟨_,_,hk,ne⟩
  let d := Nat.find e
  obtain ⟨z,hz,ne⟩ := Nat.find_spec e
  have each (i : ℕ) : ∃ a b : A n, i < d → a ∈ ball S i ∧ b ∈ ball S (d-i:ℕ) ∧ a*b = z := by
    by_cases hi : i < d
    · obtain ⟨a,ha,b,hb,h⟩ := split (d:=d) hz hi.le
      exact ⟨a,b,fun _ => ⟨ha,hb,h⟩⟩
    exact ⟨1,1,fun h => (hi h).elim⟩
  choose a b h using each
  refine ⟨d,⟨z,hz,ne⟩,fun i => signal x (a i)⁻¹,fun i => signal y (b i),?_,?_⟩
  · intro i j ij jd
    apply (exchange _ _ _ _).mpr
    by_contra fail
    have dist : a i*b j ∈ ball S ((i+(d-j):ℕ):ℝ) := by
      rw [Nat.cast_add]
      exact mem_ball_mul (by positivity) (by positivity) (h i (by omega)).1 (h j jd).2.1
    exact (Nat.find_min e (show i+(d-j) < d by omega)) ⟨_,dist,fail⟩
  intro i hi
  obtain ⟨ha,hb,eq⟩ := h i hi
  refine ⟨fun hc => ne (by rw [←eq]; exact (exchange _ _ _ _).mp hc),
    ⟨_,mem_ball_inv (ball_mono (Nat.cast_le.mpr hi.le) ha),rfl⟩,
    ⟨_,ball_mono (Nat.cast_le.mpr (Nat.sub_le d i)) hb,rfl⟩⟩

end Six.CycleSplits
end
