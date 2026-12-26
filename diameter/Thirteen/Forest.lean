import Thirteen.Path
import Improved.Branch

/-! Each directed step to a new orbit specifies a new letter of the
conjugating permutation. Only its image at the departure may need to
be chosen. The cost is charged to the complete branch. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.XIII
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n m : ℕ} {B U : Finset (A n)} {μ : Babai.Law U} {g c : A n} {q : ℝ}
    {x z i j : Fin n} {D F : Finset (Fin n)} {C : A n → Prop}

private lemma forest_edge (t : Size n q) (pin : Pins D C)
    (edge : ∀ v, C v → (back v g).val i = j) (fresh : j ∉ insert i D)
    (nextStep : ∀ P : A n → Prop, (∀ v, P v → C v) →
      Pins (insert j (insert i D)) P →
      μ.prob P ≤ costAt n q (insert j (insert i D)).card m) :
    μ.prob C ≤ (4/(n:ℝ))*costAt n q D.card m := by
  have paid (P : A n → Prop) (sub : ∀ v, P v → C v) (readI : Pins (insert i D) P) :
      μ.prob P ≤ costAt n q (insert j (insert i D)).card m := by
    apply nextStep P sub
    intro v w hv hw a ha
    rcases mem_insert.mp ha with rfl | h
    · exact (back_at.mp (edge v (sub v hv))).symm.trans
        ((congrArg g.val (readI v w hv hw i (mem_insert_self _ _))).trans
          (back_at.mp (edge w (sub w hw))))
    exact readI v w hv hw a h
  by_cases seen : i ∈ D
  · have readI : Pins (insert i D) C := by rwa [insert_eq_of_mem seen]
    have b := paid C (fun _ h => h) readI
    rw [card_insert_of_notMem fresh,insert_eq_of_mem seen] at b
    apply b.trans
    calc
      _ = (2/(n:ℝ))*costAt n q D.card m := by
        unfold costAt
        rw [pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
        (by unfold costAt; positivity)
  have b : μ.prob C ≤ ((univ : Finset (Fin n)).card:ℝ) *
      costAt n q (insert j (insert i D)).card m := by
    refine μ.union_bound univ (fun a v => C v ∧ v.val i = a)
      (fun v _ h => ⟨_,mem_univ _,h,rfl⟩) ?_
    intro a _
    exact paid (fun v => C v ∧ v.val i = a) (fun _ h => h.1)
      (pin.more (a:=a) (fun _ h => h.1) (fun _ h => h.2))
  rw [card_univ,Fintype.card_fin,card_insert_of_notMem fresh,card_insert_of_notMem seen] at b
  refine b.trans_eq ?_
  have np := t.large.pos
  unfold costAt
  rw [pow_succ,pow_succ]
  field_simp <;> ring

private lemma forest_price (t : Size n q) {a b : ℝ}
    (ha : a ≤ 10^8) (hb : b ≤ (q^6)⁻¹*n) (pa : 0 ≤ a) (pb : 0 ≤ b) :
    a*(b*((4/(n:ℝ))*costAt n q D.card m)) ≤ costAt n q D.card (m+1) := by
  have qp := t.pos
  have np := t.large.pos
  have big : 4*10^8 ≤ q^2 := by
    have h := pow_le_pow_left₀ (by norm_num) t.big 2
    norm_num at h
    linarith only [h]
  have price : a*b*(4/(n:ℝ)) ≤ (q^4)⁻¹ := by
    calc
      _ ≤ (10^8)*((q^6)⁻¹*n)*(4/(n:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul ha hb pb (by positivity)) (by positivity)
      _ = (4*10^8)*(q^6)⁻¹ := by field_simp <;> ring
      _ ≤ q^2*(q^6)⁻¹ := mul_le_mul_of_nonneg_right big (by positivity)
      _ = (q^4)⁻¹ := by field_simp <;> ring
  calc
    _ = (a*b*(4/(n:ℝ))) * costAt n q D.card m := by ring
    _ ≤ (q^4)⁻¹ * costAt n q D.card m :=
      mul_le_mul_of_nonneg_right price (by unfold costAt; positivity)
    _ = _ := by unfold costAt; rw [pow_succ]; ring

private lemma forest_source (h : BadPath B c m F x) : x ∉ F ∧ x ∉ bigPart B := by
  cases h with
  | nil a b => exact ⟨a,b⟩
  | cons a b _ _ => exact ⟨a,b⟩

private lemma forest_bound (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (dense : DenseSet (orb (gen B) z) q) (hz : z ∈ bigPart B)
    (pin : Pins D C) (readSet : D ⊆ insert x F)
    (path : ∀ v, C v → BadPath B (back v g) m F x)
    (count : D.card + 2*m ≤ 2000) :
    μ.prob C ≤ costAt n q D.card m := by
  induction m generalizing D F x C with
  | zero =>
    rw [costAt,pow_zero,mul_one]
    exact pin.prob t law (by have := t.large.start_low; omega)
  | succ m ih =>
    by_cases exist : ∃ v, C v
    · obtain ⟨w,hw⟩ := exist
      let O := orb (gen B) x
      let J := (orb (gen B) z)ᶜ.filter fun j => j ∉ F ∪ O
      have small : O.card ≤ 10^8 := le_of_not_gt fun h =>
        (forest_source (path w hw)).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have lost : (J.card:ℝ) ≤ (q^6)⁻¹*n :=
        (Nat.cast_le.mpr (card_filter_le (orb (gen B) z)ᶜ (fun j => j ∉ F ∪ O))).trans dense.lost
      have sub : D ⊆ F ∪ O := by
        intro a ha
        rcases mem_insert.mp (readSet ha) with rfl | h
        · exact mem_union_right _ (orb_self _ _)
        exact mem_union_left _ h
      refine le_trans ?_ (forest_price (D:=D) (m:=m) (a:=(O.card:ℝ)) (b:=(J.card:ℝ))
        t (by exact_mod_cast small) lost (by positivity) (by positivity))
      refine μ.union_bound O (fun i v => C v ∧
        BadPath B (back v g) m (F ∪ O) ((back v g).val i)) ?_ ?_
      · intro v _ hv
        cases path v hv with
        | cons _ _ hi tail => exact ⟨_,hi,hv,tail⟩
      intro i hi
      have visited : insert i D ⊆ F ∪ O :=
        insert_subset_iff.mpr ⟨mem_union_right _ hi,sub⟩
      refine μ.union_bound J (fun j v => C v ∧ (back v g).val i = j ∧
        BadPath B (back v g) m (F ∪ O) j) ?_ ?_
      · intro v _ h
        obtain ⟨fresh,smallJ⟩ := forest_source h.2
        refine ⟨_,mem_filter.mpr ⟨mem_compl.mpr ?_,fresh⟩,h.1,rfl,h.2⟩
        intro he
        apply smallJ
        have hb : 10^8 < (orb (gen B) ((back v g).val i)).card := by
          rw [orb_shift he]
          exact (mem_filter.mp hz).2
        exact mem_filter.mpr ⟨mem_univ _,hb⟩
      intro j hj
      have fresh : j ∉ insert i D := fun h => (mem_filter.mp hj).2 (visited h)
      refine forest_edge (g:=g) (i:=i) (j:=j) (D:=D) (m:=m)
        (C:=fun v => C v ∧ (back v g).val i = j ∧ BadPath B (back v g) m (F ∪ O) j) t
        (pin.sub (fun _ h => h.1)) (fun _ h => h.2.1) fresh ?_
      intro P hP pP
      exact ih (F:=F ∪ O) (x:=j) (D:=insert j (insert i D)) (C:=P) pP
        (insert_subset_insert j visited)
        (fun v h => (hP v h).2.2)
        (by have ci := card_insert_le i D; have cj := card_insert_le j (insert i D); omega)
    rw [μ.zero_prob (fun v _ h => exist ⟨v,h⟩)]
    unfold costAt
    positivity

lemma near13 (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (dense : DenseSet (orb (gen B) z) q) :
    μ.prob (fun v => ¬Near B (back v g) z) ≤ 1/100 := by
  have hz : z ∈ bigPart B := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h : 10^8 < ((orb (gen B) z).card:ℝ) := by
      linarith only [dense.huge t,t.step (by decide : 1 < 999),t.big]
    exact_mod_cast h
  let W := fun (x : Fin n) (v : A n) => BadPath B (back v g) 1000 ∅ x
  have union : μ.prob (fun v => ¬Near B (back v g) z) ≤
      ((univ : Finset (Fin n)).card:ℝ)*costAt n q (∅ : Finset (Fin n)).card 1000 := by
    refine μ.union_bound univ W ?_ ?_
    · intro v _ h
      obtain ⟨x,hx⟩ := badPath_of_not_near hz h
      exact ⟨x,mem_univ _,hx⟩
    intro x _
    exact forest_bound (C:=W x) (F:=∅) (x:=x) (g:=g) (m:=1000) (D:=∅)
      t law dense hz (fun _ _ _ _ a ha => (notMem_empty a ha).elim)
      (empty_subset _) (fun _ h => h) (by simp)
  rw [card_univ,Fintype.card_fin,costAt,card_empty,pow_zero,mul_one,inv_pow,←pow_mul,
    show 4*1000=1000*4 by decide,pow_mul,t.total] at union
  apply union.trans
  have np := t.large.pos
  calc
    _ = 3 / (n:ℝ)^3 := by field_simp <;> ring
    _ ≤ 1/100 := by
      field_simp
      linarith only [t.card,le_self_pow₀ t.large.one.le (by decide : (3:ℕ) ≠ 0)]

end Diameter250.XIII
