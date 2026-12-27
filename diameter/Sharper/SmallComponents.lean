import SmallExplore

/-! A small non-singleton component needs four fixed letters in the exposure
or an early return to a previously discovered vertex. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.SmallPins
open Classical Babai.Alt.Nest Babai.Alt.Paths

variable {n K l j : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {q : ℝ}
  {P : Exposed n} {C : Triple n → Prop} {i : Fin 3} {v y x : Fin n}
  {D : Finset (Fin n)} {g : A n}

theorem explore (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (cap : K ≤ start n)
    (pin : Pinned P C) (sub : covered P D) (two : 2 ≤ D.card)
    (info : ∀ w, C w → D ⊆ reach g x w ∧ (reach g x w).card ≤ K)
    (count : total P = 2*(D.card-1)+j) (budget : K+4 ≤ l+D.card+j) :
    (μ.iid 3).prob C ≤ cost g K (total P) j l := by
  induction l generalizing C P D j with
  | zero =>
    by_cases e : ∃ w, C w
    · obtain ⟨w,hw⟩ := e
      have b := (card_le_card (info w hw).1).trans (info w hw).2
      have h := pin.bound t law (fun i => (card_le_card (sub i)).trans (b.trans cap))
      simpa only [cost,show 4-j=0 by omega,pow_zero,mul_one] using h
    rw [(μ.iid 3).zero_prob (fun w _ h => e ⟨w,h⟩)]
    exact cost_nn _ _ _ _ _
  | succ l ih =>
    by_cases e : ∃ w, C w
    · obtain ⟨w,hw⟩ := e
      have b := (card_le_card (info w hw).1).trans (info w hw).2
      by_cases hj : j < 4
      · obtain ⟨i,v,hv,free⟩ := sub.slot (by omega)
        let L := fun w => C w ∧ (w i).val v ∈ fixed g
        let R := fun w => C w ∧ (back (w i) g).val v ∈ D ∧ (back (w i) g).val v ≠ v
        let N := fun w => C w ∧ (back (w i) g).val v ∉ D
        have a : (μ.iid 3).prob L ≤ (fixed g).card * cost g K (total P+1) (j+1) l := by
          let F := fun (z : Fin n) (w : Triple n) => C w ∧ (w i).val v = z
          apply (μ.iid 3).union_bound (fixed g) F
            (fun w _ h => ⟨_,h.2,h.1,rfl⟩)
          intro z _
          have c : Pinned (add P i v) (F z) := pin.insert_pin
            (fun _ h => h.1) (fun _ _ h k => h.2.trans k.2.symm)
          have a := ih (j:=j+1) c (sub.add_pin i hv) two
            (fun w h => info w h.1) (by rw [total_add free];omega) (by omega)
          rwa [total_add free] at a
        have z : (μ.iid 3).prob R ≤ (D.card:ℝ) * (weight n (total P) * (4/(n:ℝ))) := by
          let F := fun y w => C w ∧ Turn g i v y w
          have h (y : Fin n) (hy : y ∈ D.erase v) :
              (μ.iid 3).prob (F y) ≤ weight n (total P) * (4/(n:ℝ)) :=
            old_one t law (b.trans cap) pin sub hv free
              (mem_erase.mp hy).2 (mem_erase.mp hy).1
          refine ((μ.iid 3).union_bound (P:=R) (D.erase v) F
            (fun w _ h => ⟨_,mem_erase.mpr ⟨h.2.2,h.2.1⟩,h.1,rfl⟩) h).trans ?_
          apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le)
          exact mul_nonneg (weight_nonneg _ _) (by positivity)
        have f : (μ.iid 3).prob N ≤ (n:ℝ)*n * cost g K (total P+1+1) j l := by
          let F := fun (a : Fin n × Fin n) w =>
            C w ∧ a.1 ∉ D ∧ (w i).val v = a.2 ∧ Turn g i v a.1 w
          have h (a : Fin n × Fin n) (_ : a ∈ (univ : Finset (Fin n × Fin n))) :
              (μ.iid 3).prob (F a) ≤ cost g K (total P+1+1) j l := by
            by_cases fresh : a.1 ∉ D
            · have p : Pinned (add (add P i v) i a.1) (F a) :=
                pin.edge (g:=g) (z:=a.2) (fun _ h => h.1)
                  (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
              have c := sub.add_pin i hv
              have h₁ : a.1 ∉ add P i v i := fun e => fresh (c i e)
              have d := (c.larger a.1).add_pin i (mem_insert_self _ _)
              have sz := card_insert_of_notMem fresh
              have aux (w) (hw : F a w) :
                  insert a.1 D ⊆ reach g x w ∧ (reach g x w).card ≤ K :=
                ⟨insert_subset (next_mem ((info w hw.1).1 hv) hw.2.2.2) (info w hw.1).1,
                 (info w hw.1).2⟩
              have result := ih (j:=j) p d (by omega) aux
                (by rw [total_add h₁,total_add free];omega) (by omega)
              rwa [total_add h₁,total_add free] at result
            rw [(μ.iid 3).zero_prob (fun _ _ h => fresh h.2.1)]
            exact cost_nn _ _ _ _ _
          have u := (μ.iid 3).union_bound (P:=N) univ F
            (fun w _ h => ⟨((back (w i) g).val v,(w i).val v),mem_univ _,h.1,h.2,rfl,rfl⟩) h
          rwa [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at u
        have all : (μ.iid 3).prob C ≤ (μ.iid 3).prob L + (μ.iid 3).prob (fun w => R w ∨ N w) := by
          apply (μ.iid 3).split_le
          intro w _ h
          by_cases m : (back (w i) g).val v = v
          · exact Or.inl ⟨h,back_fixed.mp (mem_fixed.mpr m)⟩
          by_cases inside : (back (w i) g).val v ∈ D
          · exact Or.inr (Or.inl ⟨h,inside,m⟩)
          exact Or.inr (Or.inr ⟨h,inside⟩)
        exact (all.trans (add_le_add a (((μ.iid 3).prob_or R N).trans (add_le_add z f)))).trans
          (price t lo D.card b hj _ _)
      have h := pin.bound t law (fun i => (card_le_card (sub i)).trans (b.trans cap))
      apply h.trans
      rw [cost,show 4-j=0 by omega,pow_zero,mul_one]
      exact le_mul_of_one_le_right (weight_nonneg _ _)
        (one_le_pow₀ (by unfold rate; linarith only [Nat.cast_nonneg (α:=ℝ) K]))
    rw [(μ.iid 3).zero_prob (fun w _ h => e ⟨w,h⟩)]
    exact cost_nn _ _ _ _ _

theorem some_move {w : Triple n} (h : 2 ≤ (reach g x w).card) :
    ∃ i, (back (w i) g).val x ≠ x := by
  by_contra! no
  have p : fixes (tripleSet g w) {x} := by
    intro a ha y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [mem_singleton.mp hy]
    exact no i
  obtain ⟨y,hy,ne⟩ := exists_mem_ne h x
  obtain ⟨u,rfl⟩ := mem_orb.mp hy
  exact ne (p.gen u.property (mem_singleton_self x))

def constant (K : ℕ) : ℝ := 324 * rate K ^ (K+2)

/-- Each initial move gives two prescribed images in one conjugator.
Counting all possible moves pays for these two initial prescriptions. -/
theorem small_nontrivial (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (cap : K ≤ start n) (x : Fin n) :
    (μ.iid 3).prob (fun w => 2 ≤ (reach g x w).card ∧ (reach g x w).card ≤ K) ≤
      constant K * density g ^ 4 := by
  let C := fun w => 2 ≤ (reach g x w).card ∧ (reach g x w).card ≤ K
  let E := fun (a : Fin 3 × Fin n × Fin n) (w : Triple n) =>
    C w ∧ a.2.1 ≠ x ∧ (w a.1).val x = a.2.2 ∧ Turn g a.1 x a.2.1 w
  have cover (w) (_ : w ∈ pool B 3) (h : C w) : ∃ a ∈ univ, E a w := by
    obtain ⟨i,hi⟩ := some_move h.1
    exact ⟨(i,(back (w i) g).val x,(w i).val x),mem_univ _,h,hi,rfl,rfl⟩
  have each (a) (_ : a ∈ univ) :
      (μ.iid 3).prob (E a) ≤ cost g K 2 0 (K+2) := by
    rcases a with ⟨i,y,z⟩
    by_cases ne : y ≠ x
    · let P : Exposed n := fun _ => ∅
      have pin : Pinned P (fun _ => True) := by simp [Pinned,P]
      have p : Pinned (add (add P i x) i y) (E (i,y,z)) :=
        pin.edge (g:=g) (z:=z) (fun _ _ => trivial)
          (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)
      have u : covered P ({x,y} : Finset (Fin n)) := by simp [covered,P]
      have sub := (u.add_pin i (mem_insert_self _ _)).add_pin i (by simp : y ∈ ({x,y} : Finset (Fin n)))
      have size : ({x,y} : Finset (Fin n)).card = 2 := by simp [ne.symm]
      have cnt : total (add (add P i x) i y) = 2 := by
        rw [total_add (show y ∉ add P i x i by simp [P,ne]),total_add (by simp [P])]
        simp [total,P]
      have info (w) (hw : E (i,y,z) w) : ({x,y} : Finset (Fin n)) ⊆ reach g x w ∧
          (reach g x w).card ≤ K := by
        have hx : x ∈ reach g x w := orb_self _ _
        exact ⟨insert_subset hx (singleton_subset_iff.mpr (next_mem hx hw.2.2.2)),hw.1.2⟩
      have hh := explore (l:=K+2) (j:=0) t law lo cap p sub (by omega) info
        (by omega) (by omega)
      rwa [cnt] at hh
    rw [(μ.iid 3).zero_prob (fun _ _ h => ne h.2.1)]
    exact cost_nn _ _ _ _ _
  apply ((μ.iid 3).union_bound univ E cover each).trans
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,cost,constant,weight]
  have np := t.large.pos
  apply le_of_eq
  norm_num
  field_simp
  ring

/-- The cutoff in Thirteen.Short.bigPart. -/
theorem small_components (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (x : Fin n) :
    (μ.iid 3).prob (fun w =>
      2 ≤ (orb (gen (univ.image fun i => back (w i) g)) x).card ∧
      (orb (gen (univ.image fun i => back (w i) g)) x).card ≤ 10^8) ≤
      constant (10^8) * ((fixed g).card/(n:ℝ))^4 := by
  have cap : 10^8 ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_trans _ (Babai.Alt.start_sq n)
    push_cast
    nlinarith only [t.large.L]
  exact small_nontrivial t law lo cap x


end Diameter250.Faster.Independent.SmallPins
end
