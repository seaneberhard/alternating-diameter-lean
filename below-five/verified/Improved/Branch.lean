import Improved.CrossPrice

/-!
# One conjugate joins all orbitals

The next edge is chosen in the source orbital with both endpoints
outside the exposed domain. Each failed test gives either two or four
new arrows. At most 5000 arrows are queried on any branch.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n m : ℕ} {B : Finset (A n)} {g v w : A n}
    {D : Finset (Fin n)} {x y z : Fin n} {q : ℝ}
    {μ : Law B} {H : Subgroup (A n)} {E : Finset (Fin n × Fin n)}
    {C : A n → Prop}


def costAt (n : ℕ) (q : ℝ) (d m : ℕ) := 3 * (2/(n:ℝ))^d * ((q^4)⁻¹)^m

lemma Pins.pair {i j : Fin n} (c : Pins D C) (u : Fin n × Fin n) :
    Pins (insert i (insert j D)) (fun v => C v ∧ (v.val i,v.val j) = u) := by
  have p : Pins (insert j D) (fun v => C v ∧ (v.val i,v.val j) = u) :=
    c.more (fun _ h => h.1) (fun _ h => show _ = u.2 from congrArg Prod.snd h.2)
  exact p.more (fun _ h => h) (fun _ h => show _ = u.1 from congrArg Prod.fst h.2)

lemma Pins.images {i j : Fin n} (c : Pins D C) (g : A n) (u a : Fin n × Fin n) :
    Pins (insert a.1 (insert a.2 (insert i (insert j D)))) (fun v => C v ∧
      (v.val i,v.val j) = u ∧ ((back v g).val i,(back v g).val j) = a) := by
  let T := fun v => C v ∧ (v.val i,v.val j) = u ∧ ((back v g).val i,(back v g).val j) = a
  have t : Pins (insert i (insert j D)) T :=
    (c.pair (i:=i) (j:=j) u).sub (fun _ h => ⟨h.1,h.2.1⟩)
  have e (v) (h : T v) :
      (v.val a.1,v.val a.2) = (g.val u.1,g.val u.2) := by
    rw [←h.2.1,←h.2.2]
    dsimp
    rw [back_val,back_val]
  have p : Pins (insert a.2 (insert i (insert j D))) T :=
    t.more (a:=g.val u.2) (fun _ h => h) (fun v h => congrArg Prod.snd (e v h))
  exact p.more (a:=g.val u.1) (fun _ h => h) (fun v h => congrArg Prod.fst (e v h))

lemma branch (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (hi : ((fixed g).card:ℝ) ≤ q^990)
    (hD : DenseSet (orb H z) q) (hx : x ∈ orb H z) (hy : y ∈ orb H z)
    (ne : x ≠ y) (sparse : (Eᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹)
    (pin : Pins D C) (miss : ∀ v, C v → Misses H E x y (back v g).val)
    (count : D.card + 4*m ≤ 5000) :
    μ.prob C ≤ costAt n q D.card m := by
  induction m generalizing C D with
  | zero =>
    rw [costAt,pow_zero,mul_one]
    exact pin.prob t law (by have := t.large.start_low;omega)
  | succ m ih =>
    by_cases exist : ∃ w, C w
    · obtain ⟨w,hw⟩ := exist
      have k := hD.major t
      have sz : 10^8 ≤ n := by exact_mod_cast t.card
      obtain ⟨u,dx,dy⟩ := avoid_set (D:=D) hx hy (by omega)
      let i := u • x
      let j := u • y
      have diff : i ≠ j := u.val.val.injective.ne ne
      let W := insert i (insert j D)
      have cw : W.card = D.card+2 := by
        unfold W
        rw [card_insert_of_notMem (by exact fun h => (mem_insert.mp h).elim diff dx),
          card_insert_of_notMem dy]
      let Z := hazards D w g
      let U := fun v : A n => (v.val i,v.val j)
      have bad : μ.prob (fun v => C v ∧ U v ∈ Z) ≤ (Z.card:ℝ)*costAt n q (D.card+2) m := by
        apply μ.union_bound Z (fun a v => C v ∧ U v = a)
          (fun v _ h => ⟨_,h.2,h.1,rfl⟩)
        intro a _
        rw [← cw]
        exact ih (pin.pair (i:=i) (j:=j) a) (fun v h => miss v h.1) (by omega)
      let R := fun v => ((back v g).val i,(back v g).val j)
      let F := (Eᶜ).filter (fun a => a.1 ∉ W ∧ a.2 ∉ W ∧ a.1 ≠ a.2)
      let L : Finset ((Fin n × Fin n) × (Fin n × Fin n)) := univ ×ˢ F
      have good : μ.prob (fun v => C v ∧ U v ∉ Z) ≤
          (L.card:ℝ)*costAt n q (D.card+4) m := by
        refine μ.union_bound L (fun a v => C v ∧ U v = a.1 ∧ R v = a.2) ?_ ?_
        · intro v _ h
          have s := is_fresh pin hw h.1 h.2
          exact ⟨(U v,R v),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
            ⟨mem_compl.mpr (miss v h.1 u),s.1,s.2,(back v g).val.injective.ne diff⟩⟩,h.1,rfl,rfl⟩
        intro a ha
        obtain ⟨f,l,r⟩ := (mem_filter.mp (mem_product.mp ha).2).2
        have e : (insert a.2.1 (insert a.2.2 W)).card = D.card+4 := by
          rw [card_insert_of_notMem (by simp [f,r]),card_insert_of_notMem l,cw]
        rw [← e]
        exact ih (pin.images (i:=i) (j:=j) g a.1 a.2) (fun v h => miss v h.1) (by omega)
      have sum : μ.prob C ≤ (Z.card:ℝ)*costAt n q (D.card+2) m +
          (L.card:ℝ)*costAt n q (D.card+4) m :=
        le_trans (μ.split_le (P:=fun v => C v ∧ U v ∈ Z) (Q:=fun v => C v ∧ U v ∉ Z) (fun v _ h => or_iff_not_imp_left.mpr fun a =>
          ⟨h,fun e => a ⟨h,e⟩⟩)) (add_le_add bad good)
      have l : (L.card:ℝ) ≤ ((n:ℝ)*n)*(Eᶜ.card:ℝ) := by
        unfold L
        rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin]
        exact_mod_cast Nat.mul_le_mul_left (n*n) (card_filter_le Eᶜ _)
      apply sum.trans
      let b := costAt n q D.card m
      have nn : 0 ≤ b := by unfold b costAt; positivity
      have cp := branch_price t (D:=D) (by omega) hi w sparse
      calc
        _ ≤ (Z.card:ℝ)*costAt n q (D.card+2) m +
            (n*n:ℝ)*(Eᶜ.card:ℝ)*costAt n q (D.card+4) m :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right l (by unfold costAt; positivity))
        _ = (((Z.card:ℝ)*(2/n)^2 + ((n:ℝ)*n)*(Eᶜ.card:ℝ)*(2/n)^4))*b := by
          unfold b costAt
          rw [pow_add,pow_add]
          ring
        _ ≤ (q^4)⁻¹*b := mul_le_mul_of_nonneg_right cp nn
        _ = costAt n q D.card (m+1) := by unfold b costAt;rw [pow_succ];ring
    rw [μ.zero_prob (fun v _ h => exist ⟨v,h⟩)]
    unfold costAt
    positivity


lemma one_orbital (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (hi : ((fixed g).card:ℝ) ≤ q^990)
    (hD : DenseSet (orb H z) q) (hx : x ∈ orb H z) (hy : y ∈ orb H z)
    (ne : x ≠ y) (sparse : (Eᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹) :
    μ.prob (fun v => Misses H E x y (back v g).val) ≤ ((n:ℝ)^4)⁻¹ := by
  have h := branch t law hi hD hx hy ne sparse
    (C:=fun v => Misses H E x y (back v g).val) (D:=∅) (m:=1250)
    (fun _ _ _ _ i hi => (notMem_empty i hi).elim) (fun _ a => a) (by simp)
  rw [costAt,card_empty,pow_zero,mul_one,inv_pow,←pow_mul,
    show 4*1250=1000*5 by decide,pow_mul,t.total] at h
  apply h.trans
  have p := t.large.pos
  field_simp
  linarith only [t.card]

lemma crossing_single (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (hi : ((fixed g).card:ℝ) ≤ q^990)
    (e : DenseEdge H x y q) :
    μ.prob (fun v => ¬Cross H (orb H x) (orb H (x,y)) (back v g)) ≤ 1/100 := by
  let D := orb H x
  let E := orb H (x,y)
  let Z := (D ×ˢ D).filter fun z => z.1 ≠ z.2
  refine (μ.union_bound (r:=((n:ℝ)^4)⁻¹) Z (fun z v => Misses H E z.1 z.2 (back v g).val) ?_ ?_).trans ?_
  · intro v _ b
    unfold Cross at b
    push Not at b
    obtain ⟨a,ha,c,hc,ne,h⟩ := b
    exact ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,ne⟩,h⟩
  · intro z hz
    obtain ⟨m,n⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp m
    exact one_orbital t law hi (e.first t) a b n (e.sparse t)
  have h : Z.card ≤ n*n := by simpa using card_le_univ Z
  have np := t.large.pos
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h)
    (by positivity : 0 ≤ ((n:ℝ)^4)⁻¹)).trans
  rw [Nat.cast_mul]
  field_simp
  linarith only [t.card,le_self_pow₀ t.large.one.le (by decide : (2:ℕ) ≠ 0)]

end Babai.Alt.Blocks
