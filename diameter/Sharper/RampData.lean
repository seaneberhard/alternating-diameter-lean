import Thirteen.Data
import Improved.FinalJump

/-!
# Four conjugates at the intermediate tuple level

Adapted from Improved.EdgePins and Thirteen.Cross, Forest, Hub and Data.
The two exposure arguments use at most 5000 images. The hub comparison
queries at most 16 times the path parameter plus four images.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.RampData
open Classical Babai.Alt.Nest Babai.Alt.Paths Diameter250.XIII

section
variable {n : ℕ} {q : ℝ} {B : Finset (A n)} {μ : Babai.Law B}

private def PinBound {n : ℕ} {B : Finset (A n)} (μ : Babai.Law B) : Prop :=
  ∀ {D : Finset (Fin n)} {C : A n → Prop}, Pins D C → D.card ≤ 5000 →
    μ.prob C ≤ 3*(2/(n:ℝ))^D.card

private lemma pin_bound (hn : Tall n) (t : Size n q)
    (law : TestLaw μ Subtype.val (Shuffle.ramp n)) : PinBound μ := by
  intro D C c small
  have count : D.card ≤ Shuffle.ramp n := small.trans ((by decide : 5000 ≤ 10000).trans
    (Shuffle.ramp_large hn.toRoom))
  by_cases hv : ∃ v, C v
  · obtain ⟨v,hv⟩ := hv
    have large := t.large
    have p := large.pos
    have cost := law count (cylinder_reads D v).query
      (fun w => by rw [abs_of_nonneg (bit_pos _)];exact bit_le _)
    have diff : μ.prob (fun w => cylinder D v w.val) -
        (randomPerm n).prob (cylinder D v) ≤ 2*precision n (Shuffle.ramp n) := (abs_le.mp cost).2
    have b : precision n (Shuffle.ramp n) ≤ (2/(n:ℝ))^D.card := by
      rw [precision,←inv_pow]
      refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ large.one.le)
        (show D.card ≤ 10*Shuffle.ramp n by omega)).trans ?_
      exact pow_le_pow_left₀ (by positivity) (by rw [←one_div];gcongr;norm_num) _
    have u : μ.prob C ≤ μ.prob (fun w => cylinder D v w.val) :=
      μ.prob_mono (fun w _ h => c w v h hv)
    have := large.size
    linarith only [diff,b,u,cylinder_prob t v (D:=D) (by omega)]
  rw [μ.zero_prob (fun v _ h => hv ⟨v,h⟩)]
  positivity

end

section
variable {n m : ℕ} {B S : Finset (A n)} {g : A n}
    {D : Finset (Fin n)} {x y : Fin n} {q : ℝ}
    {μ : Babai.Law S} {E : Finset (Fin n × Fin n)} {C : A n → Prop}

private def ShortMisses (B : Finset (A n)) (E : Finset (Fin n × Fin n))
    (x y : Fin n) (c : A n) : Prop :=
  ∀ u ∈ ball B (10^9), (c.val (u.val x), c.val (u.val y)) ∉ E

private lemma hub_sparse (t : Size n q) (e : Hub B E x y q) :
    (Eᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹ := by
  have a : E.card ≤ n*n := by simpa using card_le_univ E
  rw [card_compl,Fintype.card_prod,Fintype.card_fin,Nat.cast_sub a,Nat.cast_mul]
  have np := t.large.pos
  have h := t.pos
  have le : (n:ℝ)*n-E.card ≤ (q^6)⁻¹*n^2 := by
    linarith only [e.1]
  apply (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans
  field_simp
  linarith [t.big]

private lemma short_branch (t : Size n q) (law : PinBound μ)
    (hi : ((fixed g).card:ℝ) ≤ q^990)
    (hx : x ∈ bigPart B) (hy : y ∈ bigPart B)
    (ne : x ≠ y) (sparse : (Eᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹)
    (pin : Pins D C) (miss : ∀ v, C v → ShortMisses B E x y (back v g))
    (count : D.card + 4*m ≤ 5000) :
    μ.prob C ≤ costAt n q D.card m := by
  induction m generalizing C D with
  | zero =>
    rw [costAt,pow_zero,mul_one]
    exact law pin (by omega)
  | succ m ih =>
    by_cases exist : ∃ w, C w
    · obtain ⟨w,hw⟩ := exist
      obtain ⟨u,hu,dx,dy⟩ := avoid_short (D:=D) hx hy (by omega)
      let i := u.val x
      let j := u.val y
      have diff : i ≠ j := u.val.injective.ne ne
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
            ⟨mem_compl.mpr (miss v h.1 u hu),s.1,s.2,(back v g).val.injective.ne diff⟩⟩,h.1,rfl,rfl⟩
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


private lemma short_one (t : Size n q) (law : PinBound μ)
    (hi : ((fixed g).card:ℝ) ≤ q^990)
    (hx : x ∈ bigPart B) (hy : y ∈ bigPart B)
    (ne : x ≠ y) (sparse : (Eᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹) :
    μ.prob (fun v => ShortMisses B E x y (back v g)) ≤ ((n:ℝ)^4)⁻¹ := by
  have h := short_branch t law hi hx hy ne sparse
    (C:=fun v => ShortMisses B E x y (back v g)) (D:=∅) (m:=1250)
    (fun _ _ _ _ i hi => (notMem_empty i hi).elim) (fun _ a => a) (by simp)
  rw [costAt,card_empty,pow_zero,mul_one,inv_pow,←pow_mul,
    show 4*1250=1000*5 by decide,pow_mul,t.total] at h
  apply h.trans
  have p := t.large.pos
  field_simp
  linarith only [t.card]

private lemma crossing_ramp (t : Size n q) (law : PinBound μ)
    (hi : ((fixed g).card:ℝ) ≤ q^990)
    (h : Hub B E x y q) :
    μ.prob (fun v => ¬ShortCross B E (back v g)) ≤ 1/100 := by
  let D := bigPart B
  let Z := (D ×ˢ D).filter fun z => z.1 ≠ z.2
  refine (μ.union_bound (r:=((n:ℝ)^4)⁻¹) Z (fun z v => ShortMisses B E z.1 z.2 (back v g)) ?_ ?_).trans ?_
  · intro v _ b
    unfold ShortCross at b
    push Not at b
    obtain ⟨a,ha,c,hc,ne,h⟩ := b
    exact ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,ne⟩,h⟩
  · intro z hz
    obtain ⟨m,n⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp m
    exact short_one t law hi (B:=B) a b n (hub_sparse t h)
  have h : Z.card ≤ n*n := by simpa using card_le_univ Z
  have np := t.large.pos
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h)
    (by positivity : 0 ≤ ((n:ℝ)^4)⁻¹)).trans
  rw [Nat.cast_mul]
  field_simp
  linarith only [t.card,le_self_pow₀ t.large.one.le (by decide : (2:ℕ) ≠ 0)]

end

section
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
  field_simp; ring

private lemma forest_price (t : Size n q) {a b : ℝ}
    (ha : a ≤ 10^8) (hb : b ≤ (q^6)⁻¹*n) (_pa : 0 ≤ a) (pb : 0 ≤ b) :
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
      _ = (4*10^8)*(q^6)⁻¹ := by field_simp
      _ ≤ q^2*(q^6)⁻¹ := mul_le_mul_of_nonneg_right big (by positivity)
      _ = (q^4)⁻¹ := by field_simp
  calc
    _ = (a*b*(4/(n:ℝ))) * costAt n q D.card m := by ring
    _ ≤ (q^4)⁻¹ * costAt n q D.card m :=
      mul_le_mul_of_nonneg_right price (by unfold costAt; positivity)
    _ = _ := by unfold costAt; rw [pow_succ]; ring

private lemma forest_source (h : BadPath B c m F x) : x ∉ F ∧ x ∉ bigPart B := by
  cases h with
  | nil a b => exact ⟨a,b⟩
  | cons a b _ _ => exact ⟨a,b⟩

private lemma forest_bound (t : Size n q) (law : PinBound μ)
    (dense : DenseSet (orb (gen B) z) q) (hz : z ∈ bigPart B)
    (pin : Pins D C) (readSet : D ⊆ insert x F)
    (path : ∀ v, C v → BadPath B (back v g) m F x)
    (count : D.card + 2*m ≤ 2000) :
    μ.prob C ≤ costAt n q D.card m := by
  induction m generalizing D F x C with
  | zero =>
    rw [costAt,pow_zero,mul_one]
    exact law pin (by omega)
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

private lemma near_ramp (t : Size n q) (law : PinBound μ)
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
    _ = 3 / (n:ℝ)^3 := by field_simp
    _ ≤ 1/100 := by
      field_simp
      linarith only [t.card,le_self_pow₀ t.large.one.le (by decide : (3:ℕ) ≠ 0)]

end

section
variable {n : ℕ} {S B : Finset (A n)} {g : A n} {r s q : ℝ} {μ : Babai.Law B}

private lemma tape_word13 {Y : Tape n 3} (h : ∀ i, ∃ u ∈ B, u.val = Y i)
    (l : List (Fin 3)) : ∃ u ∈ ball B (l.length:ℝ), u.val = Babai.Alt.Paths.act Y l := by
  induction l with
  | nil => exact ⟨1,one_ball _ _,rfl⟩
  | cons i l ih =>
    obtain ⟨u,hu,eu⟩ := h i
    obtain ⟨v,hv,ev⟩ := ih
    refine ⟨u*v,?_,?_⟩
    · have hb : u ∈ ball B 1 := subset_ball le_rfl hu
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
      exact mem_ball_mul zero_le_one (Nat.cast_nonneg _) hb hv
    · change u.val * v.val = Y i * Babai.Alt.Paths.act Y l
      rw [eu,ev]

private lemma short_three_steps13 (hn : Tall n) (t : Size n q) :
    ∃ L : ℕ, 16*L+4 ≤ Shuffle.ramp n ∧ ((2*L:ℕ):ℝ) ≤ q ∧
      ((2*L:ℕ):ℝ) ≤ pathLength n ∧ (n:ℝ)^10 ≤ 2^L := by
  let l := log (n:ℝ)
  have h : 10000 ≤ l := t.large.L
  let L := ⌈20*l⌉₊
  have a : (L:ℝ) < 20*l+1 := Nat.ceil_lt_add_one (by linarith)
  have v : 16*L+4 ≤ Shuffle.ramp n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    refine le_trans ?_ (Nat.le_ceil (l^(1886/1000:ℝ)))
    have large : 321 ≤ l^(886/1000:ℝ) := by
      rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos hn.plus _),log_rpow hn.plus]
      apply (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 321)).trans
      linarith only [hn.deep]
    rw [show (1886:ℝ)/1000 = 886/1000+1 by norm_num, rpow_add_one hn.plus.ne']
    linarith only [a,h,mul_le_mul_of_nonneg_right large (by linarith : 0 ≤ l)]
  have room := (Later.ramp_le hn).trans (Later.permits_small hn)
  refine ⟨L,v,le_trans (Nat.cast_le.mpr (by omega)) t.levels,?_,?_⟩
  · change ((2*L:ℕ):ℝ) ≤ 50*l
    push_cast
    linarith only [a,h]
  rw [← Real.log_le_log_iff (pow_pos t.large.pos _) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [Nat.le_ceil (20*l),
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) L)]

private lemma short_pair_paths13 (hn : Tall n) (t : Size n q) (law : μ.Mixes (Tuples n (Shuffle.ramp n)) (precision n (Shuffle.ramp n)))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) (X : Tuples n 2) :
    ∃ (w : Fin 3 → A n) (L : ℕ), ((2*L:ℕ):ℝ) ≤ pathLength n ∧ (∀ i, w i ∈ B) ∧
      q^411 ≤ ((common (produce (Babai.Alt.Blocks.colour g) w)).card:ℝ) ∧
      (1-(q^6)⁻¹)*(n:ℝ)^2 < ((Trio.endpoints X L (produce (Babai.Alt.Blocks.colour g) w)).card:ℝ) := by
  obtain ⟨L,le,small,short,length⟩ := short_three_steps13 hn t
  have k := t.large.room ((Later.ramp_le hn).trans (Later.permits_small hn))
  have z := Shuffle.ramp_large hn.toRoom
  have a := wide_common_size t (t.exact_kernel law k (by omega)) lo
  have cmp := three_turn (m:=(2*L+2*L)*2) t (test_law law k) (by omega) g
  have b := t.first_rate small (t.few hi)
  obtain ⟨f,c⟩ := Trio.pair_estimate (X:=X) (L:=L) (three_model t.large.pos g)
    (t.room small) cmp (by omega) (by simp) le_rfl le_rfl b.1
  have d := (mul_le_mul_of_nonneg_left c (sq_nonneg (n:ℝ))).trans (t.second_rate length)
  obtain ⟨Y,hy,hm,he⟩ := Trio.many_endpoints
    (Good:=fun Y => q^411 ≤ ((common Y).card:ℝ))
    (sub_nonneg.mpr (t.small 8)) (mul_nonneg (sub_nonneg.mpr (t.small 6)) (sq_nonneg _))
    (b.2.trans f) (t.margin d a)
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hy
  exact ⟨w,L,short,pool_mem.mp hw,hm,he⟩

private lemma first_ramp (hn : Tall n) (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (Shuffle.ramp n)) (hg : g ∈ ball S s)
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B ⊆ ball S (s+2*r), ∃ (F : Finset (Fin n)) (h : A n) (x y : Fin n),
      fixes B F ∧ q^411 ≤ (F.card:ℝ) ∧ h ∈ B ∧ (fixed h).card = (fixed g).card ∧
        x ≠ y ∧ ∃ E, Hub B E x y q := by
  obtain ⟨k,μ,law⟩ := level
  have := t.large.size
  let X : Tuples n 2 := Fin.castLEEmb (by omega)
  obtain ⟨w,L,small,hw,hf,he⟩ := short_pair_paths13 hn t law lo hi X
  let Y := produce (Babai.Alt.Blocks.colour g) w
  let B := univ.image fun i => back (w i) g
  have xy : X 0 ≠ X 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (X.injective h)
  refine ⟨B,?_,common Y,back (w 0) g,X 0,X 1,?_,hf,mem_image_of_mem _ (mem_univ _),
    back_card _ _,xy,(Trio.endpoints X L Y).map view,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact back_length hr hs (hw i) hg
  · intro v hv x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact common_mem.mp hx i
  · rw [card_map]
    exact he
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
  obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
  have m (i : Fin 3) : ∃ u ∈ B, u.val = Y i :=
    ⟨back (w i) g,mem_image_of_mem _ (mem_univ i),rfl⟩
  obtain ⟨u,hu,e⟩ := tape_word13 m l
  rw [Trio.length_eq hl] at hu
  refine ⟨u,ball_mono small hu,?_⟩
  exact congrArg (fun w : Equiv.Perm (Fin n) => (w (X 0),w (X 1))) e

end

section
variable {n : ℕ} {S B U : Finset (A n)} {g : A n} {r s q : ℝ}
    {F : Finset (Fin n)} {x y : Fin n} {E : Finset (Fin n × Fin n)} {μ : Babai.Law U}

private lemma data_gen (hr : 0 ≤ r) (hg : g ∈ ball B r) : g ∈ gen B := by
  have words (l : List (A n)) (hl : ∀ a ∈ l, a ∈ B ∨ a⁻¹ ∈ B) : l.prod ∈ gen B := by
    induction l with
    | nil => exact (gen B).one_mem
    | cons a l ih =>
      rw [List.prod_cons]
      refine (gen B).mul_mem ?_ (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
      rcases hl a (by simp) with h|h
      · exact Subgroup.subset_closure h
      · exact (gen B).inv_mem_iff.mp (Subgroup.subset_closure h)
  obtain ⟨l,hl,_,rfl⟩ := (mem_ball_iff hr).mp hg
  exact words l hl

private lemma data_dense (t : Size n q) (hub : Hub B E x y q) :
    DenseSet (orb (gen B) x) q := by
  have sub : E ⊆ orb (gen B) (x,y) := by
    intro e he
    obtain ⟨u,hu,d⟩ := hub.2 e he
    exact mem_orb.mpr ⟨⟨u,data_gen (zero_le_one.trans (pathLength_one t.large)) hu⟩,d⟩
  have edge : DenseEdge (gen B) x y q := hub.1.trans_le (Nat.cast_le.mpr (card_le_card sub))
  exact edge.first t

private lemma data_double (t : Size n q) (p : PairReach B x q) : double (gen B) x := by
  intro a ha b hb ne c hc d hd cd
  obtain ⟨u,hu,h,c'⟩ := p a ha b hb ne c hc d hd cd
  have hp := zero_lt_one.trans_le (pathLength_one t.large)
  refine mem_orb.mpr ⟨⟨u,data_gen (by positivity : 0 ≤ 10^15*pathLength n) hu⟩,?_⟩
  change (u.val a,u.val b) = (c,d)
  rw [h,c']

set_option maxHeartbeats 1500000 in
private lemma wide_second_choice13 (hn : Tall n) (t : Size n q)
    (law : μ.Mixes (Tuples n (Shuffle.ramp n)) (precision n (Shuffle.ramp n)))
    (ne : x ≠ y) (hub : Hub B E x y q) (dense : DenseSet (orb (gen B) x) q)
    (hf : q^411 ≤ (F.card:ℝ)) (lo : q^804 ≤ ((fixed g).card:ℝ))
    (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ v ∈ U, PairReach (insert (back v g) B) x q ∧
      q^214 ≤ ((intersect F (fixed g) v).card:ℝ) ∧
      q^802 ≤ ((orb (gen B) x ∩ fixed (back v g)).card:ℝ) := by
  have a := t.large.room ((Later.ramp_le hn).trans (Later.permits_small hn))
  have b := Shuffle.ramp_large hn.toRoom
  have bound : PinBound μ := pin_bound hn t (test_law law a)
  have u := t.exact_kernel law a (by omega)
  have c := crossing_ramp t bound hi hub
  have l := near_ramp (g:=g) t bound dense
  have bad := (μ.prob_or (fun v => ¬ShortCross B E (back v g))
    (fun v => ¬Near B (back v g) x)).trans (add_le_add c l)
  have d := u.enough t (subset_univ _) (subset_univ _) hf lo (by decide : 14 ≤ 214) (by decide)
  have k := u.enough t (subset_univ _) (subset_univ _) (dense.huge t)
    lo (by decide : 14 ≤ 802) (by decide)
  obtain ⟨v,hv,p,z,h⟩ := μ.avoid_three bad d k (by norm_num)
  obtain ⟨pc,pl⟩ := not_or.mp p
  refine ⟨v,hv,pairs13 t ne hub (not_not.mp pc) (not_not.mp pl),not_not.mp z,?_⟩
  rw [show orb (gen B) x ∩ fixed (back v g) = intersect (orb (gen B) x) (fixed g) v by
    ext;rw [mem_inter,back_fixed,mem_intersect]]
  exact not_not.mp h

set_option maxHeartbeats 2500000 in
theorem wide_data13 (hn : Tall n) (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s) (level : Level S r (Shuffle.ramp n))
    (hg : g ∈ ball S s) (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B F h x, WideBase S (s+4*r) q B F h x ∧ PairReach B x q := by
  obtain ⟨B,hb,F,h,x,y,f,a,bh,c,ne,E,hub⟩ := first_ramp hn t hr hs level hg lo hi
  obtain ⟨_,μ,law⟩ := level
  rw [← c] at lo hi
  have d := data_dense t hub
  obtain ⟨v,hv,p,m,i⟩ := wide_second_choice13 hn t law ne hub d a lo hi
  let A' := insert (back v h) B
  have sub : gen B ≤ gen A' := Subgroup.closure_mono (fun _ hx => mem_insert_of_mem hx)
  have more := orbit_mono sub x
  refine ⟨A',intersect F (fixed h) v,back v h,x,⟨?_,?_,m,d.mono more,
    data_double t p,mem_insert_self _ _,
    i.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter more (Subset.refl _)))),?_⟩,p⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|b
    · rw [show s+4*r = s+2*r+2*r by ring]
      exact back_length hr (by positivity) hv (hb bh)
    exact ball_mono (by linarith) (hb b)
  · intro z hz t ht
    rcases mem_insert.mp hz with rfl|b
    · exact mem_fixed.mp (back_fixed.mpr (mem_intersect.mp ht).2)
    exact f z b t (mem_intersect.mp ht).1
  rwa [back_card]

end


end Diameter250.Faster.Independent.RampData
end
