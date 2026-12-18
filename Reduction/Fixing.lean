import Reduction.Nested

noncomputable section -- Babai.Relabel
/-! Invariance and transitivity used in comparisons with the uniform
symmetric group on all labels. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n k d a b : ℕ} {B : Finset (A n)} {μ : Law B}
  {U V : Finset (Fin n)} {ε L t x : ℝ}

namespace Nest
open Cube
variable {F : Finset (Fin n) → Sym n → ℝ}

lemma rename_mul (v w : Sym n) (D : Finset (Fin n)) :
    rename (v*w) D = rename v (rename w D) := by
  rw [rename,rename,rename,map_map]
  rfl

@[simp] lemma rename_inv (v : Sym n) (D : Finset (Fin n)) : rename v⁻¹ (rename v D) = D :=
  (onSets v).symm_apply_apply D

@[simp] lemma rename_apply_inv (v : Sym n) (D : Finset (Fin n)) : rename v (rename v⁻¹ D) = D :=
  (onSets v).apply_symm_apply D

lemma rename_to (h : U.card = V.card) : ∃ v : Sym n, rename v U = V := by
  let e := equivOfCardEq h
  let v := Equiv.extendSubtype (p:=fun i => i ∈ U) (q:=fun i => i ∈ V) e
  refine ⟨v,eq_of_subset_of_card_le ?_ (by rw [renamed_card,h])⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  change v i ∈ V
  unfold v
  rw [Equiv.extendSubtype_apply_of_mem e i hi]
  exact (e ⟨i,hi⟩).2

lemma layer_ready (h : a ≤ n) : (layer (Fin n) a).Nonempty :=
  powersetCard_nonempty.mpr (by rwa [card_univ,Fintype.card_fin])

lemma above_ready (h : U.card ≤ b) (h' : b ≤ n) : (above b U).Nonempty := by
  rw [← card_pos,above_size _ h,Fintype.card_fin]
  exact Nat.choose_pos (Nat.sub_le_sub_right h' _)

lemma perm_right (v : Sym n) (f : Sym n → ℝ) :
    (randomPerm n).mean (fun u => f (u*v)) = (randomPerm n).mean f :=
  Law.reindex_uniform _ (Equiv.mulRight v) (fun _ _ => mem_univ _)
    (Equiv.mulRight v).injective.injOn _

lemma perm_left (v : Sym n) (f : Sym n → ℝ) :
    (randomPerm n).mean (fun u => f (v*u)) = (randomPerm n).mean f :=
  Law.reindex_uniform _ (Equiv.mulLeft v) (fun _ _ => mem_univ _)
    (Equiv.mulLeft v).injective.injOn _

lemma rename_mean (D : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    (randomPerm n).mean (fun v => f (rename v D)) = avg (layer (Fin n) D.card) f := by
  have h := layer_ready (show D.card ≤ n by simpa using card_le_univ D)
  let w := Law.uniform h
  have a (E : Finset (Fin n)) (hE : E ∈ layer (Fin n) D.card) :
      (randomPerm n).mean (fun v => f (rename v E)) =
      (randomPerm n).mean (fun v => f (rename v D)) := by
    obtain ⟨u,rfl⟩ := rename_to (layer_mem.mp hE).symm
    simp_rw [← rename_mul]
    exact perm_right u (fun v => f (rename v D))
  have c (v : Sym n) (_ : v ∈ univ) :
      w.mean (fun E => f (rename v E)) = w.mean f :=
    Law.reindex_uniform h (onSets v)
      (fun _ hk => layer_mem.mpr ((renamed_card v _).trans (layer_mem.mp hk)))
      (onSets v).injective.injOn f
  exact (w.const _).symm.trans ((w.congr (fun E hE => (a E hE).symm)).trans
    ((w.swap (randomPerm n) (fun E v => f (rename v E))).trans
      (((randomPerm n).congr c).trans ((randomPerm n).const _))))

end Nest
end Babai.Alt
end

noncomputable section -- Babai.Changes
/-! Pointwise stabiliser changes, and the cost of a single replacement
under a shared uniform relabelling. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z : Tuples n t}

def Changes (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :=
  ∀ x ∉ P, ∀ y ∉ P, ∃ g ∈ ball S r, g.val x = y ∧ ∀ i ∈ P, g.val i = i

def Ordinary (S : Finset (A n)) (r : ℝ) (a : ℕ) (ε : ℝ) :=
  Cube.avg (Cube.layer (Fin n) a) (fun P => bit (¬Changes S r P)) ≤ ε

def Joins (S : Finset (A n)) (r : ℝ) (x y : Tuples n t) :=
  ∃ g ∈ ball S r, g • x = y

lemma Joins.refl (S : Finset (A n)) (r : ℝ) (x : Tuples n t) : Joins S r x x :=
  ⟨1,one_ball _ _,one_smul (A n) x⟩

lemma Joins.symm (h : Joins S r x y) : Joins S r y x := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g⁻¹,mem_ball_inv hg,inv_smul_smul g _⟩

lemma Joins.trans (h : Joins S r x y) (a : Joins S s y z) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Joins S (r+s) x z := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := a
  rw [add_comm]
  exact ⟨u*g,mem_ball_mul hs hr hu hg,mul_smul _ _ _⟩

lemma Joins.mono (h : Joins S r x y) (hr : r ≤ s) : Joins S s x y := by
  obtain ⟨g,hg,a⟩ := h
  exact ⟨g,ball_mono hr hg,a⟩

namespace Repair

def failure (S : Finset (A n)) (r : ℝ) (x y : Tuples n t) :=
  (randomPerm n).prob (fun v => ¬Joins S r (v • x) (v • y))

lemma triangle (S : Finset (A n)) (hr : 0 ≤ r) (hs : 0 ≤ s) (x y z : Tuples n t) :
    failure S (r+s) x z ≤ failure S r x y + failure S s y z := by
  apply Law.split_le
  intro v _ e
  by_contra! a
  exact e (a.1.trans a.2 hr hs)

lemma adjacent (h : Ordinary S W (t-1) ε) (j : Fin t)
    (e : ∀ i, i ≠ j → x i = y i) : failure S W x y ≤ ε := by
  let D := (univ.erase j).map x
  have c : D.card = t-1 := by simp [D]
  rw [Ordinary,← c,← rename_mean] at h
  refine le_trans ((randomPerm n).prob_mono (Q:=fun v => ¬ Changes S W (rename v D)) ?_) h
  intro v _ hn hg
  have a : x j ∉ D := by
    intro ha
    obtain ⟨i,hi,he⟩ := mem_map.mp ha
    exact (mem_erase.mp hi).1 (x.injective he)
  have b : y j ∉ D := by
    intro hb
    obtain ⟨i,hi,he⟩ := mem_map.mp hb
    have ne := (mem_erase.mp hi).1
    exact ne (y.injective ((e i ne).symm.trans he))
  obtain ⟨w,hw,q,f⟩ := hg (v (x j)) (mt (renamed_mem v D _).mp a)
    (v (y j)) (mt (renamed_mem v D _).mp b)
  refine hn ⟨w,hw,Function.Embedding.ext fun i => ?_⟩
  change w.val (v (x i)) = v (y i)
  by_cases hi : i = j
  · subst i;exact q
  rw [← e i hi]
  exact f _ ((renamed_mem v D _).mpr (mem_map.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,rfl⟩))

end Repair
end Babai.Alt
end

noncomputable section -- Babai.OneAtTime
/-! Changing coordinates through a disjoint intermediate tuple. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z : Tuples n t}

namespace Repair

def Apart (x y : Tuples n t) := ∀ i j, x i ≠ y j

def splice (h : Apart x y) (D : Finset (Fin t)) : Tuples n t where
  toFun i := if i ∈ D then y i else x i
  inj' := by
    intro i j h'
    dsimp only at h'
    split_ifs at h' with hi hj hj
    · exact y.injective h'
    · exact (h j i h'.symm).elim
    · exact (h i j h').elim
    exact x.injective h'

lemma travel (h : Ordinary S W (t-1) ε) (hw : 0 ≤ W) (a : Apart x y) :
    failure S (t*W) x y ≤ t*ε := by
  have m (D : Finset (Fin t)) : failure S (D.card*W) x (splice a D) ≤ D.card*ε := by
    induction D using Finset.induction_on with
    | empty =>
      have q : splice a ∅ = x := Function.Embedding.ext fun i => by simp [splice]
      rw [q,card_empty,Nat.cast_zero,zero_mul,zero_mul]
      exact (randomPerm n).cap _ _ (fun _ _ => (bit_no (not_not.mpr (Joins.refl _ _ _))).le)
    | @insert i D hi ih =>
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,add_mul,one_mul,one_mul]
      refine (triangle _ (by positivity) hw _ (splice a D) _).trans
        (add_le_add ih (adjacent h i ?_))
      intro j hj
      simp [splice,hj]
      rfl
  have a' : splice a univ = y := Function.Embedding.ext fun i => by simp [splice]
  simpa only [a',card_univ,Fintype.card_fin] using m univ

lemma bridge (ht : 3*t ≤ n) (x y : Tuples n t) :
    ∃ z : Tuples n t, Apart x z ∧ Apart z y := by
  let C := (univ.map x ∪ univ.map y)ᶜ
  have h : Fintype.card (Fin t) ≤ Fintype.card C := by
    have u := card_union_le (univ.map x) (univ.map y)
    simp only [card_map,card_univ,Fintype.card_fin] at u
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨z.trans (Function.Embedding.subtype _),?_,?_⟩
  · intro i j h'
    exact (mem_compl.mp (z j).2) (mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,h'⟩))
  intro i j h'
  exact (mem_compl.mp (z i).2) (mem_union_right _ (mem_map.mpr ⟨j,mem_univ _,h'.symm⟩))

lemma uniform_failure (h : Ordinary S W (t-1) ε) (hw : 0 ≤ W) (ht : 3*t ≤ n)
    (x y : Tuples n t) : failure S (2*t*W) x y ≤ 2*t*ε := by
  obtain ⟨z,ha,hb⟩ := bridge ht x y
  rw [show 2*t*W = t*W+t*W by ring,show 2*t*ε = t*ε+t*ε by ring]
  exact (triangle _ (by positivity) (by positivity) x z y).trans
    (add_le_add (travel h hw ha) (travel h hw hb))

end Repair
end Babai.Alt
end

noncomputable section -- Babai.DenseCentre
/-! A dense ball about one tuple contains the complete extension of
a suitable partial tuple at each step. -/

open Real Finset
namespace Babai.Law
variable {T : Type*} {D : Finset T} (μ : Law D) {e : ℝ}

lemma choose_le {f : T → ℝ} (h : μ.mean f ≤ e) : ∃ x ∈ D, f x ≤ e := by
  obtain ⟨x,hx,m⟩ := exists_min_image D f μ.nonempty
  exact ⟨x,hx,(μ.lower _ _ m).trans h⟩

lemma occurs {P : T → Prop} (h : 0 < μ.prob P) : ∃ x ∈ D, P x := by
  by_contra! a
  exact h.not_ge (μ.cap _ _ fun x hx => (bit_no (a x hx)).le)

lemma avoid {P : T → Prop} (h : μ.prob P < 1) : ∃ x ∈ D, ¬P x :=
  μ.occurs (by rw [μ.complement];linarith)

end Babai.Law

open Real Finset Vtlean.NonVN
noncomputable section
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z : Tuples n t}

namespace Repair

lemma centre (h : Ordinary S W (t-1) ε) (hw : 0 ≤ W) (ht : 3*t ≤ n)
    (x : Tuples n t) :
    ∃ z : Tuples n t,
      (randomPerm n).prob (fun v => ¬Joins S (2*t*W) z (v • x)) ≤ 2*t*ε := by
  let f (u v : Sym n) := bit (¬Joins S (2*t*W) (v • x) ((v*u) • x))
  let ν := randomPerm n
  have e : ν.mean (fun u => ν.mean (f u)) ≤ 2*t*ε := by
    apply ν.cap
    intro u _
    simp only [f,mul_smul]
    exact uniform_failure h hw ht x (u • x)
  rw [ν.swap ν f] at e
  obtain ⟨v,_,hv⟩ := ν.choose_le e
  exact ⟨v • x,(perm_left v (fun w => bit (¬Joins S (2*t*W) (v • x) (w • x)))).symm.le.trans hv⟩

def Dense (S : Finset (A n)) (r : ℝ) (z x : Tuples n t) :=
  n * (randomPerm n).prob (fun v => ¬Joins S r z (v • x)) < 1

lemma rotation (h : Dense S r z x) (i : Fin t) :
    ∃ v : Sym n, ∀ y : Fin n, Joins S r z ((v * Equiv.swap (x i) y) • x) := by
  let Q (y : Fin n) (v : Sym n) := ¬Joins S r z ((v * Equiv.swap (x i) y) • x)
  let ν := randomPerm n
  have u (y : Fin n) (_ : y ∈ univ) : ν.prob (Q y) ≤ ν.prob (fun v => ¬Joins S r z (v • x)) :=
    (perm_right (Equiv.swap (x i) y) (fun v => bit (¬Joins S r z (v • x)))).le
  have p := ν.union_bound univ Q (P:=fun v => ∃ y, Q y v)
    (fun _ _ e => e.elim (fun y hy => ⟨y,mem_univ _,hy⟩)) u
  rw [card_univ,Fintype.card_fin] at p
  obtain ⟨v,_,e⟩ := ν.avoid (p.trans_lt h)
  exact ⟨v,fun y => by_contra (fun a => e ⟨y,a⟩)⟩

end Repair
end Babai.Alt
end
end

noncomputable section -- Babai.Repair
/-! From typical pointwise changes at just level t−1 to the whole
ordered tuple graph at level t. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z : Tuples n t}

namespace Repair

lemma place (h : Dense S r z x) (hr : 0 ≤ r) (y : Tuples n t) (D : Finset (Fin t)) :
    ∃ w ∈ ball S (D.card*(r+r)), ∃ u : Tuples n t, Joins S r z u ∧
      ∀ i ∈ D, w.val (y i) = u i := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,one_ball _ _,z,Joins.refl _ _ _,by simp⟩
  | @insert i D hi ih =>
    obtain ⟨w,hw,u,hu,e⟩ := ih
    obtain ⟨v,c⟩ := rotation h i
    have hv : Joins S r z (v • x) := by
      have p := c (x i)
      rw [Equiv.swap_self] at p
      exact p
    obtain ⟨g,hg,q⟩ := hu.symm.trans hv hr hr
    let a := v.symm ((g*w).val (y i))
    refine ⟨g*w,?_,_,c a,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact mem_ball_mul (by positivity) (by positivity) hg hw
    intro j hj
    change (g*w).val (y j) = v (Equiv.swap (x i) a (x j))
    rcases mem_insert.mp hj with rfl|h'
    · rw [Equiv.swap_apply_left]
      exact (v.apply_symm_apply _).symm
    have ne : j ≠ i := fun hji => hi (hji ▸ h')
    have eq : (g*w).val (y j) = v (x j) := by
      change g.val (w.val (y j)) = _
      rw [e j h']
      exact DFunLike.congr_fun q j
    have out : x j ≠ a := by
      intro hj'
      apply ne
      apply y.injective
      apply (g*w).val.injective
      rw [eq,hj']
      exact v.apply_symm_apply _
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => ne (x.injective e)) out,eq]

lemma connect (h : Dense S r z x) (hr : 0 ≤ r) (y : Tuples n t) :
    Joins S (t*(r+r)+r) y z := by
  obtain ⟨w,hw,u,hu,e⟩ := place h hr y univ
  rw [card_univ,Fintype.card_fin] at hw
  have a : Joins S (t*(r+r)) y u := ⟨w,hw,Function.Embedding.ext fun i => e i (mem_univ _)⟩
  exact a.trans hu.symm (by positivity) hr

end Repair

open Repair

theorem repair (h : Ordinary S W (t-1) ε) (hw : 0 ≤ W) (ht : 3*t ≤ n) (tp : 1 ≤ t)
    (e : (n:ℝ)*(2*t*ε) < 1) :
    Reaches (ball S (12*(t:ℝ)^2*W)) (Tuples n t) := by
  intro x g
  obtain ⟨z,hz⟩ := Repair.centre h hw ht x
  have c : Dense S (2*t*W) z x := (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n)).trans_lt e
  have q := connect c (by positivity) x
  refine (q.trans (connect c (by positivity) (g • x)).symm (by positivity)
    (by positivity)).mono ?_
  have b := Nat.one_le_cast (α:=ℝ) |>.mpr tp
  linarith only [mul_le_mul_of_nonneg_right (le_self_pow₀ b (by decide : (2:ℕ) ≠ 0)) hw]

end Babai.Alt
end

noncomputable section -- Babai.Cycles
/-! From one element of support three to a diameter bound. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

lemma cycle_form (hw : (moved w).card = 3) :
    ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ w.val = swap x y * swap y z := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (moved w).card by omega)
  have ht := card_support_eq_three_iff.mp hw
  have hn := ht.nodup_iff_mem_support.mpr hx
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at hn
  exact ⟨x,_,_,hn.1.1,hn.1.2,hn.2,ht.eq_swap_mul_swap_iff_mem_support.mpr hx⟩

lemma all_cycles (hn : 5 ≤ n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (hc : (moved w).card = 3)
    (hv : (moved v).card = 3) : v ∈ ball S (r+2*(n:ℝ)^3) := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := cycle_form hc
  obtain ⟨x,y,z,hxy,hxz,hyz,he'⟩ := cycle_form hv
  obtain ⟨u,hu,ha,hb,hc'⟩ := map_triple hS hn hab hac hbc hxy hxz hyz
  have h : v = u*w*u⁻¹ := by
    apply Subtype.ext
    change v.val = u.val*w.val*u.val⁻¹
    rw [he,he',←mul_assoc,mul_swap_eq_swap_mul u.val,ha,hb,
      mul_assoc (swap x y),mul_swap_eq_swap_mul u.val,hb,hc']
    group
  rw [h]
  exact conjugate_length hr (by positivity) hw hu

/-- One three-cycle removes at least one moved point and introduces none. -/
lemma peel_cycle (hw : w ≠ 1) :
    ∃ a : A n, (moved a).card = 3 ∧ (moved (a⁻¹*w)).card < (moved w).card := by
  obtain ⟨x,hx⟩ := exists_moved hw
  let y := w.val x
  have hxy : x ≠ y := (mem_support.mp hx).symm
  have hy : y ∈ moved w := apply_mem_support.mpr hx
  have hm : 1 < ((moved w).erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    have := nontrivial_support hw
    omega
  obtain ⟨z,hz,hzy⟩ := Finset.exists_mem_ne hm y
  obtain ⟨hzx,hz⟩ := Finset.mem_erase.mp hz
  let a : A n := ⟨swap x y * swap y z,mul_mem_alternatingGroup_of_isSwap
    ⟨x,y,hxy,rfl⟩ ⟨y,z,hzy.symm,rfl⟩⟩
  have hs : moved a = {x,y,z} := support_swap_mul_swap (by simp [hxy,hzx.symm,hzy.symm])
  have ha : a.val x = y := by
    change (swap x y * swap y z) x = y
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne hxy hzx.symm,swap_apply_left]
  refine ⟨a,by rw [hs]; simp [hxy,hzx.symm,hzy.symm],Finset.card_lt_card ⟨?_,?_⟩⟩
  · have hm : moved a ⊆ moved w := by
      rw [hs]
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact hx
      · exact hy
      · exact hz
    have hsub : moved (a⁻¹*w) ⊆ moved a ∪ moved w := by
      have ht := support_mul_le (a.val⁻¹) w.val
      rw [support_inv,Finset.sup_eq_union] at ht
      exact ht
    exact hsub.trans (Finset.union_subset hm (Finset.Subset.refl _))
  · intro h
    have hm := mem_support.mp (h hx)
    apply hm
    change a.val.symm (w.val x) = x
    exact a.val.symm_apply_eq.mpr ha.symm

lemma product_of_cycles (hr : 0 ≤ r) (hc : ∀ a : A n, (moved a).card = 3 → a ∈ ball S r)
    (v : A n) : v ∈ ball S ((moved v).card * r) := by
  induction v using WellFounded.induction (measure (fun v : A n => (moved v).card)).wf with
  | h v ih =>
    by_cases hv : v = 1
    · rw [hv]; exact one_ball _ _
    obtain ⟨a,ha,hs⟩ := peel_cycle hv
    have hsm : ((moved (a⁻¹*v)).card:ℝ)+1 ≤ (moved v).card := by exact_mod_cast hs
    have hle : r + (moved (a⁻¹*v)).card * r ≤ (moved v).card * r := by
      linarith only [mul_le_mul_of_nonneg_right hsm hr]
    have hmem := ball_mono hle (mem_ball_mul hr (by positivity) (hc _ ha) (ih (a⁻¹*v) hs))
    simpa using hmem

theorem diameter_of_cycle (hn : 5 ≤ n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (hc : (moved w).card = 3) :
    diam S ≤ n*(r+2*(n:ℝ)^3) := by
  let := simple hn
  apply (Vtlean.FiniteSimple.diam_le_iff hS (by positivity)).mpr
  intro v
  have h := product_of_cycles (by positivity : 0 ≤ r+2*(n:ℝ)^3)
    (fun _ h => all_cycles hn hS hr hw hc h) v
  exact ball_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_bound v))
    (by positivity)) h

end Babai.Alt
end

noncomputable section -- Babai.Overlap
/-! The cost of matching two prescribed images and keeping a small intersection. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

def extra (T U : Finset (Fin n)) (x y z : Fin n) :=
  ∑ a ∈ T, ∑ b ∈ U, event₃ x y a x z b

lemma extra_nonneg (T U : Finset (Fin n)) (u : A n) :
    0 ≤ extra T U x y z u := by
  simp only [extra,Finset.sum_apply]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  unfold event₃
  split <;> norm_num

lemma extra_hits (T U : Finset (Fin n)) (hx : u.val x = x) (hy : u.val y = z) :
    extra T U x y z u = (T.filter (fun t => u.val t ∈ U)).card := by
  simp only [extra,Finset.sum_apply,event₃,hx,hy,true_and,Finset.sum_ite_eq,
    Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

lemma extra_bound {T U : Finset (Fin n)} {B : Finset (A n)} {μ : Law B}
    (h : μ.Mixes (Tuples n 3) (1/100)) (hxy : x ≠ y) (hxz : x ≠ z)
    (hT : ∀ t ∈ T, x ≠ t ∧ y ≠ t) (hU : ∀ t ∈ U, x ≠ t ∧ z ≠ t) :
    μ.mean (extra T U x y z) ≤
      T.card * (U.card * ((1+1/100) * (n.descFactorial 3:ℝ)⁻¹)) := by
  unfold extra
  rw [map_sum]
  let c := (1+1/100) * (n.descFactorial 3:ℝ)⁻¹
  apply le_trans (b:=∑ _a ∈ T, ∑ _b ∈ U, c)
  · refine Finset.sum_le_sum fun a ha => ?_
    rw [map_sum]
    exact Finset.sum_le_sum fun b hb =>
      triple_upper h hxy (hT _ ha).1 (hT _ ha).2 hxz (hU _ hb).1 (hU _ hb).2
  · simp [c]

lemma match_pair {F : Finset (Fin n)} (hn : 10000 ≤ n) (hm : 4 ≤ F.card)
    (hs : 4*F.card ≤ n) (hl : Level S r 3)
    (hx : x ∈ F) (hz : z ∉ F) (hxy : x ≠ y) :
    ∃ u ∈ ball S r, u.val x = x ∧ u.val y = z ∧
      extra ((F.erase x).erase y) (F.erase x) x y z u < 3/10*F.card-1 := by
  let U := F.erase x
  let T := U.erase y
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hT : ∀ t ∈ T, x ≠ t ∧ y ≠ t := by
    intro t ht
    have h := Finset.mem_erase.mp ht
    exact ⟨(Finset.mem_erase.mp h.2).1.symm,h.1.symm⟩
  have hU : ∀ t ∈ U, x ≠ t ∧ z ≠ t := by
    intro t ht
    have h := Finset.mem_erase.mp ht
    exact ⟨h.1.symm,fun e => hz (e.symm ▸ h.2)⟩
  obtain ⟨hk,μ,hμ⟩ := hl
  have h3 := hμ.weaken (precision_small (by omega) (by decide))
  have h2 := marginal h3 hk (by decide : 2 ≤ 3)
  have hp := pair_lower h2 hxy hxz
  have hu := extra_bound h3 hxy hxz hT hU
  have htu : (U.card:ℝ) ≤ F.card := Nat.cast_le.mpr
    (Finset.card_le_card (Finset.erase_subset _ _))
  have htt : (T.card:ℝ) ≤ F.card :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) htu
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (4:ℝ) ≤ F.card := by exact_mod_cast hm
  have hs' : 4*(F.card:ℝ) ≤ n := by exact_mod_cast hs
  have hc : (0:ℝ) < n.descFactorial 2 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have he : (n.descFactorial 3:ℝ) = ((n:ℝ)-2)*n.descFactorial 2 := by
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
  have hlt : μ.mean (extra T U x y z) < (3/10*F.card-1)*μ.mean (event₂ x y x z) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hp (by linarith))
    apply lt_of_le_of_lt hu
    rw [he]
    have hpos : 0 < (n:ℝ)-2 := by linarith
    exact lt_of_le_of_lt (mul_le_mul htt (mul_le_mul_of_nonneg_right htu (by positivity))
      (by positivity) (by positivity)) (count_margin hn' hm' hs' hc)
  by_contra! bad
  apply hlt.not_ge
  rw [←smul_eq_mul,←map_smul]
  apply μ.mono
  intro g hg
  rw [Pi.smul_apply,smul_eq_mul,event₂]
  split
  · rename_i h
    rw [mul_one]
    exact bad g hg h.1 h.2
  · rw [mul_zero]
    exact extra_nonneg _ _ _

lemma overlap_count {F : Finset (Fin n)} (hz : z ∉ F)
    (hx : u.val x = x) (hy : u.val y = z) :
    ((F ∩ F.map u.val.toEmbedding).card:ℝ) ≤
      1 + extra ((F.erase x).erase y) (F.erase x) x y z u := by
  let T := (F.erase x).erase y
  let U := F.erase x
  let V := T.filter (fun t => u.val t ∈ U)
  have hsub : F ∩ F.map u.val.toEmbedding ⊆ insert x (V.map u.val.toEmbedding) := by
    intro a ha
    obtain ⟨ha,ha'⟩ := Finset.mem_inter.mp ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp ha'
    by_cases h : t = x
    · exact Finset.mem_insert.mpr (.inl (by subst t; exact hx))
    have hne : t ≠ y := by
      intro e
      subst t
      exact hz (hy ▸ (show u.val y ∈ F from ha))
    apply Finset.mem_insert.mpr
    right
    refine Finset.mem_map.mpr ⟨t,?_,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,Finset.mem_erase.mpr ⟨h,ht⟩⟩,
      Finset.mem_erase.mpr ⟨fun he => h (u.val.injective (he.trans hx.symm)),ha⟩⟩
  rw [extra_hits _ _ hx hy,add_comm]
  have h := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_map] at h
  exact_mod_cast h

/-- A short relabelling makes a noncommuting conjugate with small overlap. -/
theorem small_overlap (hn : 10000 ≤ n) (hm : 4 ≤ (moved w).card)
    (hs : 4*(moved w).card ≤ n) (hl : Level S r 3) :
    ∃ u ∈ ball S r, w*(u*w*u⁻¹) ≠ u*w*u⁻¹*w ∧
      10*(moved w ∩ moved (u*w*u⁻¹)).card < 3*(moved w).card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (moved w).card by omega)
  obtain ⟨z,hz⟩ : ∃ z, z ∉ moved w := by
    by_contra! h
    have hu := Finset.card_le_card (show Finset.univ ⊆ moved w from fun z _ => h z)
    rw [Finset.card_univ,Fintype.card_fin] at hu
    omega
  obtain ⟨u,hu,hx',hy',he⟩ := match_pair hn hm hs hl hx hz (mem_support.mp hx).symm
  refine ⟨u,hu,noncommuting_conjugate hx hz hx' hy',?_⟩
  rw [moved_conj]
  have hcount := overlap_count hz hx' hy'
  have hlt : 10*((moved w ∩ (moved w).map u.val.toEmbedding).card:ℝ) <
      3*((moved w).card:ℝ) := by linarith only [hcount,he]
  exact_mod_cast hlt

end Babai.Alt
end

noncomputable section -- Babai.Small
/-! Small support implies polynomial diameter at explicit cost.

This uses just a level-three law. The potential m^16 (r+2s) pays for the
fourfold word growth and the conjugators when m drops by a factor 9/10.
-/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

lemma smaller_word (hn : 10000 ≤ n) (hm : 4 ≤ (moved w).card)
    (hs : 4*(moved w).card ≤ n) (hl : Level S s 3)
    (hr : 0 ≤ r) (hs0 : 0 ≤ s) (hw : w ∈ ball S r) :
    ∃ v ∈ ball S (4*(r+s)), v ≠ 1 ∧ 10*(moved v).card < 9*(moved w).card := by
  obtain ⟨u,hu,hne,hcount⟩ := small_overlap hn hm hs hl
  let a := u*w*u⁻¹
  have ha := conjugate_length hr hs0 hw hu
  have hsw := switch_length hr (by positivity : 0 ≤ r+2*s) hw ha
  rw [show 2*r+2*(r+2*s) = 4*(r+s) by ring] at hsw
  refine ⟨switch w a,hsw,switch_nontrivial hne,?_⟩
  linarith only [switch_support w a,hcount]

lemma support_cost {m m' : ℕ} (hm : 10*m' < 9*m) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (m':ℝ)^16*(4*(r+s)+2*s) ≤ (m:ℝ)^16*(r+2*s) := by
  have hm' : 10*(m':ℝ) < 9*(m:ℝ) := by exact_mod_cast hm
  have hp : (m':ℝ) ≤ (9/10:ℝ)*m := by linarith
  have h16 : 4*(m':ℝ)^16 ≤ (m:ℝ)^16 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m') hp 16
    rw [mul_pow] at h
    linarith only [h, show (0:ℝ) ≤ (m:ℝ)^16 by positivity]
  calc
    _ ≤ (m':ℝ)^16*(4*(r+2*s)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4*(m':ℝ)^16*(r+2*s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h16 (by positivity)

theorem cycle_of_small (hn : 10000 ≤ n) (hl : Level S s 3) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1) (hsmall : 4*(moved w).card ≤ n) :
    ∃ v ∈ ball S ((moved w).card ^ 16 * (r+2*s)), (moved v).card = 3 := by
  induction w using WellFounded.induction (measure (fun v : A n => (moved v).card)).wf
      generalizing r with
  | h w ih =>
    rcases (nontrivial_support hne).eq_or_lt with he|hm
    · refine ⟨w,ball_mono ?_ hw,he.symm⟩
      rw [←he]
      push_cast
      linarith
    obtain ⟨u,hu,hu',hc⟩ := smaller_word hn hm hsmall hl hr hs hw
    have hlt : (moved u).card < (moved w).card := by omega
    obtain ⟨v,hv,hc'⟩ := ih u hlt (by positivity) hu hu' (by omega)
    exact ⟨v,ball_mono (support_cost hc hr hs) hv,hc'⟩

lemma small_cost (hn : 5 ≤ n) (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ n) :
    n*((m:ℝ)^16*(r+2*(n:ℝ)^14)+2*(n:ℝ)^3) ≤ (n:ℝ)^32*r := by
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have h14 := one_le_pow₀ (n:=14) h1
  have h30 := pow_le_pow_right₀ h1 (by decide : 3 ≤ (30:ℕ))
  have hmul : r+2*(n:ℝ)^14 ≤ 3*(n:ℝ)^14*r := by
    nlinarith [mul_le_mul_of_nonneg_right h14 (by linarith : 0 ≤ r),
      mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (n:ℝ)^14)]
  have hu := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr hm) 16) hmul
    (by positivity) (by positivity)
  have hv : (n:ℝ)^3 ≤ (n:ℝ)^30*r :=
    h30.trans (le_mul_of_one_le_right (by positivity) hr)
  have hl : (m:ℝ)^16*(r+2*(n:ℝ)^14)+2*(n:ℝ)^3 ≤ 5*(n:ℝ)^30*r := by
    linarith only [hu,hv]
  apply le_trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n))
  linarith only [mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ (n:ℝ)^31*r)]

/-- No classification, random choice of generators or lower weight bound. -/
theorem small_support (hn : 10000 ≤ n)
    (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (hw : w ∈ ball S r) (hne : w ≠ 1) (hsmall : 4*(moved w).card ≤ n) :
    diam S ≤ (n:ℝ)^32*r := by
  have hl : Level S ((n:ℝ)^14) 3 := fixed_level hS (by omega : 3+2 ≤ n)
  have hn' : 5 ≤ n := by omega
  obtain ⟨v,hv,h3⟩ := cycle_of_small hn hl (by positivity) (by linarith) hw hne hsmall
  exact (diameter_of_cycle hn' hS (by positivity) hv h3).trans (small_cost hn' hr (support_bound w))

end Babai.Alt
end

noncomputable section -- Babai.Fixer
/-! Families of nontrivial pointwise fixers obtained from volume. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

lemma nontrivial_fixer (hn : 0 < n) (hr : 0 ≤ R) (hP : P.card = u)
    (he : u*log (n:ℝ) < volume S R) :
    ∃ g ∈ ball S (2*R), g ≠ 1 ∧ ∀ x ∈ P, g.val x = x := by
  let f (a : A n) := fun x : ↥P => a.val x
  have c : (univ : Finset (↥P → Fin n)).card < (ball S R).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hP]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_pow,← Real.log_lt_log_iff (by positivity) (Vtlean.NonVN.card_pos S R),
      Real.log_pow]
    exact he
  obtain ⟨a,ha,b,hb,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to c
    (f:=f) (fun _ _ => mem_univ _)
  refine ⟨a⁻¹*b,by rw [two_mul];exact mem_ball_mul hr hr (mem_ball_inv ha) hb,
    fun p => ne (inv_mul_eq_one.mp p),?_⟩
  intro x hx
  change a.val.symm (b.val x) = x
  rw [show b.val x = a.val x from (congrFun e ⟨x,hx⟩).symm,a.val.symm_apply_apply]

structure Fixers (S : Finset (A n)) (R : ℝ) (u : ℕ) (h : Finset (Fin n) → A n) : Prop where
  radius : ∀ P, P.card = u → h P ∈ ball S R
  fixes : ∀ P, P.card = u → ∀ x ∈ P, (h P).val x = x
  many : ∀ P, P.card = u → n < 4*(moved (h P)).card

lemma fixers (hn : 10000 ≤ n) (hr : 1 ≤ R) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (he : u*log (n:ℝ) < volume S R) (hD : ¬diam S ≤ (n:ℝ)^32*(2*R)) :
    ∃ h, Fixers S (2*R) u h := by
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*R) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by omega) (by linarith) e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        hD (small_support hn hS (by linarith) hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

end Babai.Alt
end

noncomputable section -- Babai.ConjModel
/-! Symmetry under conjugation on the unused labels. The random
object may be represented by any finite law and a permutation readout. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

def SymmetricOff {T : Type*} {D : Finset T} (P : Finset (Fin n)) (ν : Law D) (Y : T → Sym n) :=
  ∀ v : Sym n, (∀ i ∈ P, v i = i) → ∀ f : Sym n → ℝ,
    ν.mean (fun x => f (v * Y x * v⁻¹)) = ν.mean (fun x => f (Y x))

namespace Arrows

def readout (h : Finset (Fin n) → A n) (D : Finset (Fin n)) (v : Sym n) : Sym n :=
  v⁻¹ * (h (rename v D)).val * v

lemma readout_apply {D : Finset (Fin n)} {v : Sym n} :
    readout h D v x = y ↔ (h (rename v D)).val (v x) = v y :=
  v.symm_apply_eq

lemma readout_fixes (e : Fixers S R u h) (a : P.card = u) (v : Sym n)
    (hx : x ∈ P) : readout h P v x = x :=
  readout_apply.mpr (e.fixes _ ((renamed_card v _).trans a) _ ((renamed_mem v P x).mpr hx))

lemma readout_moves (e : Fixers S R u h) (a : P.card = u) (v : Sym n) :
    n < 4*(readout h P v).support.card := by
  have p := Equiv.Perm.support_conj (τ:=(h (rename v P)).val) (σ:=v⁻¹)
  rw [inv_inv] at p
  rw [readout,p,card_map]
  exact e.many _ ((renamed_card v _).trans a)

lemma readout_word (e : Fixers S R u h) (a : P.card = u) (hr : 0 ≤ r) (hR : 0 ≤ R)
    {v : A n} (hv : v ∈ ball S r) :
    ∃ w ∈ ball S (R+2*r), w.val = readout h P v.val := by
  have c := conjugate_length hR hr (e.radius _ ((renamed_card v.val _).trans a))
    (mem_ball_inv hv)
  rw [inv_inv] at c
  exact ⟨_,c,rfl⟩

lemma invariant (a : (above u P).Nonempty) (h : Finset (Fin n) → A n) :
    SymmetricOff P ((Law.uniform a).independent (randomPerm n))
      (fun p => readout h p.1 p.2) := by
  intro v hv f
  let F (D : Finset (Fin n)) (w : Sym n) := f (readout h D w)
  let ν := randomPerm n
  have p (D : Finset (Fin n)) (e : D ∈ above u P) : onSets v D ∈ above u P := by
    obtain ⟨hc,hs⟩ := above_mem.mp e
    refine above_mem.mpr ⟨(renamed_card v _).trans hc,fun i hi => ?_⟩
    change i ∈ rename v D
    exact (hv i hi) ▸ (renamed_mem v D i).mpr (hs hi)
  have c := Law.reindex_uniform a (onSets v) p (onSets v).injective.injOn
    (fun D => ν.mean (F D))
  refine Eq.trans ?_ c
  apply (Law.uniform a).congr
  intro D _
  refine Eq.trans ?_ (perm_right v⁻¹ (F (onSets v D)))
  apply ν.congr
  intro w _
  change f (v * readout h D w * v⁻¹) = f (readout h (rename v D) (w * v⁻¹))
  rw [readout,readout,rename_mul,rename_inv,mul_inv_rev,inv_inv]
  simp only [mul_assoc]

end Arrows
end Babai.Alt
end

noncomputable section -- Babai.Unused
/-! Uniform arrow probabilities outside the prescribed labels. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

lemma move2 (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (hz : z ∉ P) (hw : w ∉ P) (hne' : z ≠ w) :
    ∃ v : Sym n, (∀ i ∈ P, v i = i) ∧ v x = z ∧ v y = w := by
  let v := Equiv.swap x z
  have fix (i) (hi : i ∈ P) : v i = i :=
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction) (by rintro rfl;contradiction)
  have e : v x = z := Equiv.swap_apply_left x z
  have a : v y ∉ P := fun h => hy (v.injective ((fix (v y) h).symm) ▸ h)
  have b : z ≠ v y := by rw [← e];exact fun p => hne (v.injective p)
  refine ⟨Equiv.swap (v y) w * v,fun i hi => ?_,?_,Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (v y) w (v i) = i
    rw [fix i hi]
    exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction)
      (by rintro rfl;contradiction)
  change Equiv.swap (v y) w (v x) = z
  rw [e]
  exact Equiv.swap_apply_of_ne_of_ne b hne'

variable {T : Type*} {D : Finset T} {ν : Law D} {Y : T → Sym n}

lemma SymmetricOff.arrows (c : SymmetricOff P ν Y) (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (hz : z ∉ P) (hw : w ∉ P) (hne' : z ≠ w) :
    ν.prob (fun i => Y i x = y) = ν.prob (fun i => Y i z = w) := by
  obtain ⟨v,hv,rfl,rfl⟩ := move2 hx hy hne hz hw hne'
  refine Eq.trans ?_ (c v hv (fun g => bit (g (v x) = v y)))
  apply ν.prob_congr
  intro i _
  simp

lemma moved_sum (v : Sym n) :
    ∑ i, ∑ j, bit (i ≠ j ∧ v i = j) = (v.support.card:ℝ) := by
  rw [show v.support = univ.filter (fun i => v i ≠ i) by ext;simp,← bit_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (v i)]
  · simp [ne_comm]
  · intro j _ h
    exact bit_no fun p => h p.2.symm
  simp

lemma SymmetricOff.mass (c : SymmetricOff P ν Y) (hx : x ∉ P) (hy : y ∉ P) (hne : x ≠ y)
    (fix : ∀ i ∈ D, ∀ a ∈ P, Y i a = a) (moves : ∀ i ∈ D, n < 4*(Y i).support.card) :
    1 ≤ 4*n * ν.prob (fun i => Y i x = y) := by
  have b (z w : Fin n) :
      ν.prob (fun i => z ≠ w ∧ Y i z = w) ≤ ν.prob (fun i => Y i x = y) := by
    by_cases a : ∃ i ∈ D, z ≠ w ∧ Y i z = w
    · obtain ⟨i,hi,p,q⟩ := a
      have hz : z ∉ P := fun h => p ((fix i hi z h).symm.trans q)
      have hw : w ∉ P := fun h => p ((Y i).injective (q.trans (fix i hi w h).symm))
      exact (ν.prob_mono fun _ _ e => e.2).trans_eq (c.arrows hz hw p hx hy hne)
    exact ν.prob_mono (fun i hi e => (a ⟨i,hi,e⟩).elim)
  have l : (n:ℝ)/4 ≤ ν.mean (fun i => ((Y i).support.card:ℝ)) := by
    apply ν.lower
    intro i hi
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
    exact_mod_cast (moves i hi).le
  simp_rw [← moved_sum,ν.linear_sum] at l
  have u := l.trans (sum_le_sum fun z _ => sum_le_sum fun w _ => b z w)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast Fin.pos x)
  linarith only [u]

end Babai.Alt
end

noncomputable section -- Babai.Missing
/-! A missing arrow forces a large error in the comparison of nested
averages, even when the tuple law has many weights equal to zero. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

def Missing (S : Finset (A n)) (W : ℝ) (x y : Fin n) (P : Finset (Fin n)) :=
  x ∉ P ∧ y ∉ P ∧ x ≠ y ∧ ¬∃ g ∈ ball S W, g.val x = y ∧ ∀ i ∈ P, g.val i = i

lemma missing (p : ¬Changes S W P) : ∃ x y, Missing S W x y P := by
  unfold Changes at p
  push Not at p
  obtain ⟨x,a,y,b,h⟩ := p
  have c : ¬∃ g ∈ ball S W, g.val x = y ∧ ∀ i ∈ P, g.val i = i := by
    rintro ⟨g,hg,e,f⟩
    obtain ⟨i,hi,ne⟩ := h g hg e
    exact ne (f i hi)
  exact ⟨x,y,a,b,fun e => c ⟨1,one_ball _ _,e,fun i _ => rfl⟩,c⟩

lemma ordinary_of_missing (ht : t ≤ n)
    (e : ∀ x y, Cube.avg (layer (Fin n) t) (fun P => bit (Missing S W x y P)) ≤ ε) :
    Ordinary S W t ((n:ℝ)^2*ε) := by
  let ν := Law.uniform (layer_ready ht)
  have c := ν.union_bound univ (fun p : Fin n × Fin n => Missing S W p.1 p.2)
    (P:=fun P => ¬Changes S W P)
    (fun _ _ h => by obtain ⟨x,y,a⟩ := missing h;exact ⟨(x,y),mem_univ _,a⟩)
    (fun p _ => e p.1 p.2)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at c
  exact c

namespace Arrows

def test (h : Finset (Fin n) → A n) (x y : Fin n) (D : Finset (Fin n)) (v : Sym n) :=
  bit ((h D).val (v x) = v y)

lemma test_queries (D : Finset (Fin n)) : Queries {x,y} (test h x y D) := by
  intro v w e
  rw [test,test,e x (by simp),e y (by simp)]

lemma test_size (D : Finset (Fin n)) (v : Sym n) : |test h x y D v| ≤ n := by
  rw [test,abs_of_nonneg (bit_pos _)]
  exact (bit_le _).trans (by exact_mod_cast Fin.pos x)

lemma missing_cost {μ : Law (ball S r)} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (e : Fixers S R u h) (a : (above u P).Nonempty) (m : Missing S (R+2*r) x y P) :
    1 ≤ 4*n * |Cube.avg (above u P) (discrepancy μ (test h x y))| := by
  obtain ⟨hx,hy,hne,hm⟩ := m
  have b := (invariant a h).mass hx hy hne (fun p hp i hi => by
      obtain ⟨hc,hs⟩ := above_mem.mp (mem_product.mp hp).1
      exact readout_fixes e hc p.2 (hs hi))
    (fun p hp => readout_moves e (above_mem.mp (mem_product.mp hp).1).1 p.2)
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (neg_le_abs _)
  let ν := Law.uniform a
  suffices -ν.mean (discrepancy μ (test h x y)) =
      (ν.independent (randomPerm n)).prob (fun p => readout h p.1 p.2 x = y) from this.ge
  rw [neg_eq_iff_eq_neg]
  change ν.mean _ = -(ν.mean _)
  rw [← map_neg]
  apply ν.congr
  intro D hD
  obtain ⟨hc,hs⟩ := above_mem.mp hD
  have g : μ.mean (fun v => test h x y (rename v.val D) v.val) = 0 := by
    refine Eq.trans ?_ (μ.const 0)
    apply μ.congr
    intro v hv
    obtain ⟨w,hw,hw'⟩ := readout_word e hc hr hR hv
    exact bit_no fun p => hm ⟨w,hw,by rw [hw'];exact readout_apply.mpr p,fun i hi => by
      rw [hw'];exact readout_fixes e hc v.val (hs hi)⟩
  rw [discrepancy,g,zero_sub]
  apply congrArg Neg.neg
  apply (randomPerm n).congr
  intro v _
  exact congrArg bit (propext readout_apply.symm)

end Arrows
end Babai.Alt
end

noncomputable section -- Babai.NestRate
/-! Explicit rate after conditioning. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

lemma Nest.rate_bound {m : ℕ} (hn : 1 ≤ n) (hk : m+5+d ≤ 10*k)
    (ratio : ((t:ℝ)/u)^d ≤ ((n:ℝ)^(2*(m+5)))⁻¹) :
    rate n k t u d ≤ 2*((n:ℝ)^m)⁻¹ := by
  have h : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have a : (n:ℝ)^d * precision n k ≤ ((n:ℝ)^(m+5))⁻¹ := by
    rw [precision,←div_eq_mul_inv,div_le_iff₀ (by positivity),←div_eq_inv_mul,
      le_div_iff₀ (by positivity),mul_comm,←pow_add]
    exact pow_le_pow_right₀ h hk
  have b : (√((t:ℝ)/u))^d ≤ ((n:ℝ)^(m+5))⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_right_comm,Real.sq_sqrt (by positivity),inv_pow,← pow_mul,mul_comm (m+5)]
    exact ratio
  calc
    _ ≤ (n:ℝ)^5 * (((n:ℝ)^(m+5))⁻¹ + ((n:ℝ)^(m+5))⁻¹) := by
      unfold rate
      exact mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity)
    _ = _ := by rw [pow_add];field_simp;ring

namespace Arrows

lemma usual (hr : 0 ≤ r) (hR : 0 ≤ R) (e : Fixers S R u h) (l : Level S r k)
    (a : Range n k i u d) (small : d ≤ k-1) :
    Ordinary S (R+2*r) i ((n:ℝ)^2*(4*n*rate n k i u d)) := by
  obtain ⟨_,μ,hμ⟩ := l
  have b := layer_ready (a.ab.trans a.bn).le
  let ν := Law.uniform b
  apply ordinary_of_missing (a.ab.trans a.bn).le
  intro x y
  have c := larger a hμ (U:={x,y}) (F:=test h x y)
    (by have := card_insert_le x {y};rw [card_singleton] at this;omega)
    test_queries test_size
  let f (P : Finset (Fin n)) := |Cube.avg (above u P) (discrepancy μ (test h x y))|
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c (by positivity))
  change ν.prob _ ≤ 4*n*ν.mean f
  rw [← ν.scale]
  apply ν.mono
  intro P hP
  by_cases m : Missing S (R+2*r) x y P
  · rw [bit_yes m]
    exact missing_cost hr hR e
      (above_ready ((layer_mem.mp hP).le.trans a.ab.le) a.bn.le) m
  rw [bit_no m]
  unfold f
  positivity

end Arrows
end Babai.Alt
end

noncomputable section -- Babai.VolumeStep
/-! Volume and a lower tuple law imply transport. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical Nest Cube
variable {n k d t i j u : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)} {μ : Law B}

lemma average_tiny (hn : 10000 ≤ n) (ht : t ≤ n)
    (h : ε ≤ 2*((n:ℝ)^20)⁻¹) :
    (n:ℝ)*(2*t*((n:ℝ)^2*(4*n*ε))) < 1 := by
  have a : (10000:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)*(2*n*((n:ℝ)^2*(4*n*(2*((n:ℝ)^20)⁻¹)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))
        (by positivity)) ?_
      gcongr
    _ < 1 := by
      have c := a.trans (le_self_pow₀ (by linarith : (1:ℝ) ≤ n) (by decide : (15:ℕ) ≠ 0))
      field_simp
      linarith only [c]

theorem volume_step (hn : 10000 ≤ n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hR : 1 ≤ R) (hr : 0 ≤ r) (l : Level S r k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S R) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    diam S ≤ (n:ℝ)^32*(2*R) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*r))) (Tuples n t) := by
  by_cases c : diam S ≤ (n:ℝ)^32*(2*R)
  · exact .inl c
  obtain ⟨h,e⟩ := fixers hn hR hS he c
  have a : Range n k (t-1) u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
  have b := Arrows.usual hr (by linarith) e l a le_rfl
  refine .inr (repair b (by positivity) small (by omega) (average_tiny hn (by omega) ?_))
  refine Nest.rate_bound (by omega) (by omega) (le_trans ?_ ratio)
  gcongr
  omega

end Babai.Alt
end

noncomputable section -- Babai.LocalMix
/-! A local mixing cost controlled by the entropy of the larger ball. -/

open Real Vtlean.NonVN
namespace Babai
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {S B C : Finset G} {d r s D : ℝ}

variable [Fintype G] {H : ℝ}

theorem local_contract (hH : 0 ≤ H) (hd : 0 < d)
    (h : volume S ((2*H+2)*d) ≤ H) :
    ∃ r, 0 ≤ r ∧ r ≤ (2*H+2)*d ∧ ∃ μ : Law (ball S r),
      ∀ {X : Type v} [MulAction G X], Reaches (ball S d) X →
       ∀ (f : X → ℝ) {D : ℝ}, Osc G f D →
       Osc G (fun x => μ.mean (fun g => f (g • x))) (D/2) := by
  let t := log ((2*H+2)*d)
  have ht : exp t = (2*H+2)*d := Real.exp_log (by positivity)
  have hcount : countStep H*(2*(d/2)) ≤ exp t := by
    rw [ht,show 2*(d/2)=d by ring]
    exact mul_le_mul_of_nonneg_right (countStep_le hH) hd.le
  rw [← ht] at h
  obtain ⟨u,hu,hr,hsize⟩ := small_doubling h (by linarith : 0 < d/2)
    hcount
  rw [show 2*(d/2)=d by ring] at hsize hr hcount
  have hB : (ball S (u+d)).Nonempty := ⟨1,one_ball _ _⟩
  refine ⟨u+d,add_nonneg hu hd.le,(hr.trans hcount).trans_eq ht,Law.uniform hB,?_⟩
  intro X _ hreach f D h
  exact Law.contract hB (ball_mono (le_add_of_nonneg_right hd.le)) hsize
    (fun _ hc _ hg => mem_ball_mul hu hd.le hc hg) hreach f h

theorem local_osc (hH : 0 ≤ H) (hd : 0 < d) (h : volume S ((2*H+2)*d) ≤ H) (m : ℕ) :
    ∃ μ : Law (ball S (m*((2*H+2)*d))), ∀ {X : Type v} [MulAction G X],
     Reaches (ball S d) X → ∀ (f : X → ℝ) {D : ℝ}, Osc G f D →
      Osc G (μ.act f) ((2:ℝ)⁻¹^m * D) := by
  induction m with
  | zero =>
    refine ⟨Law.point (one_ball _ _),?_⟩
    intro X _ _ f D h
    have he : (Law.point (one_ball S (((0:ℕ):ℝ)*((2*H+2)*d)))).act f = f := by
      funext x; exact congrArg f (one_smul G x)
    rw [he,pow_zero,one_mul]
    exact h
  | succ m ih =>
    obtain ⟨r,hr,hr',ν,hν⟩ := local_contract.{u,v} hH hd h
    obtain ⟨μ,hμ⟩ := ih
    have hprod : ∀ a ∈ ball S (m*((2*H+2)*d)), ∀ b ∈ ball S r,
        a*b ∈ ball S (((m+1:ℕ):ℝ)*((2*H+2)*d)) := by
      intro a ha b hb
      refine ball_mono ?_ (mem_ball_mul (by positivity) hr ha hb)
      rw [Nat.cast_succ,add_mul (m:ℝ) 1,one_mul]
      exact add_le_add le_rfl hr'
    refine ⟨μ.product ν hprod,?_⟩
    intro X _ hreach f D h
    rw [Law.product_act]
    rw [show (2:ℝ)⁻¹^(m+1)*D = ((2:ℝ)⁻¹^m*D)/2 by ring]
    exact hν hreach (μ.act f) (hμ hreach f h)

theorem local_mix [Fintype X] [MulAction.IsPretransitive G X] (hH : 0 ≤ H)
    (hd : 0 < d) (hc : volume S ((2*H+2)*d) ≤ H)
    (h : Reaches (ball S d) X) (m : ℕ) :
    ∃ μ : Law (ball S (m*((2*H+2)*d))), μ.Mixes X ((2:ℝ)⁻¹^m * Fintype.card X) := by
  obtain ⟨μ,hμ⟩ := local_osc.{u,v} hH hd hc m
  refine ⟨μ,?_⟩
  intro f hf x
  have := (⟨x⟩ : Nonempty X)
  have hc : (Fintype.card X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ho : Osc G f (Fintype.card X * unif f) := by
    intro y g
    rw [unif,←mul_assoc,mul_inv_cancel₀ hc,one_mul]
    exact (sub_le_self _ (hf _)).trans (Finset.single_le_sum
      (fun z _ => hf z) (Finset.mem_univ (g • y)))
  have ht := μ.close_orbit (hμ h f ho) x
  rw [unif_orbit,← mul_assoc ((2:ℝ)⁻¹^m)] at ht
  exact ht

end Babai
end
