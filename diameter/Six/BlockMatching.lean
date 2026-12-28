import Six.BlockFibres

/-!
# The cycle generating function for two perfect matchings

Paper.tex 1640–1664.  Hold the first matching fixed, and remove one
of its edges.  In the second matching either this edge reappears, or
deleting the two endpoints joins their mates.  The mate of the first
endpoint and the smaller matching are independent uniform choices.
-/

namespace Six.BlockMatching

noncomputable section
open Finset Equiv Equiv.Perm Real BlockFibres
variable {X : Type}

abbrev Matching (X : Type) := {g : Perm X // g ^ 2 = 1 ∧ ∀ x, g x ≠ x}

abbrev Rest (a b : X) := {x : X // x ≠ a ∧ x ≠ b}

theorem twice (g : Matching X) (x : X) : g.val (g.val x) = x := by
  rw [← mul_apply, ← sq, g.property.1, one_apply]

def mkMatch (f : X → X) (h : ∀ x, f (f x) = x) (k : ∀ x, f x ≠ x) : Matching X :=
  ⟨⟨f, f, h, h⟩, by rw [sq]; ext x; exact h x, k⟩

variable {a b : X}

theorem rev (g : Matching X) (h : g.val a = b) : g.val b = a :=
  h ▸ twice g a

theorem keeps (g : Matching X) (h : g.val a = b) (x : Rest a b) :
    g.val x ≠ a ∧ g.val x ≠ b :=
  ⟨fun e => x.property.2 (g.val.injective (e.trans (rev g h).symm)),
    fun e => x.property.1 (g.val.injective (e.trans h.symm))⟩

def trim (g : Matching X) (h : g.val a = b) : Matching (Rest a b) :=
  mkMatch (fun x => ⟨g.val x, keeps g h x⟩)
    (fun x => Subtype.ext (twice g x))
    (fun x e => g.property.2 x (congrArg Subtype.val e))

variable [DecidableEq X]

def withEdge (_hab : a ≠ b) (g : Matching (Rest a b)) (x : X) : X :=
  if hx : x ≠ a ∧ x ≠ b then (g.val ⟨x,hx⟩).val else swap a b x

theorem withEdge_rest (hab : a ≠ b) (g : Matching (Rest a b)) (x : Rest a b) :
    withEdge hab g x = (g.val x).val := dite_eq_left x.property

theorem withEdge_left (hab : a ≠ b) (g : Matching (Rest a b)) :
    withEdge hab g a = b := by simp [withEdge]

theorem withEdge_right (hab : a ≠ b) (g : Matching (Rest a b)) :
    withEdge hab g b = a := by simp [withEdge]

def extend (hab : a ≠ b) (g : Matching (Rest a b)) : Matching X := by
  refine mkMatch (withEdge hab g) ?_ ?_
  · intro x
    by_cases ha : x = a
    · rw [ha, withEdge_left, withEdge_right]
    by_cases hb : x = b
    · rw [hb, withEdge_right, withEdge_left]
    let z : Rest a b := ⟨x,ha,hb⟩
    change withEdge hab g (withEdge hab g z.val) = z.val
    rw [withEdge_rest, withEdge_rest, twice]
  · intro x
    by_cases ha : x = a
    · rw [ha, withEdge_left]
      exact hab.symm
    by_cases hb : x = b
    · rw [hb, withEdge_right]
      exact hab
    let z : Rest a b := ⟨x,ha,hb⟩
    exact fun e => g.property.2 z (Subtype.ext ((withEdge_rest hab g z).symm.trans e))

theorem ext_left (hab : a ≠ b) (g : Matching (Rest a b)) :
    (extend hab g).val a = b := withEdge_left hab g

theorem ext_rest (hab : a ≠ b) (g : Matching (Rest a b)) (x : Rest a b) :
    (extend hab g).val x = (g.val x).val := withEdge_rest hab g x

theorem ext_trim (hab : a ≠ b) (g : Matching X) (h : g.val a = b) :
    extend hab (trim g h) = g := by
  apply Subtype.ext
  ext x
  by_cases ha : x = a
  · rw [ha, ext_left, h]
  by_cases hb : x = b
  · rw [hb, rev _ (ext_left hab _), rev _ h]
  exact ext_rest hab (trim g h) ⟨x,ha,hb⟩

theorem trim_ext (hab : a ≠ b) (g : Matching (Rest a b)) :
    trim (extend hab g) (ext_left hab g) = g := by
  apply Subtype.ext
  ext x
  exact ext_rest hab g x

def flip (b p : X) (g : Matching X) : Matching X :=
  mkMatch (fun x => swap b p (g.val (swap b p x)))
    (fun x => by simp only [swap_apply_self, twice])
    (fun x h => g.property.2 (swap b p x) ((swap b p).injective (by simpa using h)))

theorem flip_twice (b p : X) (g : Matching X) : flip b p (flip b p g) = g := by
  apply Subtype.ext
  ext x
  change swap b p (swap b p (g.val (swap b p (swap b p x)))) = g.val x
  simp

theorem flip_left (hab : a ≠ b) (p : {x : X // x ≠ a}) (g : Matching X) :
    (flip b p g).val a = swap b p (g.val a) := by
  change swap b p (g.val (swap b p a)) = _
  rw [swap_apply_of_ne_of_ne hab p.property.symm]

def put (hab : a ≠ b) (p : {x : X // x ≠ a}) (g : Matching (Rest a b)) :=
  flip b p (extend hab g)

theorem mate (hab : a ≠ b) (p : {x : X // x ≠ a}) (g : Matching (Rest a b)) :
    (put hab p g).val a = p.val := by
  rw [put, flip_left hab p, ext_left, swap_apply_left]

def edgeEquiv (hab : a ≠ b) :
    {x : X // x ≠ a} × Matching (Rest a b) ≃ Matching X :=
  Equiv.ofBijective (fun q => put hab q.1 q.2) (by
    constructor
    · rintro ⟨p,g⟩ ⟨q,f⟩ h
      change put hab p g = put hab q f at h
      have hp : p = q := Subtype.ext (by rw [← mate hab p g, h, mate])
      subst q
      have e := congrArg (flip b p) h
      rw [put, put, flip_twice, flip_twice] at e
      have hgf : g = f := by
        apply Subtype.ext
        ext x
        rw [← ext_rest hab g, e, ext_rest]
      rw [hgf]
    · intro g
      let p : {x : X // x ≠ a} := ⟨g.val a, g.property.2 a⟩
      let f := flip b p g
      have hf : f.val a = b := by
        rw [show f = flip b p g from rfl, flip_left hab p]
        exact swap_apply_right b p.val
      refine ⟨⟨p, trim f hf⟩, ?_⟩
      change flip b p (extend hab (trim f hf)) = g
      rw [ext_trim, show f = flip b p g from rfl, flip_twice])



abbrev Orb (g : Perm X) := Quotient (SameCycle.setoid g)
abbrev orbit (g : Perm X) := Quotient.mk (SameCycle.setoid g)

omit [DecidableEq X] in
theorem orbit_step (f : Perm X) (x : X) : orbit f (f x) = orbit f x :=
  Quot.sound (f.sameCycle_apply_self x).symm

theorem orbit_bound [Finite X] (g : Matching X) (h : g.val a = b)
    (hab : a ≠ b) (p : {x : X // x ≠ a}) (q : Matching (Rest a b)) :
    (g.val * (put hab p q).val).numCycles ≤
      ((trim g h).val * q.val).numCycles + (if p.val = b then 2 else 0) := by
  let f := g.val * (put hab p q).val
  let f' := (trim g h).val * q.val
  let tag : Rest a b → Orb f := fun x => orbit f x.val
  have left : f a = g.val p := by
    rw [show f = g.val * (put hab p q).val from rfl, mul_apply, mate]
  have mate' : f p = b := by
    rw [show f = g.val * (put hab p q).val from rfl, mul_apply,
      rev _ (mate hab p q), h]
  have action (x : X) :
      f x = g.val (swap b p ((extend hab q).val (swap b p x))) := rfl
  have step (x : Rest a b) : orbit f (g.val (q.val x).val) = tag x := by
    have hn : (q.val x).val ≠ x.val := fun e => q.property.2 x (Subtype.ext e)
    have hw := orbit_step f x.val
    by_cases hp : x.val = p.val
    · have hw' := orbit_step f b
      rw [show f x.val = b by rw [hp, mate']] at hw
      rw [action, swap_apply_left, ← hp, ext_rest,
        swap_apply_of_ne_of_ne (q.val x).property.2 hn] at hw'
      exact hw'.trans hw
    rw [action, swap_apply_of_ne_of_ne x.property.2 hp, ext_rest] at hw
    by_cases hy : (q.val x).val = p.val
    · rw [hy, swap_apply_right, rev _ h] at hw
      rw [hy, ← left]
      exact (orbit_step f a).trans hw
    rw [swap_apply_of_ne_of_ne (q.val x).property.2 hy] at hw
    exact hw
  have inv (x : Rest a b) : tag (f' x) = tag x := step x
  let lift : Orb f' → Orb f :=
    Quotient.lift tag fun _ _ e => SameCycle.apply_eq_of_invariant e inv
  change f.numCycles ≤ f'.numCycles + _
  rw [numCycles_eq_card_quotient, numCycles_eq_card_quotient]
  by_cases hp : p.val = b
  · rw [ite_eq_left hp, show (2:ℕ) = 1 + 1 from rfl, ← Nat.add_assoc, ← Finite.card_option, ← Finite.card_option]
    apply Nat.card_le_card_of_surjective
      (fun r : Option (Option (Orb f')) => r.elim (orbit f a) (fun s => s.elim (orbit f b) lift))
    rintro ⟨x⟩
    by_cases ha : x = a
    · subst x
      exact ⟨none, rfl⟩
    by_cases hb : x = b
    · subst x
      exact ⟨some none, rfl⟩
    exact ⟨some (some (orbit f' ⟨x,ha,hb⟩)), rfl⟩
  rw [ite_eq_right hp, Nat.add_zero]
  apply Nat.card_le_card_of_surjective lift
  rintro ⟨x⟩
  let z : Rest a b := ⟨p.val,p.property,hp⟩
  by_cases ha : x = a
  · subst x
    refine ⟨orbit f' (trim g h |>.val z), ?_⟩
    change orbit f (g.val p) = orbit f a
    rw [← left, orbit_step]
  by_cases hb : x = b
  · subst x
    refine ⟨orbit f' z, ?_⟩
    change orbit f p = orbit f b
    rw [← mate', orbit_step]
  exact ⟨orbit f' ⟨x,ha,hb⟩, rfl⟩



omit [DecidableEq X] in
theorem card_except [Fintype X] (a : X) [Fintype {x : X // x ≠ a}] :
    Fintype.card {x : X // x ≠ a} = Fintype.card X - 1 := by
  classical
  simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x => x = a)

theorem card_rest [Fintype X] (hab : a ≠ b) :
    Fintype.card (Rest a b) = Fintype.card X - 2 := by
  let y : {x : X // x ≠ a} := ⟨b,hab.symm⟩
  let e : Rest a b ≃ {x : {x : X // x ≠ a} // x ≠ y} :=
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩,fun h => x.property.2 (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.val.val,x.val.property,fun h => x.property (Subtype.ext h)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [Fintype.card_congr e, card_except, card_except, Nat.sub_sub]

theorem prob [Fintype X] {u : ℝ} (hab : a ≠ b) [Nonempty {x : X // x ≠ a}] :
    ((unif {x : X // x ≠ a}).ex fun p => if p.val = b then u else 1) =
      1 + (u-1) / ((Fintype.card X - 1 : ℕ) : ℝ) := by
  let y : {x : X // x ≠ a} := ⟨b,hab.symm⟩
  have aux (p : {x : X // x ≠ a}) : (if p.val = b then u else 1) =
      1 + (u - 1) * (if p = y then 1 else 0) := by
    by_cases hp : p.val = b
    · rw [ite_eq_left hp, ite_eq_left (show p = y from Subtype.ext hp)]
      ring
    rw [ite_eq_right hp, ite_eq_right (show p ≠ y from fun e => hp (congrArg Subtype.val e))]
    ring
  simp_rw [aux]
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, pr_unif_eq, card_except]
  ring

theorem weighted_step [Finite X] (g : Matching X) (h : g.val a = b)
    (hab : a ≠ b) (p : {x : X // x ≠ a}) (q : Matching (Rest a b))
    {u : ℝ} (hu : 1 ≤ u) :
    u ^ (((g.val * (put hab p q).val).numCycles : ℝ) / 2) ≤
      u ^ ((((trim g h).val * q.val).numCycles : ℝ) / 2) * (if p.val = b then u else 1) := by
  have h0 : 0 < u := zero_lt_one.trans_le hu
  have hbound := orbit_bound g h hab p q
  by_cases hp : p.val = b
  · rw [ite_eq_left hp] at hbound ⊢
    have aux : ((g.val * (put hab p q).val).numCycles : ℝ) ≤
        (((trim g h).val * q.val).numCycles : ℝ) + 2 := by exact_mod_cast hbound
    refine le_trans (rpow_le_rpow_of_exponent_le hu
      (show ((g.val * (put hab p q).val).numCycles : ℝ) / 2 ≤
        (((trim g h).val * q.val).numCycles : ℝ) / 2 + 1 by linarith only [aux])) ?_
    rw [rpow_add h0, rpow_one]
  rw [ite_eq_right hp, Nat.add_zero] at hbound
  rw [ite_eq_right hp, mul_one]
  exact rpow_le_rpow_of_exponent_le hu
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbound) (by norm_num))

theorem exists_match {m : ℕ} (he : Even m) : Nonempty (Matching (Fin m)) := by
  obtain ⟨k,h⟩ := he
  let e : Fin m ≃ Bool × Fin k := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, two_mul]
    exact h)
  let f (p : Bool × Fin k) := (!p.1,p.2)
  refine ⟨mkMatch (fun x => e.symm (f (e x))) ?_ ?_⟩
  · intro x
    simp [f]
  · intro x hx
    have e' := congrArg e hx
    rw [apply_symm_apply] at e'
    have hh := congrArg Prod.fst e'
    change (!(e x).1) = (e x).1 at hh
    cases (e x).1 <;> simp_all



private theorem prod_step {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 2 ≤ n) :
    (∏ i ∈ range (n-2), (1 + (u-1) / ((i : ℝ)+1))) *
      (1 + (u-1) / ((n-1 : ℕ) : ℝ)) ≤
        ∏ i ∈ range n, (1 + (u-1) / ((i : ℝ)+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k+2-2=k by omega, show k+2-1=k+1 by omega, prod_range_succ,
    prod_range_succ, Nat.cast_succ]
  have h := sub_nonneg.mpr hu
  apply le_mul_of_one_le_right
  · apply mul_nonneg
    · exact prod_nonneg (fun _ _ => by positivity)
    · positivity
  exact le_add_of_nonneg_right (by positivity)

/-- The estimate holds with the first matching fixed on any finite alphabet. -/
theorem uniform {u : ℝ} (hu : 1 ≤ u) (n : ℕ) :
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty (Matching Y)],
      Fintype.card Y = n → ∀ g : Matching Y,
      ((unif (Matching Y)).ex fun f => u ^ (((g.val * f.val).numCycles : ℝ) / 2)) ≤
        ∏ i ∈ range n, (1 + (u-1) / ((i : ℝ)+1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y _ _ _ hn g
    by_cases hz : n = 0
    · rw [hz, range_zero, prod_empty]
      apply Law.ex_le_const
      intro f
      have e := numCycles_le_card (g.val * f.val)
      rw [Nat.card_eq_fintype_card, hn, hz] at e
      rw [Nat.eq_zero_of_le_zero e, Nat.cast_zero, zero_div, Real.rpow_zero]
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (hn.symm ▸ (Nat.pos_of_ne_zero hz) : 0 < Fintype.card Y)
    let b := g.val a
    have hab : a ≠ b := (g.property.2 a).symm
    have h : g.val a = b := rfl
    have hn2 : 2 ≤ n := hn ▸ (Fintype.one_lt_card_iff_nontrivial.mpr ⟨a,b,hab⟩)
    let _ : Nonempty {x : Y // x ≠ a} := ⟨⟨b,hab.symm⟩⟩
    let _ : Nonempty (Matching (Rest a b)) := ⟨trim g h⟩
    let C := ((unif (Matching (Rest a b))).ex fun f =>
      u ^ ((((trim g h).val * f.val).numCycles : ℝ) / 2))
    have hC : C ≤ ∏ i ∈ range (n-2), (1 + (u-1) / ((i : ℝ)+1)) :=
      ih (n-2) (by omega) (by rw [card_rest hab, hn]) (trim g h)
    rw [← ex_unif_equiv (edgeEquiv hab), ex_unif_pair]
    calc
      _ ≤ ((unif {x : Y // x ≠ a}).ex fun p => C * (if p.val = b then u else 1)) := by
        apply Law.ex_mono
        intro p
        unfold C
        rw [← Law.ex_mul_const]
        exact Law.ex_mono _ (fun f => weighted_step g h hab p f hu)
      _ = C * (1 + (u-1) / ((n-1 : ℕ) : ℝ)) := by
        rw [Law.ex_const_mul, prob hab, hn]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hC
        (by have := sub_nonneg.mpr hu; positivity)).trans (prod_step hu hn2)

theorem matching (h : ℕ) (he : Even h) : Generating (pairs h) := by
  intro u hu
  let _ := exists_match he
  rw [pairs, matchLaw, unif_cond_eq_law, GroupDiameter.ex_mul, ex_law]
  apply Law.ex_le_const
  intro g
  rw [ex_law]
  exact uniform hu h (Fintype.card_fin h) g

end
end Six.BlockMatching
