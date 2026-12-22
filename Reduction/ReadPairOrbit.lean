import Reduction.Orbits

/-!
Section 6. Relabelling once gives a pair orbit at least as large as the
square of the point orbit. A second relabelling joins every pair orbit
by testing 500 disjoint pairs. We use the convention back v g = v⁻¹ g v.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Nest Paths Blocks

variable {n : ℕ} {S B U : Finset (A n)} {v : A n} {H K : Subgroup (A n)}
  {F D : Finset (Fin n)} {x y z : Fin n} {r s q : ℝ} {μ : Law U}

private lemma point_major (t : Size n q)
    (big : (1-(q^6)⁻¹)*(n:ℝ) ≤ (D.card:ℝ)) : 4*n ≤ 5*D.card := by
  have a := mul_le_mul_of_nonneg_right (t.tiny (by decide : 0 < 6)) t.large.pos.le
  exact_mod_cast (by linarith only [a,big,t.large.pos] : 4*(n:ℝ) ≤ 5*D.card)

private lemma meets_copy (v : A n) (maj : 4*n ≤ 5*D.card) (hn : 0 < n) :
    ∃ a ∈ D, v.val a ∈ D := by
  by_contra! bad
  have sub : D.image v.val ⊆ Dᶜ := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_compl.mpr (bad a ha)
  have c := card_le_card sub
  rw [card_image_of_injective _ v.val.injective,card_compl,Fintype.card_fin] at c
  omega

/-- One extra point ensures strict growth even when the initial bound was weak. -/
private lemma larger_orbit (t : Size n q) (f : fixes B F)
    (big : (1-(q^6)⁻¹)*(n:ℝ) ≤ ((orb (gen B) x).card:ℝ))
    (hy : y ∈ orb (gen B) x) (hz : z ∈ F) (vz : v.val z ∈ orb (gen B) x) :
    DenseSet (orb (gen (twice B v)) y) q := by
  have maj := point_major t big
  have hn := t.large.size
  have out : z ∉ orb (gen B) x := by
    intro e
    rw [← orb_shift e] at maj
    have sub : orb (gen B) z ⊆ {z} := by
      intro b hb
      obtain ⟨g,rfl⟩ := mem_orb.mp hb
      exact mem_singleton.mpr (f.gen g.property hz)
    have c := card_le_card sub
    rw [card_singleton] at c
    omega
  have sub : orb (gen B) x ⊆ orb (gen (twice B v)) y := by
    rw [← orb_shift hy]
    exact orbit_mono (gen_left B v) y
  obtain ⟨a,ha,va⟩ := meets_copy v maj (by omega)
  rw [← orb_shift va] at vz
  obtain ⟨g,eg⟩ := mem_orb.mp vz
  have zz : z ∈ orb (gen (twice B v)) y := by
    rw [← orb_shift (sub ha)]
    refine mem_orb.mpr ⟨⟨Blocks.back v g.val,gen_right B v _ g.property⟩,?_⟩
    change (Blocks.back v g.val).val a = z
    exact back_at.mpr eg
  exact big.trans_lt (Nat.cast_lt.mpr (card_lt_card ⟨sub,fun h => out (h zz)⟩))

/-- With y fixed by the conjugate, vary the second entry through v⁻¹D.
Translating this row to each a in D gives |D| disjoint rows. -/
theorem square_orbit (f : fixes B F)
    (hy : y ∈ orb (gen B) x) (vy : v.val y ∈ F) :
    (orb (gen B) x).card ^ 2 ≤ (orb (gen (twice B v)) (y,v.val.symm x)).card := by
  let J := gen (twice B v)
  let T := orb (gen B) x
  have move (a : Fin n) (ha : a ∈ T) : ∃ h : J, h • y = a := by
    apply mem_orb.mp
    apply orbit_mono (gen_left B v) y
    rw [orb_shift hy]
    exact ha
  choose! h hh using move
  let encode (p : Fin n × Fin n) := (p.1,h p.1 • v.val.symm p.2)
  have inj : Function.Injective encode := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have ac : a = c := congrArg Prod.fst e
    subst c
    have eq : h a • v.val.symm b = h a • v.val.symm d := congrArg Prod.snd e
    exact Prod.ext rfl (v.val.symm.injective ((h a).val.val.injective eq))
  rw [sq,← card_product]
  refine card_le_card_of_injOn encode ?_ inj.injOn
  rintro ⟨a,b⟩ hmem
  obtain ⟨ha,hb⟩ := mem_product.mp hmem
  obtain ⟨g,eg⟩ := mem_orb.mp hb
  let u : J := ⟨Blocks.back v g.val,gen_right B v _ g.property⟩
  have first : u • y = y := (back_at (v:=v) (g:=g.val) (x:=y) (y:=y)).mpr (f.gen g.property vy)
  have second : u • v.val.symm x = v.val.symm b := by
    change (Blocks.back v g.val).val (v.val.symm x) = v.val.symm b
    rw [back_at,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact eg
  refine mem_orb.mpr ⟨h a*u,?_⟩
  rw [mul_smul]
  change (h a • (u • y),h a • (u • v.val.symm x)) = (a,h a • v.val.symm b)
  rw [first,second,hh a ha]

private lemma sparse_square (t : Size n q)
    (big : (1-(q^6)⁻¹)*(n:ℝ) ≤ (D.card:ℝ))
    (sqsize : D.card ^ 2 ≤ (orb H (x,y)).card) :
    ((orb H (x,y))ᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹ := by
  have hc : (orb H (x,y)).card ≤ n*n := by simpa using card_le_univ (orb H (x,y))
  rw [card_compl,Fintype.card_prod,Fintype.card_fin,Nat.cast_sub hc,Nat.cast_mul]
  have npos := t.large.pos
  have qpos := t.pos
  have le : (n:ℝ)*n-(orb H (x,y)).card ≤ 2*(q^6)⁻¹*n^2 := by
    have a : (D.card:ℝ)^2 ≤ (orb H (x,y)).card := by exact_mod_cast sqsize
    linarith only [a,sq_nonneg ((n:ℝ)-D.card),mul_le_mul_of_nonneg_right big npos.le]
  apply (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans
  field_simp
  linarith only [t.big]

private lemma union_price (t : Size n q) :
    (n:ℝ)^2 * (((q^5)⁻¹)^500 + 2 * precision n (start n)) ≤ 1/100 := by
  have p := t.large.pos
  have hp := t.pos
  have claim : (n:ℝ)^2 * ((q^5)⁻¹)^500 = (q^500)⁻¹ := by
    rw [inv_pow,← pow_mul,← t.total,← pow_mul,
      show 5*500 = 1000*2+500 by decide,pow_add,mul_inv,← mul_assoc,
      mul_inv_cancel₀ (pow_pos hp _).ne',one_mul]
  have eps : precision n (start n) ≤ ((n:ℝ)^3)⁻¹ :=
    inv_anti₀ (pow_pos t.large.pos _) (pow_le_pow_right₀ t.large.one.le
      (by have := t.large.start_low;omega))
  have b : (n:ℝ)^2 * precision n (start n) ≤ (q^1000)⁻¹ := by
    rw [t.total]
    refine (mul_le_mul_of_nonneg_left eps (sq_nonneg _)).trans_eq ?_
    field_simp
  rw [mul_add,claim,mul_left_comm _ 2]
  linarith only [b,t.tiny (by decide : 0 < 500),t.tiny (by decide : 0 < 1000)]

/-- A matching of 500 pairs uses 1000 letter queries. Uniform orbit
marginals allow both endpoints of each new pair to avoid all those used. -/
theorem crossing_500 (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (dense : DenseSet (orb H x) q)
    (sparse : ((orb H (x,y))ᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹) :
    μ.prob (fun v => ¬Cross H (orb H x) (orb H (x,y)) v) ≤ 1/100 := by
  let T := orb H x
  let E := orb H (x,y)
  let Z := (T ×ˢ T).filter fun z => z.1 ≠ z.2
  let R := ((q^5)⁻¹)^500 + 2 * precision n (start n)
  refine (μ.union_bound (r:=R) Z (fun z v => Misses H E z.1 z.2 v.val) ?_ ?_).trans ?_
  · intro v _ b
    unfold Cross at b
    push Not at b
    obtain ⟨a,ha,c,hc,ne,h⟩ := b
    exact ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,ne⟩,h⟩
  · intro z hz
    obtain ⟨ab,ne⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp ab
    obtain ⟨W,C,count,reads,c,u⟩ := missed t dense a b ne sparse 500 (by decide)
    apply (μ.prob_mono (Q:=fun v => C v.val) (fun v _ => c v.val)).trans
    have test := law (count.trans (by have := t.large.start_low;omega)) reads.query
      (fun v => by rw [abs_of_nonneg (bit_pos _)];exact bit_le _)
    have d : μ.prob (fun v => C v.val) - (randomPerm n).prob C ≤ 2*precision n (start n) :=
      (abs_le.mp test).2
    unfold R
    linarith only [d,u]
  have h : Z.card ≤ n*n := by simpa using card_le_univ Z
  have cap : (Z.card:ℝ) ≤ (n:ℝ)^2 := by rw [sq]; exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right cap (by unfold R precision; positivity)).trans (union_price t)

private lemma complete_orbit (h : Cross H (orb H x) (orb H (x,y)) v)
    (t : Size n q) (dense : DenseSet (orb H x) q)
    (sub : H ≤ K) (conj : ∀ g ∈ H, Blocks.back v g ∈ K) : double K x := by
  have m : 2*(orb H x)ᶜ.card < (orb K x).card := by
    rw [card_compl,Fintype.card_fin]
    have a := dense.major t
    have b := card_le_card (orbit_mono sub x)
    have := t.large.size
    omega
  have pair (a) (ha : a ∈ orb K x) (b) (hb : b ∈ orb K x) (ne : a ≠ b) :
      (a,b) ∈ orb K (v.val.symm x,v.val.symm y) := by
    obtain ⟨g,u,w⟩ := avoid_set ha hb m
    have d := h.pair sub conj (notMem_compl.mp u) (notMem_compl.mp w)
      (show g • a ≠ g • b from g.val.val.injective.ne ne)
    rw [← orb_shift d]
    exact mem_orb.mpr ⟨g⁻¹,inv_smul_smul g (a,b)⟩
  intro a ha b hb ne c hc d hd cd
  rw [orb_shift (pair a ha b hb ne)]
  exact pair c hc d hd cd

private lemma choose_first (t : Size n q)
    (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (many : q^910/2 ≤ (F.card:ℝ))
    (big : (1-(q^6)⁻¹)*(n:ℝ) ≤ (D.card:ℝ)) :
    ∃ v ∈ U, q^817 ≤ ((intersect F F v).card:ℝ) ∧
      (∃ y ∈ D, v.val y ∈ F) ∧ ∃ z ∈ F, v.val z ∈ D := by
  have a := t.large.room (le_refl _)
  have b := t.large.start_low
  have u := t.exact_kernel law a (by omega)
  have lf : q^909 ≤ (F.card:ℝ) := by
    linarith only [many,t.step (by decide : 909 < 910),pow_pos t.pos 909]
  have maj : 4*(n:ℝ) ≤ 5*D.card := by exact_mod_cast point_major t big
  have ld : q^999 ≤ (D.card:ℝ) := by
    linarith only [t.total,t.step (by decide : 999 < 1000),maj,pow_pos t.pos 999]
  have i := u.enough t (subset_univ _) (subset_univ _) lf lf (by decide : 14 ≤ 817) (by decide)
  have j := u.enough t (subset_univ _) (subset_univ _) ld lf (by decide : 14 ≤ 14) (by decide)
  have k := u.enough t (subset_univ _) (subset_univ _) lf ld (by decide : 14 ≤ 14) (by decide)
  obtain ⟨v,hv,c,d,e⟩ := μ.avoid_three i j k (by norm_num)
  have get {P Q : Finset (Fin n)} (h : q^14 ≤ ((intersect P Q v).card:ℝ)) :
      ∃ y ∈ P, v.val y ∈ Q := by
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp ((pow_pos t.pos 14).trans_le h))
    exact ⟨y,mem_intersect.mp hy⟩
  exact ⟨v,hv,not_not.mp c,get (not_not.mp d),get (not_not.mp e)⟩

/-- Two choices cost four more opening radii. The common fixed set retains
the powers 817 and 630 of q respectively, starting with q^910 / 2. -/
theorem pair_orbit (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (start n)) (short : B ⊆ ball S s) (f : fixes B F)
    (many : q^910/2 ≤ (F.card:ℝ))
    (big : (1-(q^6)⁻¹)*(n:ℝ) ≤ ((orb (gen B) x).card:ℝ)) :
    ∃ J ⊆ ball S (s+4*r), ∃ (F : Finset (Fin n)) (x : Fin n),
      fixes J F ∧ q^630 ≤ (F.card:ℝ) ∧ DenseSet (orb (gen J) x) q ∧ double (gen J) x := by
  obtain ⟨room,μ,law⟩ := level
  obtain ⟨v,hv,keep,⟨y,hy,vy⟩,⟨z,hz,vz⟩⟩ := choose_first t law many big
  have dense := larger_orbit t f big hy hz vz
  have sparse := sparse_square t big (square_orbit f hy vy)
  have cross := crossing_500 t (test_law law room) dense sparse
  have := t.large.start_low
  have u := t.exact_kernel law room (by omega)
  have count := u.enough t (subset_univ _) (subset_univ _) keep keep (by decide : 14 ≤ 630)
    (by decide)
  obtain ⟨w,hw,good,remain⟩ := μ.avoid_two cross count (by norm_num)
  let C := twice B v
  refine ⟨twice C w,?_,intersect (intersect F F v) (intersect F F v) w,y,
    (f.twice v).twice w,not_not.mp remain,dense.mono (orbit_mono (gen_left C w) y),
    complete_orbit (not_not.mp good) t dense (gen_left C w) (gen_right C w)⟩
  rw [show s+4*r = s+2*r+2*r by ring]
  exact twice_short hr (by positivity) hw (twice_short hr hs hv short)

end Babai.Alt.Reading
end

