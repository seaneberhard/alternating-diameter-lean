import Reduction.Compression

noncomputable section -- Babai.MiddleFixed
/-! Polynomial word cost for reaching the desired interval of fixed counts. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

lemma shrink_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 6*b ≤ 5*a) (hs : 0 ≤ s) :
    b^8*(4*s) ≤ a^8*s := by
  have e := pow_le_pow_left₀ hb (by linarith only [h] : b ≤ 5/6*a) 8
  rw [mul_pow] at e
  linarith only [mul_le_mul_of_nonneg_right e hs,mul_nonneg (pow_nonneg ha 8) hs]

lemma drive (t : Size n q) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) {μ : Law (ball S r)} (u : Kernel μ univ q)
    {s : ℝ} (g : A n) (hg : g ∈ ball S s) (hs : r ≤ s) (hne : g ≠ 1)
    (lo : q^970 ≤ ((fixed g).card:ℝ)) (credit : ((fixed g).card:ℝ)^8*s ≤ (n:ℝ)^8*r) :
    diam S ≤ (n:ℝ)^40*r ∨ ∃ h ∈ ball S ((n:ℝ)^8*r),
      q^970 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  have hp := t.pos
  have s0 : 0 ≤ s := by linarith
  have fp : 1 ≤ ((fixed g).card:ℝ) := (one_le_pow₀ t.one).trans lo
  have sc := (le_mul_of_one_le_left s0 (one_le_pow₀ (n:=8) fp)).trans credit
  by_cases hi : 4*(moved g).card ≤ n
  · left
    apply (small_support t.large.size hS (hr.trans hs) hg hne hi).trans
    exact (mul_le_mul_of_nonneg_left sc (by positivity : 0 ≤ (n:ℝ)^32)).trans_eq (by ring)
  by_cases done : ((fixed g).card:ℝ) ≤ q^990
  · exact Or.inr ⟨g,ball_mono sc hg,lo,done⟩
  obtain ⟨v,hv,a,b⟩ := falls t u (le_of_not_ge done) (lt_of_not_ge hi)
  have drop : (fixed (lowerWord g v)).card < (fixed g).card :=
    Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [b,fp])
  have nn : lowerWord g v ≠ 1 := by
    intro e
    rw [e,show fixed (1 : A n) = univ by ext;simp,card_univ,Fintype.card_fin] at drop
    have := fixed_count g
    omega
  have m : lowerWord g v ∈ ball S (4*s) :=
    ball_mono (by linarith : s+(s+2*r) ≤ 4*s) (mem_ball_mul s0
      (by linarith) (mem_ball_inv hg) (back_length (by linarith) s0 hv hg))
  exact drive t hS hr u _ m (by linarith) nn a
    ((shrink_cost (by positivity) (by positivity) b s0).trans credit)
termination_by (fixed g).card

theorem middle_fixed (t : Size n q) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Separated S r) :
    diam S ≤ (n:ℝ)^40*r ∨ ∃ h ∈ ball S ((n:ℝ)^8*r),
      q^970 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  obtain ⟨k,μ,h⟩ := level
  unfold Separated at bad
  push Not at bad
  obtain ⟨g,hg,ne,lo⟩ := bad
  rw [t.cap] at lo
  have := t.large.start_low
  refine drive t hS hr (t.exact_kernel h k (by omega)) _ hg le_rfl ne
    ((pow_le_pow_right₀ t.one (by decide)).trans lo) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (by have := fixed_count g;omega)) _) (by linarith)

end Babai.Alt.Blocks
end

noncomputable section -- Babai.Orbits
/-! Finite orbits and the image of a point under a uniform element. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

section Orbit
variable {G T : Type*} [Group G] [Fintype G] [MulAction G T] [DecidableEq T] {a b c : T}

def orb (G : Type*) [Group G] [Fintype G] [MulAction G T] (a : T) : Finset T :=
  univ.image (fun g : G => g • a)

lemma mem_orb : b ∈ orb G a ↔ ∃ g : G, g • a = b := by simp [orb]

@[simp] lemma in_orb (g : G) (a : T) : g • a ∈ orb G a := mem_orb.mpr ⟨g,rfl⟩
@[simp] lemma orb_self (G : Type*) [Group G] [Fintype G] [MulAction G T] (a : T) :
    a ∈ orb G a := mem_orb.mpr ⟨1,one_smul G a⟩

lemma orb_shift (e : b ∈ orb G a) : orb G b = orb G a := by
  obtain ⟨g,rfl⟩ := mem_orb.mp e
  ext z
  rw [mem_orb,mem_orb]
  exact ⟨fun ⟨h,d⟩ => ⟨h*g,by rwa [mul_smul]⟩,
    fun ⟨h,d⟩ => ⟨h*g⁻¹,by rwa [mul_smul,inv_smul_smul]⟩⟩

lemma same_orb (e : c ∈ orb G a) (f : c ∈ orb G b) : orb G a = orb G b :=
  (orb_shift e).symm.trans (orb_shift f)

lemma orb_pos (G : Type*) [Group G] [Fintype G] [MulAction G T] (a : T) :
    0 < ((orb G a).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨a,orb_self _ _⟩)

abbrev random (G : Type*) [Group G] [Fintype G] := Law.uniform (univ_nonempty (α:=G))

lemma orb_atom (h : b ∈ orb G a) :
    (random G).prob (fun g => g • a = b) = ((orb G a).card:ℝ)⁻¹ := by
  let p (z : T) := (random G).prob (fun g => g • a = z)
  have e (z) (hz : z ∈ orb G a) : p z = p b := by
    rw [← orb_shift h] at hz
    obtain ⟨v,rfl⟩ := mem_orb.mp hz
    refine Eq.trans ?_ (Law.reindex_uniform univ_nonempty (Equiv.mulLeft v⁻¹)
      (fun _ _ => mem_univ _) (Equiv.mulLeft v⁻¹).injective.injOn (fun g => bit (g • a = b)))
    apply Law.congr
    intro g _
    change bit (g • a = v • b) = bit ((v⁻¹*g) • a = b)
    rw [mul_smul,inv_smul_eq_iff]
  have d : ∑ z ∈ orb G a, p z = 1 := by
    unfold p
    rw [← Law.mean_count (random G) _ (fun z g => g • a = z)]
    refine Eq.trans ?_ ((random G).const _)
    apply Law.congr
    intro g _
    rw [filter_eq]
    simp
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul] at d
  exact eq_inv_of_mul_eq_one_right d

lemma orb_cap (G : Type*) [Group G] [Fintype G] [MulAction G T] (a : T) (F : Finset T) :
    (random G).prob (fun g => g • a ∈ F) ≤ F.card*((orb G a).card:ℝ)⁻¹ := by
  apply (random G).union_bound F (fun b g => g • a = b) (fun g _ e => ⟨_,e,rfl⟩)
  intro b _
  by_cases e : b ∈ orb G a
  · exact (orb_atom e).le
  rw [Law.zero_prob _ (fun g _ d => e (mem_orb.mpr ⟨g,d⟩))]
  positivity

end Orbit

lemma orbit_mono (le : H ≤ K) (x : Fin n) : orb H x ⊆ orb K x := by
  intro y hy
  obtain ⟨g,rfl⟩ := mem_orb.mp hy
  exact mem_orb.mpr ⟨⟨g.val,le g.property⟩,rfl⟩

lemma avoid_set (hx : x ∈ orb H z) (hy : y ∈ orb H z)
    (small : 2*D.card < (orb H z).card) :
    ∃ g : H, g • x ∉ D ∧ g • y ∉ D := by
  have a := orb_cap H x D
  have b := orb_cap H y D
  rw [orb_shift hx] at a
  rw [orb_shift hy] at b
  obtain ⟨g,_,h⟩ := (random H).avoid_two a b (by
    have l : 2*(D.card:ℝ) < (orb H z).card := by exact_mod_cast small
    have p := orb_pos H z
    field_simp
    linarith)
  exact ⟨g,h⟩

end Babai.Alt.Blocks
end

noncomputable section -- Babai.LargeOrb
/-! A single orbit on pairs of density at least 1−q⁻⁶. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

abbrev gen (T : Finset (A n)) := Subgroup.closure (T : Set (A n))

def fixes (B : Finset (A n)) (F : Finset (Fin n)) : Prop :=
  ∀ g ∈ B, ∀ x ∈ F, g.val x = x

lemma fixes.gen (h : fixes B F) (hg : g ∈ Blocks.gen B) (hx : x ∈ F) : g.val x = x := by
  induction hg using Subgroup.closure_induction_left with
  | one => rfl
  | mul_left g hg w _ ih =>
    change g.val (w.val x) = x
    rw [ih,h g hg _ hx]
  | inv_mul_cancel g hg w _ ih =>
    change g.val.symm (w.val x) = x
    rw [ih,Equiv.symm_apply_eq,h g hg _ hx]

def DenseEdge (H : Subgroup (A n)) (x y : Fin n) (q : ℝ) :=
  (1-(q^6)⁻¹)*(n:ℝ)^2 < ((orb H (x,y)).card:ℝ)

def DenseSet (D : Finset (Fin n)) (q : ℝ) := (1-(q^6)⁻¹)*n < (D.card:ℝ)

lemma DenseEdge.first (e : DenseEdge H x y q) (t : Size n q) : DenseSet (orb H x) q := by
  have sub : orb H (x,y) ⊆ orb H x ×ˢ (univ : Finset (Fin n)) := by
    intro z hz
    obtain ⟨g,rfl⟩ := mem_orb.mp hz
    exact mem_product.mpr ⟨in_orb g x,mem_univ _⟩
  have a := card_le_card sub
  rw [card_product,card_univ,Fintype.card_fin] at a
  have b := lt_of_lt_of_le (show _ < _ from e) (Nat.cast_le (α:=ℝ) |>.mpr a)
  rw [Nat.cast_mul,sq,←mul_assoc] at b
  exact lt_of_mul_lt_mul_right b t.large.pos.le

def view : Tuples n 2 ↪ Fin n × Fin n :=
  ⟨fun t => (t 0,t 1),fun a b e => by
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e⟩

lemma dest_in {Y : Tape n b} (m : ∀ i, ∃ v : H, v.val.val = Y i)
    (X : Tuples n 2) (l : List (Fin b)) : view (dest X Y l) ∈ orb H (view X) := by
  induction l with
  | nil => rw [Paths.start];exact orb_self _ _
  | cons i l ih =>
    obtain ⟨v,e⟩ := m i
    rw [← orb_shift ih]
    refine mem_orb.mpr ⟨v,?_⟩
    change (v.val.val (dest X Y l 0),v.val.val (dest X Y l 1)) = _
    rw [e]
    rfl

theorem first_orbit (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s) (level : Level S r (start n))
    (hg : g ∈ ball S s) (lo : q^970 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B ⊆ ball S (s+2*r), ∃ (F : Finset (Fin n)) (h : A n) (x y : Fin n),
      fixes B F ∧ q^870 ≤ (F.card:ℝ) ∧ h ∈ B ∧ (fixed h).card = (fixed g).card ∧
        DenseEdge (gen B) x y q := by
  obtain ⟨k,μ,law⟩ := level
  have := t.large.size
  let X : Tuples n 2 := Fin.castLEEmb (by omega)
  obtain ⟨w,L,hw,hf,he⟩ := pair_paths t law lo hi X
  let Y := produce (colour g) w
  let B := univ.image fun i => back (w i) g
  refine ⟨B,?_,common Y,back (w 0) g,X 0,X 1,?_,hf,mem_image_of_mem _ (mem_univ _),
    back_card _ _,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact back_length hr hs (hw i) hg
  · intro v hv x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact common_mem.mp hx i
  have m (i : Fin 4) : ∃ v : gen B, v.val.val = Y i :=
    ⟨⟨back (w i) g, Subgroup.subset_closure (mem_image_of_mem _ (mem_univ i))⟩,rfl⟩
  have a : (endpoints (a:=2) X L Y).map view ⊆ orb (gen B) (view X) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
    obtain ⟨l,_,rfl⟩ := mem_image.mp ht
    exact dest_in m X l
  have c := card_le_card a
  rw [card_map] at c
  exact he.trans_le (Nat.cast_le.mpr c)

end Babai.Alt.Blocks
end

noncomputable section -- Babai.FreeQueries
/-! Bounds for two new forward queries after a prescribed event. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

def Reads (D : Finset (Fin n)) (C : Sym n → Prop) :=
  ∀ v w : Sym n, (∀ x ∈ D, v x = w x) → (C v ↔ C w)

variable {C : Sym n → Prop}

lemma Reads.query (r : Reads D C) : Queries D (fun v => bit (C v)) :=
  fun v w h => congrArg bit (propext (r v w h))

lemma Reads.and_point (r : Reads D C) (x y : Fin n) :
    Reads (insert x D) (fun v => C v ∧ v x = y) := by
  intro v w e
  dsimp only
  rw [e x (mem_insert_self _ _),r v w (fun z hz => e z (mem_insert_of_mem hz))]

lemma Reads.equiprob (r : Reads D C) (hx : x ∉ D) (hy : y ∉ D) (z : Fin n) :
    (randomPerm n).prob (fun v => C v ∧ v x = z) =
    (randomPerm n).prob (fun v => C v ∧ v y = z) := by
  refine Eq.trans ?_ (perm_right (Equiv.swap x y) (fun v => bit (C v ∧ v y = z)))
  apply Law.congr
  intro v _
  have eq : C (v * Equiv.swap x y) ↔ C v := by
    apply r
    intro i hi
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
      (ne_of_mem_of_not_mem hi hx) (ne_of_mem_of_not_mem hi hy)]
  simp [eq]

lemma Reads.fresh (hn : 0 < (n:ℝ)) (r : Reads D C) (hs : 2*D.card ≤ n) (hx : x ∉ D)
    (y : Fin n) :
    (randomPerm n).prob (fun v => C v ∧ v x = y) ≤ (randomPerm n).prob C*(2/n) := by
  let ν := randomPerm n
  have a : ∑ z ∈ Dᶜ, ν.prob (fun v => C v ∧ v z = y) ≤ ν.prob C := by
    rw [← ν.mean_count Dᶜ (fun z v => C v ∧ v z = y)]
    apply ν.mono
    intro v _
    by_cases e : C v
    · rw [bit_yes e]
      exact Nat.cast_le_one.mpr (card_le_one.mpr (fun i hi j hj => v.injective
        ((mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm)))
    simp [e]
  rw [sum_congr rfl (fun z hz => r.equiprob (mem_compl.mp hz) hx y),sum_const,
    nsmul_eq_mul] at a
  have c : (n:ℝ) ≤ 2*(Dᶜ.card:ℝ) := by
    rw [card_compl,Fintype.card_fin]
    exact_mod_cast (by omega : n ≤ 2*(n-D.card))
  rw [←mul_div_assoc,le_div_iff₀ hn]
  linarith only [a,mul_le_mul_of_nonneg_right c (ν.prob_nonneg (fun v => C v ∧ v x = y))]

lemma Reads.fresh_pair (hn : 0 < (n:ℝ)) (r : Reads D C) (hs : 2*(D.card+1) ≤ n)
    (hx : x ∉ D) (hy : y ∉ D) (hne : x ≠ y) (E : Finset (Fin n × Fin n)) :
    (randomPerm n).prob (fun v => C v ∧ (v x,v y) ∈ E) ≤
      (randomPerm n).prob C * (E.card * (2/(n:ℝ))^2) := by
  let ν := randomPerm n
  have b (z : Fin n × Fin n) (_ : z ∈ E) :
      ν.prob (fun v => (C v ∧ v x = z.1) ∧ v y = z.2) ≤ ν.prob C*(2/n)*(2/n) := by
    apply ((r.and_point x z.1).fresh hn (by rw [card_insert_of_notMem hx];exact hs)
      (by simp [hy,hne.symm]) z.2).trans
    exact mul_le_mul_of_nonneg_right (r.fresh hn (by omega) hx _) (by positivity)
  refine (ν.union_bound E (fun z v => (C v ∧ v x = z.1) ∧ v y = z.2)
    (fun v _ h => ⟨(v x,v y),h.2,⟨h.1,rfl⟩,rfl⟩) b).trans_eq ?_
  ring

end Babai.Alt.Blocks
end

noncomputable section -- Babai.Missed
/-! A fixed matching of 1000 edges suffices. The proof constructs
one event containing failure, using at most two queries per edge. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

lemma DenseSet.major (h : DenseSet D q) (t : Size n q) : 4*n ≤ 5*D.card := by
  have b : (q^6)⁻¹ ≤ 1/10 := (t.tiny (by decide : 0 < 6)).trans (by norm_num)
  unfold DenseSet at h
  have c : 4*(n:ℝ) ≤ 5*D.card := by
    linarith only [h,mul_le_mul_of_nonneg_right b t.large.pos.le,t.large.pos]
  exact_mod_cast c

lemma DenseSet.lost (h : DenseSet D q) : (Dᶜ.card:ℝ) ≤ (q^6)⁻¹*n := by
  have a : D.card ≤ n := by simpa using card_le_univ D
  rw [card_compl,Fintype.card_fin,Nat.cast_sub a]
  unfold DenseSet at h
  linarith

lemma DenseEdge.sparse (e : DenseEdge H x y q) (t : Size n q) :
    ((orb H (x,y))ᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹ := by
  have a : (orb H (x,y)).card ≤ n*n := by simpa using card_le_univ (orb H (x,y))
  rw [card_compl,Fintype.card_prod,Fintype.card_fin,Nat.cast_sub a,Nat.cast_mul]
  have np := t.large.pos
  have h := t.pos
  have le : (n:ℝ)*n-(orb H (x,y)).card ≤ (q^6)⁻¹*n^2 := by
    unfold DenseEdge at e
    linarith
  apply (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans
  field_simp
  linarith [t.big]

def Misses (H : Subgroup (A n)) (E : Finset (Fin n × Fin n)) (x y : Fin n) (v : Sym n) :=
  ∀ g : H, (v (g • x),v (g • y)) ∉ E

lemma missed (t : Size n q) (hD : DenseSet (orb H z) q) (hx : x ∈ orb H z) (hy : y ∈ orb H z)
    (ne : x ≠ y) (sparse : (Eᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹)
    (m : ℕ) (hm : m ≤ 1000) :
    ∃ (D : Finset (Fin n)) (C : Sym n → Prop), D.card ≤ 2*m ∧ Reads D C ∧
      (∀ v, Misses H E x y v → C v) ∧ (randomPerm n).prob C ≤ ((q^5)⁻¹)^m := by
  induction m with
  | zero =>
    refine ⟨∅,fun _ => True,by simp,fun _ _ _ => Iff.rfl,fun _ _ => trivial,?_⟩
    rw [pow_zero]
    exact Law.prob_le_one _ _
  | succ m ih =>
    obtain ⟨D,C,count,r,c,a⟩ := ih (by omega)
    have k := hD.major t
    have w := t.large.size
    obtain ⟨g,dx,dy⟩ := avoid_set (D:=D) hx hy (by omega)
    have gd : g • x ≠ g • y := g.val.val.injective.ne ne
    refine ⟨insert (g • x) (insert (g • y) D),fun v => C v ∧ (v (g • x),v (g • y)) ∈ Eᶜ,
      ?_,?_,fun v d => ⟨c _ d,mem_compl.mpr (d g)⟩,?_⟩
    · rw [card_insert_of_notMem (by simp [gd,dx]),card_insert_of_notMem dy]
      omega
    · intro v w e
      dsimp only
      rw [e _ (mem_insert_self _ _),e _ (mem_insert_of_mem (mem_insert_self _ _)),
        r v w (fun i hi => e _ (mem_insert_of_mem (mem_insert_of_mem hi)))]
    rw [pow_succ]
    have p := t.pos
    exact (r.fresh_pair t.large.pos (by omega) dx dy gd Eᶜ).trans
      (mul_le_mul a sparse (by positivity) (by positivity))

end Babai.Alt.Blocks
end

noncomputable section -- Babai.NoMiss
/-! Transfer the matching bound and take the union over all pairs. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

lemma no_miss (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (hD : DenseSet (orb H z) q) (hx : x ∈ orb H z) (hy : y ∈ orb H z)
    (ne : x ≠ y) (sparse : (Eᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹) :
    μ.prob (fun v => Misses H E x y v.val) ≤ ((n:ℝ)^4)⁻¹ := by
  obtain ⟨D,C,count,r,c,a⟩ := missed t hD hx hy ne sparse 1000 le_rfl
  apply (μ.prob_mono (Q:=fun v => C v.val) (fun v _ => c v.val)).trans
  have f := law (count.trans (by have := t.large.start_low;omega)) r.query
    (fun v => by rw [abs_of_nonneg (bit_pos _)];exact bit_le _)
  have d : μ.prob (fun v => C v.val) - (randomPerm n).prob C ≤ 2*precision n (start n) :=
    (abs_le.mp f).2
  have l : precision n (start n) ≤ ((n:ℝ)^5)⁻¹ :=
    inv_anti₀ (pow_pos t.large.pos _) (pow_le_pow_right₀ t.large.one.le
      (by have := t.large.start_low;omega))
  rw [inv_pow,←pow_mul,mul_comm (5:ℕ) 1000,pow_mul,t.total] at a
  have b : 3*((n:ℝ)^5)⁻¹ ≤ ((n:ℝ)^4)⁻¹ := by
    have := t.large.pos
    field_simp
    linarith only [t.card]
  linarith only [d,a,l,b]

def Cross (H : Subgroup (A n)) (D : Finset (Fin n)) (E : Finset (Fin n × Fin n)) (v : A n) :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ g : H, (v.val (g • x),v.val (g • y)) ∈ E

lemma crossing (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (e : DenseEdge H x y q) :
    μ.prob (fun v => ¬Cross H (orb H x) (orb H (x,y)) v) ≤ 1/100 := by
  let D := orb H x
  let E := orb H (x,y)
  let Z := (D ×ˢ D).filter fun z => z.1 ≠ z.2
  refine (μ.union_bound (r:=((n:ℝ)^4)⁻¹) Z (fun z v => Misses H E z.1 z.2 v.val) ?_ ?_).trans ?_
  · intro v _ b
    unfold Cross at b
    push Not at b
    obtain ⟨a,ha,c,hc,ne,h⟩ := b
    exact ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,ne⟩,h⟩
  · intro z hz
    obtain ⟨m,n⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp m
    exact no_miss t law (e.first t) a b n (e.sparse t)
  have h : Z.card ≤ n*n := by simpa using card_le_univ Z
  have np := t.large.pos
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h)
    (by positivity : 0 ≤ ((n:ℝ)^4)⁻¹)).trans
  rw [Nat.cast_mul]
  field_simp
  linarith only [t.card,le_self_pow₀ t.large.one.le (by decide : (2:ℕ) ≠ 0)]

end Babai.Alt.Blocks
end

noncomputable section -- Babai.CrossOrbit
/-! The two copies of the small generating set give a doubly
transitive orbit. No estimate of their subgroup diameter is involved. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

def double (H : Subgroup (A n)) (x : Fin n) :=
  ∀ a ∈ orb H x, ∀ b ∈ orb H x, a ≠ b → ∀ c ∈ orb H x, ∀ d ∈ orb H x, c ≠ d →
    (c,d) ∈ orb H (a,b)

lemma Cross.pair (h : Cross H D (orb H (x,y)) v) (sub : H ≤ K)
    (conj : ∀ g ∈ H, back v g ∈ K) {a b : Fin n} (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b) :
    (a,b) ∈ orb K (v.val.symm x,v.val.symm y) := by
  obtain ⟨g,hm⟩ := h a ha b hb ne
  obtain ⟨u,e⟩ := mem_orb.mp hm
  let w : K := ⟨g.val,sub g.property⟩
  let r : K := ⟨back v u.val,conj _ u.property⟩
  have d : r • (v.val.symm x,v.val.symm y) = w • (a,b) := by
    apply Prod.ext
    · apply (back_at (v:=v) (g:=u.val) (x:=v.val.symm x) (y:=g • a)).mpr
      rw [Equiv.apply_symm_apply]
      exact congrArg Prod.fst e
    apply (back_at (v:=v) (g:=u.val) (x:=v.val.symm y) (y:=g • b)).mpr
    rw [Equiv.apply_symm_apply]
    exact congrArg Prod.snd e
  exact mem_orb.mpr ⟨w⁻¹*r,by rw [mul_smul,d,inv_smul_smul]⟩

lemma Cross.full (h : Cross H (orb H x) (orb H (x,y)) v)
    (t : Size n q) (e : DenseEdge H x y q) (sub : H ≤ K) (conj : ∀ g ∈ H, back v g ∈ K) :
    double K x := by
  have m : 2*(orb H x)ᶜ.card < (orb K x).card := by
    rw [card_compl,Fintype.card_fin]
    have a := (e.first t).major t
    have b := card_le_card (orbit_mono sub x)
    have := t.large.size
    omega
  have f (a) (ha : a ∈ orb K x) (b) (hb : b ∈ orb K x) (ne : a ≠ b) :
      (a,b) ∈ orb K (v.val.symm x,v.val.symm y) := by
    obtain ⟨g,u,w⟩ := avoid_set ha hb m
    have d := h.pair sub conj (notMem_compl.mp u) (notMem_compl.mp w)
      (show g • a ≠ g • b from g.val.val.injective.ne ne)
    rw [← orb_shift d]
    exact mem_orb.mpr ⟨g⁻¹,inv_smul_smul g (a,b)⟩
  intro a ha b hb ne c hc d hd cd
  rw [orb_shift (f a ha b hb ne)]
  exact f c hc d hd cd

def twice (B : Finset (A n)) (v : A n) := B ∪ B.image (back v)

lemma gen_left (B : Finset (A n)) (v : A n) : gen B ≤ gen (twice B v) :=
  Subgroup.closure_mono (fun _ hx => mem_union_left _ hx)

lemma gen_right (B : Finset (A n)) (v : A n) : ∀ g ∈ gen B, back v g ∈ gen (twice B v) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact Subgroup.subset_closure (mem_union_right _ (mem_image_of_mem _ hg))
  | one => simp [back]
  | mul a b _ _ h k =>
    rw [show back v (a*b) = back v a * back v b by unfold back; group]
    exact Subgroup.mul_mem _ h k
  | inv a _ h =>
    rw [show back v a⁻¹ = (back v a)⁻¹ by unfold back; group]
    exact Subgroup.inv_mem _ h

lemma twice_short (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : v ∈ ball S r) (hb : B ⊆ ball S s) :
    twice B v ⊆ ball S (s+2*r) := by
  intro g hg
  rcases mem_union.mp hg with h|h
  · exact ball_mono (by linarith) (hb h)
  obtain ⟨g,bg,rfl⟩ := mem_image.mp h
  exact back_length hr hs hv (hb bg)

lemma fixes.twice (f : fixes B F) (v : A n) : fixes (Blocks.twice B v) (intersect F F v) := by
  intro g hg x hx
  obtain ⟨a,b⟩ := mem_intersect.mp hx
  rcases mem_union.mp hg with h|h
  · exact f g h _ a
  obtain ⟨g,bg,rfl⟩ := mem_image.mp h
  exact back_at.mpr (f g bg _ b)

end Babai.Alt.Blocks
end

noncomputable section -- Babai.Enough
/-! Collecting large intersections using just the pair law. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

lemma DenseSet.huge (h : DenseSet D q) (t : Size n q) : q^999 ≤ (D.card:ℝ) := by
  have m : 4*(n:ℝ) ≤ 5*D.card := by exact_mod_cast h.major t
  linarith only [t.total,t.step (by decide : 999 < 1000),m,pow_pos t.pos 999]

lemma DenseSet.mono (h : DenseSet D q) (s : D ⊆ F) : DenseSet F q :=
  lt_of_lt_of_le h (Nat.cast_le.mpr (card_le_card s))

lemma Kernel.enough (u : Kernel μ D q) (t : Size n q) (hp : P ⊆ D) (hf : F ⊆ D)
    (lp : q^a ≤ (P.card:ℝ)) (lf : q^b ≤ (F.card:ℝ))
    (hk : 14 ≤ k) (cost : k+1001 ≤ a+b) :
    μ.prob (fun v => ¬q^k ≤ ((intersect P F v).card:ℝ)) ≤ 1/100 := by
  have dn : (D.card:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using card_le_univ D)
  have p : 0 < (D.card:ℝ) := by linarith only [u.large,t.large.pos]
  have h := t.pos
  have e : 2*q^k ≤ P.card*(F.card/(D.card:ℝ)) := by
    rw [←mul_div_assoc,le_div_iff₀ p]
    refine (mul_le_mul_of_nonneg_left dn (by positivity : 0 ≤ 2*q^k)).trans
      (le_trans ?_ (mul_le_mul lp lf (by positivity) (by positivity)))
    rw [←t.total,mul_assoc,←pow_add,←pow_add]
    apply le_trans _ (pow_le_pow_right₀ t.one cost)
    rw [show k+1001 = k+1000+1 by omega,pow_succ' q (k+1000)]
    exact mul_le_mul_of_nonneg_right (by linarith [t.big]) (by positivity)
  have l : q^14 ≤ P.card*(F.card/(D.card:ℝ)) :=
    (pow_le_pow_right₀ t.one hk).trans ((le_mul_of_one_le_left
      (pow_nonneg h.le k) (by norm_num : (1:ℝ) ≤ 2)).trans e)
  apply le_trans _ (u.typical t hp hf l)
  apply μ.prob_mono
  intro v _ b
  apply le_trans _ (neg_le_abs _)
  linarith only [e,not_le.mp b,pow_pos h k]

lemma second_choice (t : Size n q) (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (e : DenseEdge H x y q) (hf : q^870 ≤ (F.card:ℝ)) (lo : q^970 ≤ ((fixed g).card:ℝ)) :
    ∃ v ∈ B, Cross H (orb H x) (orb H (x,y)) v ∧
      q^730 ≤ ((intersect F F v).card:ℝ) ∧
      q^960 ≤ ((orb H x ∩ fixed (back v g)).card:ℝ) := by
  have a := t.large.room (le_refl _)
  have b := t.large.start_low
  have u := t.exact_kernel law a (by omega)
  have c := crossing t (test_law law a) e
  have d := u.enough t (subset_univ _) (subset_univ _) hf hf (by decide : 14 ≤ 730) (by decide)
  have k := u.enough t (subset_univ _) (subset_univ _) ((e.first t).huge t)
    lo (by decide : 14 ≤ 960) (by decide)
  obtain ⟨v,hv,p,z,r⟩ := μ.avoid_three c d k (by norm_num)
  refine ⟨v,hv,not_not.mp p,not_not.mp z,?_⟩
  rw [show orb H x ∩ fixed (back v g) = intersect (orb H x) (fixed g) v by
    ext;rw [mem_inter,back_fixed,mem_intersect]]
  exact not_not.mp r

end Babai.Alt.Blocks
end

noncomputable section -- Babai.DoubleData
/-! The subgroup and distinguished element for the routing argument. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

structure Base (S : Finset (A n)) (s q : ℝ) (B : Finset (A n)) (F : Finset (Fin n))
    (g : A n) (x : Fin n) : Prop where
  short : B ⊆ ball S s
  fixed : fixes B F
  many : q^730 ≤ (F.card:ℝ)
  dense : DenseSet (orb (gen B) x) q
  trans : double (gen B) x
  member : g ∈ B
  active : q^960 ≤ ((orb (gen B) x ∩ Alt.fixed g).card:ℝ)
  bound : ((Alt.fixed g).card:ℝ) ≤ q^990

lemma Base.apart (u : Base S s q B F g x) (t : Size n q) :
    Disjoint F (orb (gen B) x) := by
  refine disjoint_left.mpr fun y hy e => ?_
  have m := u.dense.major t
  rw [←orb_shift e] at m
  have c : orb (gen B) y ⊆ {y} := by
    intro z hz
    obtain ⟨w,rfl⟩ := mem_orb.mp hz
    exact mem_singleton.mpr (u.fixed.gen w.property hy)
  have h := card_le_card c
  rw [card_singleton] at h
  have := t.large.size
  omega

theorem double_data (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s) (level : Level S r (start n))
    (hg : g ∈ ball S s) (lo : q^970 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B F h x, Base S (s+4*r) q B F h x := by
  obtain ⟨B,hb,F,h,x,y,f,a,b,c,d⟩ := first_orbit t hr hs level hg lo hi
  obtain ⟨_,μ,law⟩ := level
  rw [← c] at lo hi
  obtain ⟨v,hv,p,m,i⟩ := second_choice t law d a lo
  have sub := orbit_mono (gen_left B v) x
  refine ⟨twice B v,intersect F F v,back v h,x,?_,f.twice v,m,(d.first t).mono sub,
    p.full t d (gen_left B v) (gen_right B v),mem_union_right _ (mem_image_of_mem _ b),
    i.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter sub (Subset.refl _)))),?_⟩
  · rw [show s+4*r = s+2*r+2*r by ring]
    exact twice_short hr (by positivity) hv hb
  rwa [back_card]

end Babai.Alt.Blocks
end

noncomputable section -- Babai.EmbedMark
/-! Choosing a marking on the generated subgroup, with explicit
cost of lifting the short words back to the ambient group. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

def mark (B : Finset (A n)) := univ.filter fun u : gen B => u.val ∈ B

lemma mark_top (B : Finset (A n)) : Subgroup.closure (mark B : Set (gen B)) = ⊤ := by
  apply top_unique
  intro u _
  let C := Subgroup.closure (mark B : Set (gen B))
  have a (g : A n) (hg : g ∈ gen B) : (⟨g,hg⟩ : gen B) ∈ C := by
    induction hg using Subgroup.closure_induction_left with
    | one => exact C.one_mem
    | mul_left g hg w hw ih =>
      have h : (⟨g,Subgroup.subset_closure hg⟩ : gen B) ∈ C :=
        Subgroup.subset_closure (mem_filter.mpr ⟨mem_univ _,hg⟩)
      exact C.mul_mem h ih
    | inv_mul_cancel g hg w hw ih =>
      have h : (⟨g,Subgroup.subset_closure hg⟩ : gen B) ∈ C :=
        Subgroup.subset_closure (mem_filter.mpr ⟨mem_univ _,hg⟩)
      exact C.mul_mem (C.inv_mem h) ih
  exact a u.val u.property

def cost (H : Subgroup (A n)) := mixRadius H ((n:ℝ)^2) (repetitions n 1)

lemma cost_nonneg (H : Subgroup (A n)) : 0 ≤ cost H := by
  have c : 0 ≤ log (Fintype.card H:ℝ) := log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  unfold cost mixRadius
  positivity

lemma cost_bound (H : Subgroup (A n)) (hn : 2 ≤ n) : cost H ≤ (n:ℝ)^13 := by
  have p : (0:ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have h := log_le_log p (Nat.cast_le.mpr (Fintype.card_le_of_injective _ H.subtype_injective))
  have a : cost H ≤ mixRadius (A n) ((n:ℝ)^2) (repetitions n 1) := by
    unfold cost mixRadius
    gcongr
  exact a.trans ((mixing_cost hn (by omega) (by positivity)).trans_eq (by ring))

def subball (B : Finset (A n)) := markImage (gen B).subtype (ball (mark B) (cost (gen B)))

lemma subball_mem (h : g ∈ subball B) : g ∈ gen B := by
  obtain ⟨w,_,rfl⟩ := (mem_markImage _ _).mp h
  exact w.property

lemma subball_short (hn : 2 ≤ n) (hs : 0 ≤ s) (b : B ⊆ ball S s) :
    subball B ⊆ ball S ((n:ℝ)^13*s) := by
  intro g hg
  obtain ⟨w,hw,rfl⟩ := (mem_markImage _ _).mp hg
  rw [mul_comm]
  exact ball_mono (mul_le_mul_of_nonneg_left (cost_bound _ hn) hs)
    (Vtlean.NonVN.transport (gen B).subtype hs (cost_nonneg _)
      (fun _ h => b (mem_filter.mp h).2) hw)

end Babai.Alt.Blocks
end

noncomputable section -- Babai.OrbLaw
/-! A common relative estimate on every small orbit. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

def OnOrb (μ : Law B) (H : Subgroup (A n)) : Prop :=
  ∀ {T : Type} [Fintype T] [DecidableEq T] [MulAction (A n) T], Fintype.card T ≤ n^2 →
    ∀ a b : T, b ∈ orb H a →
      |μ.prob (fun v => v • a = b) - ((orb H a).card:ℝ)⁻¹| ≤
        (n:ℝ)⁻¹ * ((orb H a).card:ℝ)⁻¹

lemma orb_steps (hn : 1 ≤ n) (ep : 0 < e) (hi : e ≤ (n:ℝ)^2) :
    (2:ℝ)⁻¹^repetitions n 1 ≤ (n:ℝ)⁻¹ * e⁻¹ := by
  have p := enough_steps (k:=1) hn
  rw [tuple_card,Nat.descFactorial_one,precision,mul_one] at p
  have h := Nat.one_le_cast (α:=ℝ) |>.mpr hn
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le h
  apply (le_mul_of_one_le_right (by positivity) h).trans (p.trans ?_)
  rw [←mul_inv]
  exact inv_anti₀ (by positivity) ((mul_le_mul_of_nonneg_left hi hp.le).trans
    (by rw [←pow_succ']; exact pow_le_pow_right₀ h (by decide)))

lemma random_atom {G T : Type*} [Group G] [Fintype G] [MulAction G T] [DecidableEq T]
    {a b : T} (h : b ∈ orb G a) :
    unif (fun g : G => bit (g • a = b)) = ((orb G a).card:ℝ)⁻¹ := by
  rw [←orb_atom h]
  change _ = ((univ : Finset G).card:ℝ)⁻¹ * _
  rw [card_univ]
  rfl

theorem orb_law (hn : 1 ≤ n) (B : Finset (A n)) : ∃ μ : Law (subball B), OnOrb μ (gen B) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨ν,h⟩ := ballmix.{0,0} (mark B) (by positivity : 0 < (n:ℝ)^2) (repetitions n 1)
  refine ⟨ν.push (gen B).subtype (fun g hg => (mem_markImage _ _).mpr ⟨g,hg,rfl⟩),?_⟩
  intro T _ _ _ ht a b hab
  have c : (Fintype.card T:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast ht
  have p := h (X:=T) (reaches (mark_top B) c) (fun z => bit (z = b))
    (D:=1) (fun z g => (sub_le_self _ (bit_pos _)).trans (bit_le _)) a
  rw [mul_one,random_atom hab] at p
  exact p.trans (orb_steps hn (orb_pos _ _) ((Nat.cast_le.mpr (card_le_univ _)).trans c))

end Babai.Alt.Blocks
end

noncomputable section -- Babai.DoubleLaw
/-! Relative point and pair estimates on the double orbit. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

lemma DenseSet.half (h : DenseSet D q) (t : Size n q) : (n:ℝ) ≤ 2*D.card := by
  have h := h.major t
  exact_mod_cast (by omega : n ≤ 2*D.card)

lemma stays (h : g ∈ H) (hy : y ∈ orb H x) : g.val y ∈ orb H x := by
  rw [←orb_shift hy]
  exact in_orb (⟨g,h⟩ : H) y

lemma orbit_pairs (d : double H z) (hx : x ∈ orb H z) (hy : y ∈ orb H z) (ne : x ≠ y) :
    orb H (x,y) = (orb H z).offDiag := by
  ext ⟨a,b⟩
  rw [mem_offDiag]
  constructor
  · intro t
    obtain ⟨g,h⟩ := mem_orb.mp t
    have e : g.val.val x = a := congrArg Prod.fst h
    have f : g.val.val y = b := congrArg Prod.snd h
    subst a b
    exact ⟨stays g.property hx,stays g.property hy,g.val.val.injective.ne ne⟩
  exact fun t => d x hx y hy ne _ t.1 _ t.2.1 t.2.2

lemma on_upper {T : Type} [Fintype T] [DecidableEq T] [MulAction (A n) T]
    (u : OnOrb μ H) (hg : ∀ g ∈ B, g ∈ H) (ht : Fintype.card T ≤ n^2) (a b : T) :
    μ.prob (fun v => v • a = b) ≤ (1+(n:ℝ)⁻¹)/(orb H a).card := by
  by_cases e : b ∈ orb H a
  · rw [div_eq_mul_inv]
    linarith only [(abs_le.mp (u ht a b e)).2]
  rw [μ.zero_prob (fun v hv d => e (mem_orb.mpr ⟨⟨v,hg v hv⟩,d⟩))]
  positivity

theorem double_kernel (t : Size n q) (d : double (gen B) z) (e : DenseSet (orb (gen B) z) q) :
    ∃ μ : Law (subball B), Kernel μ (orb (gen B) z) q := by
  have hn := t.large.size
  obtain ⟨μ,u⟩ := orb_law (by omega) B
  have a : Fintype.card (Fin n) ≤ n^2 := by
    rw [Fintype.card_fin]
    exact le_self_pow₀ (by omega) (by decide)
  have b : Fintype.card (Fin n × Fin n) ≤ n^2 := by simp [sq]
  obtain ⟨p,l,w⟩ := t.scaled (e.half t)
  have c : ∀ g ∈ subball B, g ∈ gen B := fun _ h => subball_mem h
  refine ⟨μ,e.half t,fun _ h _ hx => stays (subball_mem h) hx,?_,?_,?_⟩
  · intro x hx y hy
    have f := (abs_le.mp (u a x y (by rwa [orb_shift hx]))).1
    rw [orb_shift hx] at f
    change _ ≤ μ.prob (fun v => v • x = y)
    rw [div_eq_mul_inv]
    linarith only [f,mul_le_mul_of_nonneg_right (t.negligible 14 (by decide)) (inv_pos.mpr p).le]
  · intro x hx y
    have f := on_upper u c a x y
    rw [orb_shift hx] at f
    exact f.trans l
  intro x hx y hy ne r s
  have f := on_upper u c b (x,y) (r,s)
  have m := card_pos.mpr (show (orb (gen B) z).Nonempty from ⟨x,hx⟩)
  rw [orbit_pairs d hx hy ne,offDiag_card,Nat.cast_sub
    (Nat.le_mul_of_pos_right _ m),Nat.cast_mul,← mul_sub_one] at f
  exact (μ.prob_mono fun _ _ h => Prod.ext h.1 h.2).trans (f.trans w)

end Babai.Alt.Blocks
end
