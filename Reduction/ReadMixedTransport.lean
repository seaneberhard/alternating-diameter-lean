import Reduction.ReadMixedSmooth
import Reduction.ReadSmallFinish

/-! §2, Lemma 2.6 on an arbitrary permutation marking, including odd words.
A quotient fixing U need not be even. Only the small-support exit passes
to the alternating group, and it gives containment in the original ball. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Nest Cube

variable {n k t i u : ℕ} {S : Finset (Sym n)} {r R W ε : ℝ}
  {P : Finset (Fin n)} {x y : Fin n} {h : Finset (Fin n) → Sym n}

namespace MixedTransport

/-- The same weights give the law on triples. -/
private lemma on_triples (hk : 3 ≤ k) (room : k ≤ n)
    (μ : Law (ball S r)) (l : μ.Mixes (Tuples n k) (precision n k)) :
    μ.Mixes (Tuples n 3) (precision n 3) := by
  let : Nonempty (Tuples n k) := ⟨Fin.castLEEmb room⟩
  let : MulAction.IsPretransitive (Sym n) (Tuples n 3) :=
    Equiv.Perm.isMultiplyPretransitive (Fin n) 3
  let p := MulActionHom.embMap (Sym n) (Fin n) (Fin.castLEEmb hk)
  exact (l.quotient p p.map_smul).weaken (precision_le (by omega) hk)

lemma nontrivial_fixer (hn : 0 < n) (hr : 0 ≤ R) (hP : P.card = u)
    (he : u*log (n:ℝ) < volume S R) :
    ∃ g ∈ ball S (2*R), g ≠ 1 ∧ ∀ x ∈ P, g x = x := by
  let f (a : Sym n) := fun x : ↥P => a x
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
  change a.symm (b x) = x
  rw [show b x = a x from (congrFun e ⟨x,hx⟩).symm,a.symm_apply_apply]

structure Fixers (S : Finset (Sym n)) (R : ℝ) (u : ℕ) (h : Finset (Fin n) → Sym n) : Prop where
  radius : ∀ P, P.card = u → h P ∈ ball S R
  fixes : ∀ P, P.card = u → ∀ x ∈ P, (h P) x = x
  many : ∀ P, P.card = u → n < 4*(h P).support.card

private lemma large_fixers (hn : 10000 ≤ n) (hr : 0 ≤ r)
    (μ : Law (ball S r)) (l : μ.Mixes (Tuples n 3) (precision n 3))
    (he : u*log (n:ℝ) < volume S r)
    (no : ¬∀ v : A n, v.val ∈ ball S ((n:ℝ)^21*(2*r))) :
    ∃ h, Fixers S (2*r) u h := by
  have sub : ball S r ⊆ ball S (2*r) := ball_mono (by linarith)
  have all (P : Finset (Fin n)) :
      ∃ g : Sym n, P.card = u → g ∈ ball S (2*r) ∧ (∀ x ∈ P, g x = x) ∧
        n < 4*g.support.card := by
    by_cases e : P.card = u
    · obtain ⟨g,hg,a,b⟩ := nontrivial_fixer (by omega) hr e he
      exact ⟨g, fun _ => ⟨hg,b,lt_of_not_ge fun c =>
        no (small_finish hn (by positivity) (μ.enlarge sub) (l.enlarge sub) hg a c)⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using all
  exact ⟨h, fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩

/-- The word in (2.1). -/
def readout (h : Finset (Fin n) → Sym n) (D : Finset (Fin n)) (v : Sym n) : Sym n :=
  v * h (rename v⁻¹ D) * v⁻¹

lemma readout_apply {D : Finset (Fin n)} {v : Sym n} :
    readout h D v x = y ↔ h (rename v⁻¹ D) (v⁻¹ x) = v⁻¹ y :=
  v.eq_symm_apply.symm

lemma readout_fixes (e : Fixers S R u h) (a : P.card = u) (v : Sym n)
    (hx : x ∈ P) : readout h P v x = x :=
  readout_apply.mpr (e.fixes _ ((renamed_card v⁻¹ _).trans a) _ ((renamed_mem v⁻¹ P x).mpr hx))

lemma readout_moves (e : Fixers S R u h) (a : P.card = u) (v : Sym n) :
    n < 4*(readout h P v).support.card := by
  rw [readout,Equiv.Perm.support_conj,card_map]
  exact e.many _ ((renamed_card v⁻¹ _).trans a)

lemma readout_word (e : Fixers S R u h) (a : P.card = u) (hr : 0 ≤ r) (hR : 0 ≤ R)
    {v : Sym n} (hv : v ∈ ball S r) : readout h P v ∈ ball S (R+2*r) := by
  rw [readout,show R+2*r = r+R+r by ring]
  exact mem_ball_mul (add_nonneg hr hR) hr
    (mem_ball_mul hr hR hv (e.radius _ ((renamed_card v⁻¹ _).trans a))) (mem_ball_inv hv)

/-- Simultaneously change the chosen set by v and the uniform permutation
by left multiplication by v. The set used to select h does not change. -/
lemma invariant (a : (above u P).Nonempty) (h : Finset (Fin n) → Sym n) :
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
  refine Eq.trans ?_ (perm_left v (F (onSets v D)))
  apply ν.congr
  intro w _
  change f (v * readout h D w * v⁻¹) = f (readout h (rename v D) (v * w))
  rw [readout,readout,mul_inv_rev,rename_mul,rename_inv]
  simp only [mul_assoc]

def Changes (S : Finset (Sym n)) (r : ℝ) (P : Finset (Fin n)) :=
  ∀ x ∉ P, ∀ y ∉ P, ∃ g ∈ ball S r, g x = y ∧ ∀ i ∈ P, g i = i

def Ordinary (S : Finset (Sym n)) (r : ℝ) (a : ℕ) (ε : ℝ) :=
  Cube.avg (Cube.layer (Fin n) a) (fun P => bit (¬Changes S r P)) ≤ ε

def Missing (S : Finset (Sym n)) (W : ℝ) (x y : Fin n) (P : Finset (Fin n)) :=
  x ∉ P ∧ y ∉ P ∧ x ≠ y ∧ ¬∃ g ∈ ball S W, g x = y ∧ ∀ i ∈ P, g i = i

lemma missing (p : ¬Changes S W P) : ∃ x y, Missing S W x y P := by
  unfold Changes at p
  push Not at p
  obtain ⟨x,a,y,b,h⟩ := p
  have c : ¬∃ g ∈ ball S W, g x = y ∧ ∀ i ∈ P, g i = i := by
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

def test (h : Finset (Fin n) → Sym n) (D : Finset (Fin n)) (z : Fin 2 → Fin n) :=
  bit (h D (z 0) = z 1)

/-- A missing nonloop forces an error of at least 1/(4n) on the test
involving just x and y. -/
lemma missing_cost {μ : Law (ball S r)} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (e : Fixers S R u h) (a : (above u P).Nonempty) (m : Missing S (R+2*r) x y P) :
    1 ≤ 4*n * |Cube.avg (above u P) (MixedSmooth.inverseError μ ![x,y] (test h))| := by
  obtain ⟨hx,hy,hne,hm⟩ := m
  have b := (invariant a h).mass hx hy hne (fun p hp i hi => by
      obtain ⟨hc,hs⟩ := above_mem.mp (mem_product.mp hp).1
      exact readout_fixes e hc p.2 (hs hi))
    (fun p hp => readout_moves e (above_mem.mp (mem_product.mp hp).1).1 p.2)
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (neg_le_abs _)
  let ν := Law.uniform a
  suffices -ν.mean (MixedSmooth.inverseError μ ![x,y] (test h)) =
      (ν.independent (randomPerm n)).prob (fun p => readout h p.1 p.2 x = y) from this.ge
  rw [neg_eq_iff_eq_neg]
  change ν.mean _ = -(ν.mean _)
  rw [← map_neg]
  apply ν.congr
  intro D hD
  obtain ⟨hc,hs⟩ := above_mem.mp hD
  have g : μ.mean (fun v => test h (rename v⁻¹ D) (fun i => (v⁻¹) (![x,y] i))) = 0 := by
    refine Eq.trans ?_ (μ.const 0)
    apply μ.congr
    intro v hv
    exact bit_no fun p => hm ⟨_,readout_word e hc hr hR hv,readout_apply.mpr p,
      fun i hi => readout_fixes e hc v (hs hi)⟩
  rw [MixedSmooth.inverseError,g,zero_sub]
  apply congrArg Neg.neg
  apply (randomPerm n).congr
  intro v _
  exact congrArg bit (propext readout_apply.symm)

private lemma missing_price (hn : 10000 ≤ n) (hk : 5 ≤ k)
    (ratio : ((i:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    (n:ℝ)^2*((4*n)^2*((n:ℝ)^5*(precision n k + ((i:ℝ)/u)^(k-1)))) ≤
      ((n:ℝ)^35)⁻¹ := by
  have a : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have h : (1:ℝ) ≤ n := by linarith
  have p : precision n k ≤ ((n:ℝ)^50)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h (by omega : 50 ≤ 10*k))
  calc
    _ ≤ (n:ℝ)^2*((4*n)^2*((n:ℝ)^5*(((n:ℝ)^50)⁻¹ + ((n:ℝ)^50)⁻¹))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add p ratio) (by positivity)) (by positivity))
        (by positivity)
    _ = 32*(n:ℝ)^9*((n:ℝ)^50)⁻¹ := by ring
    _ ≤ _ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have lim : (32:ℝ) ≤ (n:ℝ)^6 :=
        (show (32:ℝ) ≤ n by linarith).trans (le_self_pow₀ h (by decide))
      linarith only [mul_le_mul_of_nonneg_right lim (by positivity : 0 ≤ (n:ℝ)^44)]

/-- Markov's inequality for the squared discrepancy, followed by a union
over all ordered pairs. The bound also covers the empty prefix. -/
theorem ordinary_square
    (hn : 10000 ≤ n) (hr : 0 ≤ r) (hk : 5 ≤ k)
    (hk' : k+2 ≤ n) (ν : Law (ball S r)) (hν : ν.Mixes (Tuples n k) (precision n k))
    (e : Fixers S (2*r) u h)
    (hi : i < u) (hu : u < n)
    (ratio : ((i:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    Ordinary S (2*r+2*r) i (((n:ℝ)^35)⁻¹) := by
  refine le_trans ?_ (missing_price hn hk ratio)
  apply ordinary_of_missing (by omega)
  intro x y
  have bound (D : Finset (Fin n)) (z : Fin 2 → Fin n) : |test h D z| ≤ 1 := by
    rw [test,abs_of_nonneg (bit_pos _)]
    exact bit_le _
  have q := (MixedSmooth.nested_smoothing (by omega : 16 ≤ n) hk' (by omega) hi hu
    (by omega : 1 ≤ k-1) (by omega : k-1+2 ≤ k+1) hν ![x,y] (test h) bound).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (sq_nonneg _))
  let theta := Law.uniform (layer_ready (show i ≤ n by omega))
  let f (P : Finset (Fin n)) := avg (above u P) (MixedSmooth.inverseError ν ![x,y] (test h))
  change theta.prob _ ≤ (4*n)^2*theta.mean (fun P => f P ^ 2)
  rw [← theta.scale]
  apply theta.mono
  intro P hP
  by_cases m : Missing S (2*r+2*r) x y P
  · rw [bit_yes m]
    have a : 1 ≤ 4*n * |f P| := missing_cost (μ:=ν) hr (by positivity) e
      (above_ready ((layer_mem.mp hP).le.trans hi.le) hu.le) m
    have b := pow_le_pow_left₀ zero_le_one a 2
    rw [one_pow,mul_pow,sq_abs] at b
    exact b
  rw [bit_no m]
  positivity

private lemma prefix_short (x : Tuples n t) (i : Fin t) :
    (prefixLetters x i).card < t := by
  have hs : (univ.filter (fun j : Fin t => j.val < i.val)) ⊆ univ.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro h
    subst j
    exact (lt_irrefl _) (mem_filter.mp hj).2
  have b := card_le_card hs
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
  rw [prefixLetters,card_map]
  exact lt_of_le_of_lt b (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) (by decide))

/-- Choose the target before routing either endpoint. -/
lemma good_prefix_target (x : Tuples n t)
    (h : ∀ i < t, Ordinary S W i ε) (small : (t:ℝ)*ε < 1) :
    ∃ z : Tuples n t, ∀ i, Changes S W (prefixLetters z i) := by
  let bad (i : Fin t) (v : Sym n) := ¬Changes S W (rename v (prefixLetters x i))
  have bound (i : Fin t) (_ : i ∈ univ) : (randomPerm n).prob (bad i) ≤ ε := by
    have c := h _ (prefix_short x i)
    rw [Ordinary,← rename_mean] at c
    exact c
  have p := (randomPerm n).union_bound univ bad (P:=fun v => ∃ i, bad i v)
    (fun _ _ e => e.elim (fun i hi => ⟨i,mem_univ _,hi⟩)) bound
  rw [card_univ,Fintype.card_fin] at p
  obtain ⟨v,_,e⟩ := (randomPerm n).avoid (p.trans_lt small)
  refine ⟨v • x,fun i => ?_⟩
  have a : prefixLetters (v • x) i = rename v (prefixLetters x i) := by
    rw [prefixLetters,prefixLetters,rename,map_map]
    rfl
  rw [a]
  exact by_contra (fun c => e ⟨i,c⟩)

/-- Once the first i letters match, move the next one without disturbing them. -/
lemma route_prefixes (x z : Tuples n t)
    (good : ∀ i, Changes S W (prefixLetters z i)) (hw : 0 ≤ W) :
    ∃ v ∈ ball S (t*W), v • x = z := by
  have build (a : ℕ) (ha : a ≤ t) :
      ∃ w ∈ ball S ((a:ℝ)*W), ∀ j : Fin t, j.val < a → w (x j) = z j := by
    induction a with
    | zero => exact ⟨1,one_ball _ _,fun j hj => False.elim ((Nat.not_lt_zero _) hj)⟩
    | succ a ih =>
      obtain ⟨w,hw',old⟩ := ih (by omega)
      let i : Fin t := ⟨a,ha⟩
      have out : w (x i) ∉ prefixLetters z i := by
        intro hm
        obtain ⟨j,hj,hj'⟩ := mem_map.mp hm
        have lt : j.val < i.val := (mem_filter.mp hj).2
        have eq : j = i := x.injective (w.injective ((old j lt).trans hj'))
        exact (ne_of_lt lt) (congrArg Fin.val eq)
      have fresh : z i ∉ prefixLetters z i := by
        intro hm
        obtain ⟨j,hj,hj'⟩ := mem_map.mp hm
        exact (ne_of_lt (mem_filter.mp hj).2) (congrArg Fin.val (z.injective hj'))
      obtain ⟨g,hg,move,fix⟩ := good i _ out _ fresh
      refine ⟨g*w,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul,add_comm]
        exact mem_ball_mul hw (by positivity) hg hw'
      intro j hj
      change g (w (x j)) = z j
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
      · rw [old j lt]
        exact fix _ (mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩)
      have q : j = i := Fin.ext eq
      rw [q]
      exact move
  obtain ⟨w,hw',endpoints⟩ := build t le_rfl
  exact ⟨w,hw',Function.Embedding.ext fun j => endpoints j j.isLt⟩

end MixedTransport

/-- Lemma 2.6. The generators need not be even. The small-support exit
contains every even permutation, while the other exit is transport at
the stated radius in the original generators. -/
theorem mixed_transport (hn : 10000 ≤ n) (hr : 0 ≤ r) (hk : 5 ≤ k) (hk' : k+2 ≤ n)
    (μ : Law (ball S r)) (l : μ.Mixes (Tuples n k) (precision n k))
    (htu : t ≤ u) (hu : u < n)
    (he : u*log (n:ℝ) < volume S r) (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    (∀ v : A n, v.val ∈ ball S ((n:ℝ)^21*(2*r))) ∨
      ∀ x y : Tuples n t, ∃ v ∈ ball S (8*t*r), v • x = y := by
  by_cases c : ∀ v : A n, v.val ∈ ball S ((n:ℝ)^21*(2*r))
  · exact .inl c
  obtain ⟨fixer,e⟩ := MixedTransport.large_fixers hn hr μ
    (MixedTransport.on_triples (by omega) (by omega) μ l) he c
  have all (j : ℕ) (hj : j < t) :
      MixedTransport.Ordinary S (2*r+2*r) j (((n:ℝ)^35)⁻¹) := by
    refine MixedTransport.ordinary_square hn hr hk hk' μ l e (hj.trans_le htu) hu (le_trans ?_ ratio)
    gcongr
  have a : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have tiny : (t:ℝ)*((n:ℝ)^35)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    exact (Nat.cast_lt.mpr (htu.trans_lt hu)).trans_le (le_self_pow₀ a (by decide))
  right
  intro X Y
  obtain ⟨z,hz⟩ := MixedTransport.good_prefix_target X all tiny
  obtain ⟨v,hv,ev⟩ := MixedTransport.route_prefixes X z hz (by positivity)
  obtain ⟨w,hw,ew⟩ := MixedTransport.route_prefixes Y z hz (by positivity)
  refine ⟨w⁻¹*v,?_,?_⟩
  · rw [show 8*(t:ℝ)*r = t*(2*r+2*r)+t*(2*r+2*r) by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv hw) hv
  rw [mul_smul,ev,←ew,inv_smul_smul]

#print axioms mixed_transport

end Babai.Alt.Reading
end
