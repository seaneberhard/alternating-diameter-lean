import Reduction.Sections

noncomputable section -- Babai.ZeroFill
/-! Extension by zero as a pushforward. Normalisations use counting measure. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

variable [Fintype X] [Fintype Y] {Z : Type*}

lemma marginal_comp (p : X → Y) (q : Y → Z) (f : X → ℝ) :
    marginal q (marginal p f) = marginal (q ∘ p) f := by
  classical
  funext z
  simp only [marginal,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [bit,ite_mul,mul_ite]

omit [Fintype Y] in
lemma marginal_zero (p : X → Y) : marginal p 0 = 0 := by
  funext y
  simp [marginal]

omit [Fintype Y] in
lemma marginal_inj {p : X → Y} (h : Function.Injective p) (f : X → ℝ) (x : X) :
    marginal p f (p x) = f x := by
  classical
  simp [marginal,h.eq_iff,bit,ite_mul]

lemma energy_marginal {p : X → Y} (h : Function.Injective p) (f : X → ℝ) :
    energy (marginal p f) = energy f := by
  rw [← pairing_self,marginal_test,funext (marginal_inj h f),pairing_self]

lemma marginal_row (p : Y → Z) (f : X × Y → ℝ) (x : X) (z : Z) :
    marginal (Prod.map id p) f (x,z) = marginal p (fun y => f (x,y)) z := by
  classical
  unfold marginal
  rw [Fintype.sum_prod_type,sum_eq_single x]
  · simp
  · intro a _ ne
    simp [bit,ne]
  · simp

lemma energy_rows (f : X × Y → ℝ) : energy f = ∑ x, energy (fun y => f (x,y)) := by
  exact Fintype.sum_prod_type _

end Babai
end

noncomputable section -- Babai.Split
/-! Cutting the tuple after p places, filling intersecting pairs by zero.
Arbitrary one-coordinate deletions of the suffix are allowed. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n i j k t q m : ℕ} {S B C : Finset (A n)} {r s a b ε : ℝ}
  {μ : Law B} {ν : Law C}

variable {p : ℕ}

def cut (p q : ℕ) (x : Tuples n (p+q)) : Tuples n p × Tuples n q :=
  (face (Fin.castAddEmb q) x, face (Fin.natAddEmb p) x)

lemma cut_inj (p q : ℕ) : Function.Injective (cut (n:=n) p q) := by
  intro x y h
  apply Function.Embedding.ext
  apply Fin.addCases
  · intro i
    exact DFunLike.congr_fun (congrArg Prod.fst h) i
  · intro i
    exact DFunLike.congr_fun (congrArg Prod.snd h) i

lemma cut_action (p q : ℕ) (g : A n) (x : Tuples n (p+q)) :
    cut p q (g • x) = g • cut p q x := rfl

def keep (p : ℕ) (e : Fin i ↪ Fin q) : Fin (p+i) ↪ Fin (p+q) :=
  (finSumFinEquiv.symm.toEmbedding.trans
    ((Function.Embedding.refl (Fin p)).sumMap e)).trans finSumFinEquiv.toEmbedding

lemma cut_keep (e : Fin i ↪ Fin q) :
    Prod.map id (face e) ∘ (cut (n:=n) p q) = cut p i ∘ face (keep p e) := by
  funext x
  apply Prod.ext
  · apply Function.Embedding.ext
    intro a
    simp [cut,face,keep]
  · apply Function.Embedding.ext
    intro a
    simp [cut,face,keep]

lemma Harmonic.rows {f : Tuples n (p+q) → ℝ} (hf : Harmonic f) (P : Tuples n p) :
    Harmonic (fun y => Babai.marginal (cut p q) f (P,y)) := by
  intro i hi e
  funext z
  rw [← marginal_row,marginal_comp,cut_keep,← marginal_comp,hf _ (by omega),marginal_zero]
  rfl

/-- Disjointness is handled by zero extension, so one may work
on the unrestricted product of the two tuple spaces. -/
theorem layer_of_rows
    (h : ∀ f : Tuples n p × Tuples n q → ℝ,
      (∀ P, Harmonic (fun y => f (P,y))) → energy (μ.act f) ≤ a * energy f) :
    OnLayer μ (p+q) a := by
  intro f hf
  have d := h _ hf.rows
  rw [μ.act_marginal (cut_action p q),energy_marginal (cut_inj _ _),
    energy_marginal (cut_inj _ _)] at d
  exact d

end Babai.Alt
end

noncomputable section -- Babai.Padded
/-! Zero extension of a harmonic function on injective tuples is harmonic
in every single argument on the unrestricted cartesian product. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n j k q p m h b : ℕ} {u : Tuples n q → ℝ}
  {I J : Type} [Fintype I] [Fintype J]

def showTuple (x : Tuples n q) : Fin q → Fin n := x

lemma showTuple_inj : Function.Injective (showTuple (n:=n) (q:=q)) :=
  Function.Embedding.coe_injective

def padded (u : Tuples n q → ℝ) := Babai.marginal showTuple u

lemma energy_padded (u : Tuples n q → ℝ) : energy (padded u) = energy u :=
  energy_marginal showTuple_inj _

lemma padded_at (u : Tuples n q → ℝ) (x : Tuples n q) : padded u x = u x :=
  marginal_inj showTuple_inj _ _

lemma padded_bad (u : Tuples n q → ℝ) (x : Fin q → Fin n)
    (h : ¬ Function.Injective x) : padded u x = 0 := by
  apply sum_eq_zero
  intro y _
  have ne : showTuple y ≠ x := by
    rintro rfl
    exact h y.injective
  rw [bit_no ne,zero_mul]

lemma Harmonic.forget (hu : Harmonic u) (e : Fin j ↪ Fin q) (hj : j+1 = q) :
    Babai.marginal (fun x : Fin q → Fin n => x ∘ e) (padded u) = 0 := by
  have eq : (fun x : Fin q → Fin n => x ∘ e) ∘ showTuple = showTuple ∘ (face (n:=n) e) := rfl
  rw [padded,marginal_comp,eq,← marginal_comp,hu _ hj,marginal_zero]

lemma Harmonic.vary (hu : Harmonic u) (i : Fin q) (z : Fin n → Fin q → Fin n)
    (val : ∀ a, z a i = a) (other : ∀ a b j, j ≠ i → z a j = z b j) :
    ∑ a, padded u (z a) = 0 := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => simp
    | inr h =>
      obtain ⟨a₀⟩ := h
      let e := i.succAboveEmb
      let w := z a₀ ∘ e
      have eq := congrFun (hu.forget e rfl) w
      change ∑ x : Fin (q+1) → Fin n, bit (x ∘ e = w) * padded u x = 0 at eq
      have s : ∑ x : Fin (q+1) → Fin n with x ∘ e = w, padded u x = 0 := by
        simpa only [bit,ite_mul,one_mul,zero_mul,sum_filter] using eq
      rw [← s]
      apply sum_bij (fun a _ => z a)
      · intro a _
        exact mem_filter.mpr ⟨mem_univ _,funext fun j => other a a₀ _ (i.ne_succAbove j).symm⟩
      · intro a _ b _ g
        exact (val a).symm.trans ((congrFun g i).trans (val b))
      · intro x hx
        refine ⟨x i,mem_univ _,?_⟩
        funext j
        by_cases t : j = i
        · rw [t,val]
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq t
        exact (other _ a₀ _ t).trans (congrFun (mem_filter.mp hx).2 k).symm
      · exact fun _ _ => rfl

end Babai.Alt
end

noncomputable section -- Babai.Shearer
/-! Shearer's inequality for nonuniform observations. Induction adds one
variable and charges its conditional entropy to each containing set. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
open Classical
variable {I J : Type*} (μ : Law B)

private lemma one_step [DecidableEq I] (z : I → G → X) (s r : Finset I) (i : I) :
    μ.info (seen z (s ∩ r)) + bit (i ∈ r)*μ.given (seen z s) (z i) ≤
      μ.info (seen z (insert i s ∩ r)) := by
  by_cases h : i ∈ r
  · have e : insert i s ∩ r = insert i (s ∩ r) := by
      ext x
      by_cases a : x = i <;> simp [a,h]
    rw [e,info_insert,bit_yes h,one_mul]
    exact add_le_add_right (μ.given_mono _ _ _
      (fun _ _ _ _ => seen_sub inter_subset_left)) _
  have e : insert i s ∩ r = s ∩ r := by
    ext x
    by_cases a : x = i <;> simp [a,h]
  rw [e,bit_no h,zero_mul,add_zero]

theorem shearer [DecidableEq I] (z : I → G → X) (s : Finset I) (D : Finset J)
    (r : J → Finset I)
    (h : ∀ i ∈ s, c ≤ ∑ j ∈ D, bit (i ∈ r j)) :
    c * μ.info (seen z s) ≤ ∑ j ∈ D, μ.info (seen z (s ∩ r j)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [seen_empty,mul_zero]
    exact sum_nonneg fun _ _ => μ.info_nonneg _
  | @insert i s hi ih =>
    rw [info_insert,mul_add]
    have e := mul_le_mul_of_nonneg_right (h _ (mem_insert_self _ _))
      (μ.given_nonneg (seen z s) (z i))
    rw [sum_mul] at e
    refine (add_le_add (ih (fun _ hx => h _ (mem_insert_of_mem hx))) e).trans ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => μ.one_step z _ _ _

/-- Abstract form for a family of projections of the whole sample. -/
theorem projection_cover [Fintype I] [DecidableEq I] (z : I → G → X)
    (D : Finset J) (r : J → Finset I) (proj : J → G → Y)
    (inj : ∀ x ∈ B, ∀ y ∈ B, (∀ i, z i x = z i y) → x = y)
    (same : ∀ j ∈ D, ∀ x ∈ B, ∀ y ∈ B, proj j x = proj j y ↔
        ∀ i ∈ r j, z i x = z i y)
    (h : ∀ i, c ≤ ∑ j ∈ D, bit (i ∈ r j)) :
    c * μ.info id ≤ ∑ j ∈ D, μ.info (proj j) := by
  have e : μ.info (seen z univ) = μ.info id := by
    apply μ.info_eq
    intro x hx y hy
    simp only [seen_eq,mem_univ,forall_const,id_eq]
    exact ⟨inj x hx y hy,by rintro rfl _;rfl⟩
  rw [← e]
  refine (μ.shearer z univ D r (fun i _ => h i)).trans_eq ?_
  refine sum_congr rfl (fun j hj => ?_)
  rw [univ_inter]
  exact (μ.info_eq (fun x hx y hy => (same j hj x hx y hy).trans seen_eq.symm)).symm

end Law
end Babai
end

noncomputable section -- Babai.DoubleCover
/-! A weighted double-cover inequality for arbitrary finite samples.
Apply Shearer to the sample tilted by the absolute integrand. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

open Classical
variable {I J : Type*} [Fintype Y]

private lemma factor_loss (μ : Law B) (f : G → Y) (u : Y → ℝ)
    (norm : energy u ≤ 1) (support : ∀ x ∈ B, 0 < μ.weight x → |u (f x)| ≠ 0) :
    μ.info f + 2*μ.mean (fun x => log |u (f x)|) ≤ 0 := by
  have h := μ.log_loss f (D:=univ) (fun _ _ => mem_univ _)
    (fun a => u a ^ 2) (fun _ _ => sq_nonneg _)
    (fun a _ p => by
      obtain ⟨x,hx,q,rfl⟩ := μ.mass_hit _ p
      exact sq_pos_of_ne_zero (abs_ne_zero.mp (support x hx q))) norm
  simpa only [log_pow,log_abs,Nat.cast_ofNat,μ.scale] using h

theorem double_cover [Fintype I] [DecidableEq I] (z : I → G → X)
    (D : Finset J) (r : J → Finset I) (proj : J → G → Y)
    (inj : ∀ x ∈ B, ∀ y ∈ B, (∀ i, z i x = z i y) → x = y)
    (same : ∀ j ∈ D, ∀ x ∈ B, ∀ y ∈ B, proj j x = proj j y ↔
        ∀ i ∈ r j, z i x = z i y)
    (h : ∀ i, 2 ≤ ∑ j ∈ D, bit (i ∈ r j))
    (u : Y → ℝ) (norm : energy u ≤ 1) :
    |∑ x ∈ B, ∏ j ∈ D, u (proj j x)| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_prod]
  let U (x : G) := ∏ j ∈ D, |u (proj j x)|
  let s := ∑ x ∈ B, U x
  have nn : ∀ x ∈ B, 0 ≤ U x := fun _ _ => prod_nonneg (fun _ _ => abs_nonneg _)
  by_cases hp : 0 < s
  swap
  · exact (not_lt.mp hp).trans zero_le_one
  let μ := Law.tilt nn (show ∑ x ∈ B, U x = s from rfl) hp
  have p (x : G) (hx : x ∈ B) (q : 0 < μ.weight x) :
      ∀ j ∈ D, |u (proj j x)| ≠ 0 := prod_ne_zero_iff.mp (Law.tilt_pos hx q).ne'
  have e := Law.tilt_eq nn (show ∑ x ∈ B, U x = s from rfl) hp
  change μ.info id + μ.mean (fun x => log (U x)) = log s at e
  have fact (j : J) (hj : j ∈ D) :=
    factor_loss μ (proj j) u norm (fun x hx q => p x hx q j hj)
  have g := sum_le_sum fact
  rw [sum_add_distrib,← mul_sum,sum_const_zero,
    ← μ.linear_sum D (fun j x => log |u (proj j x)|)] at g
  have q := μ.congr_pos (f:=fun x => log (U x)) fun x hx t => log_prod (p x hx t)
  rw [q] at e
  apply (log_nonpos_iff hp.le).mp
  linarith only [e,g,μ.projection_cover z D r proj inj same h]

end Babai
end

noncomputable section -- Babai.Deletion
/-! An injective assignment split according to a distinguished letter. -/

open Finset
namespace Babai.Deletion
open Classical
variable {I L : Type} {i : I}

abbrev Rest (i : I) := {j : I // j ≠ i}

def put (i : I) (x : Rest i → L) (a : L) (j : I) : L :=
  if h : j = i then a else x ⟨j,h⟩

@[simp] lemma put_self (x : Rest i → L) (a : L) : put i x a i = a := by simp [put]

lemma put_other {j : I} (h : j ≠ i) (x : Rest i → L) (a : L) :
    put i x a j = x ⟨j,h⟩ := by simp [put,h]

lemma put_rest (x : Rest i → L) (a : L) (j : Rest i) :
    put i x a j.val = x j := put_other j.2 _ _

def drop (i : I) (x : I ↪ L) : Rest i ↪ L :=
  (Function.Embedding.subtype (fun j => j ≠ i)).trans x

lemma recover (i : I) (x : I ↪ L) : put i (drop i x) (x i) = x := by
  ext j
  by_cases h : j = i
  · rw [h,put_self]
  rw [put_other h]
  rfl

lemma put_inj (x : Rest i ↪ L) {a : L} (ha : a ∉ Set.range x) :
    Function.Injective (put i x a) := by
  intro j k e
  by_cases hj : j = i
  · by_cases hk : k = i
    · exact hj.trans hk.symm
    rw [hj,put_self,put_other hk] at e
    exact (ha ⟨_,e.symm⟩).elim
  by_cases hk : k = i
  · rw [hk,put_self,put_other hj] at e
    exact (ha ⟨_,e⟩).elim
  rw [put_other hj,put_other hk] at e
  exact congrArg Subtype.val (x.injective e)

variable [Fintype I] [Fintype L]

lemma sum_insert (i : I) (f : (I → L) → ℝ) :
    ∑ x : I ↪ L, f x =
      ∑ y : Rest i ↪ L, ∑ a : L with a ∉ Set.range y, f (put i y a) := by
  rw [sum_sigma' (σ:=fun _ => L)]
  apply sum_bij (fun x _ => ⟨drop i x,x i⟩)
  · intro x _
    refine mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rintro ⟨j,e⟩
    exact j.2 (x.injective e)
  · intro x _ y _ he
    have h : drop i x = drop i y ∧ x i = y i := by simpa using he
    exact Function.Embedding.coe_injective ((recover i x).symm.trans
      (by rw [h.1,h.2,recover]))
  · rintro ⟨y,a⟩ hy
    have ha : a ∉ Set.range y := (mem_filter.mp (mem_sigma.mp hy).2).2
    let x : I ↪ L := ⟨_,put_inj y ha⟩
    refine ⟨x,mem_univ _,?_⟩
    have e : drop i x = y := Function.Embedding.ext (put_rest y a)
    have g : x i = a := put_self _ _
    rw [e,g]
  · intro x _
    exact congrArg f (recover i x).symm

lemma remove (i : I) (f : (I → L) → ℝ)
    (zero : ∀ y : Rest i ↪ L, ∑ a : L, f (put i y a) = 0) :
    ∑ x : I ↪ L, f x =
      - ∑ k : Rest i, ∑ x : Rest i ↪ L, f (x ∘ put i id k) := by
  rw [sum_insert i f,sum_comm (s:=univ) (t:=univ) (f:=fun k (x : Rest i ↪ L) =>
    f (x ∘ put i id k)),← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  have e : ∑ a : L with a ∈ Set.range x, f (put i x a) =
      ∑ k : Rest i, f (x ∘ put i id k) := by
    symm
    apply sum_bij (fun k _ => x k)
    · exact fun k _ => mem_filter.mpr ⟨mem_univ _,⟨k,rfl⟩⟩
    · exact fun _ _ _ _ h => x.injective h
    · intro a ha
      obtain ⟨k,rfl⟩ := (mem_filter.mp ha).2
      exact ⟨k,mem_univ _,rfl⟩
    intro k _
    apply congrArg f
    ext j
    by_cases h : j = i
    · simp [h]
    simp [put_other h]
  rw [← e,eq_neg_iff_add_eq_zero,add_comm,sum_filter_add_sum_filter_not,zero]

end Babai.Deletion
end

noncomputable section -- Babai.Incidence
/-! Products along incidence maps. The maps need not be injective,
so identifying two letters leaves the class of integrands unchanged. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n j k q p m h b : ℕ} {u : Tuples n q → ℝ}
  {I J : Type} [Fintype I] [Fintype J]

namespace Incidence
open Deletion
variable (a : J → Fin q → I) (i : I)

def letters (j : J) : Finset I := univ.image (a j)

omit [Fintype I] [Fintype J] in
lemma mem_letters (j : J) : i ∈ letters a j ↔ ∃ k, a j k = i := by
  simp [letters]

def covers : Prop := ∀ i, ∃ j, i ∈ letters a j

def form (u : Tuples n q → ℝ) (x : I → Fin n) :=
  ∏ j, padded u (x ∘ a j)

lemma regular (h : ∀ i, 2 ≤ ∑ j, bit (i ∈ letters a j)) (norm : energy u ≤ 1) :
    |∑ x : I ↪ Fin n, form a u x| ≤ 1 := by
  refine double_cover (B:=univ) (fun i (x : I ↪ Fin n) => x i)
    univ (letters a) (fun j x => x ∘ a j)
    (fun _ _ _ _ => Function.Embedding.ext) ?_ h (padded u)
    ((energy_padded u).le.trans norm)
  intro j _ x _ y _
  constructor
  · intro e k hk
    obtain ⟨l,rfl⟩ := (mem_letters _ _ _).mp hk
    exact congrFun e l
  exact fun e => funext fun l => e _ ((mem_letters _ _ _).mpr ⟨l,rfl⟩)

omit [Fintype I] in
lemma singleton (h : covers a) (bad : ¬∀ i, 2 ≤ ∑ j, bit (i ∈ letters a j)) :
    ∃ i j, i ∈ letters a j ∧ ∀ k, k ≠ j → i ∉ letters a k := by
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  obtain ⟨j,hj⟩ := h i
  refine ⟨i,j,hj,?_⟩
  intro k ne hk
  have b := sum_le_sum_of_subset_of_nonneg (s:={k,j}) (t:=univ) (f:=fun l => bit (i ∈ letters a l))
    (subset_univ _) (fun _ _ _ => bit_pos _)
  simp only [Finset.sum_insert (notMem_singleton.mpr ne),sum_singleton,bit_yes hj,bit_yes hk] at b
  linarith

omit [Fintype I] in
lemma cancel (hu : Harmonic u) {j : J} (hit : i ∈ letters a j)
    (unique : ∀ k, k ≠ j → i ∉ letters a k) (x : Rest i ↪ Fin n) :
    ∑ y, form a u (put i x y) = 0 := by
  obtain ⟨k,hk⟩ := (mem_letters _ _ _).mp hit
  have z : ∑ y, padded u (put i x y ∘ a j) = 0 := by
    by_cases inj : Function.Injective (a j)
    · apply hu.vary k
      · intro y
        simp [hk]
      intro y t l hl
      have he : a j l ≠ i := by rw [← hk];exact inj.ne hl
      simp [put_other he]
    exact sum_eq_zero fun _ _ => padded_bad _ _
      (fun e => inj (Function.Injective.of_comp e))
  let f (y : Fin n) (l : J) := padded u (put i x y ∘ a l)
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => simp
  | inr h =>
    obtain ⟨d⟩ := h
    have e (y : Fin n) : form a u (put i x y) = f y j * ∏ l ∈ univ.erase j, f d l := by
      change ∏ l, f y l = _
      rw [← mul_prod_erase _ (f y) (mem_univ j)]
      congr 1
      apply prod_congr rfl
      intro l hl
      apply congrArg (padded u)
      funext t
      have he : a l t ≠ i := fun eq => unique _ (mem_erase.mp hl).1
        ((mem_letters _ _ _).mpr ⟨_,eq⟩)
      simp [put_other he]
    simp_rw [e,← sum_mul]
    rw [show ∑ y, f y j = 0 from z,zero_mul]

omit [Fintype I] [Fintype J] in
lemma collapse (h : covers a) (r : Rest i) :
    covers (fun j => put i id r ∘ a j) := by
  intro s
  obtain ⟨j,hj⟩ := h s.val
  obtain ⟨k,hk⟩ := (mem_letters _ _ _).mp hj
  refine ⟨j,(mem_letters _ _ _).mpr ⟨k,?_⟩⟩
  rw [Function.comp_apply,hk,put_rest]
  rfl

/-- A signed product over all injective assignments of its distinct
variables, with no bound on the number of factors. Singleton variables
are eliminated recursively. No permutation Möbius formula is needed. -/
theorem signed (hu : Harmonic u) (norm : energy u ≤ 1) (h : covers a) :
    |∑ x : I ↪ Fin n, form a u x| ≤ ((Fintype.card I).factorial : ℝ) := by
  generalize hd : Fintype.card I = d
  induction d generalizing I with
  | zero =>
    have no := Fintype.card_eq_zero_iff.mp hd
    simpa only [Nat.factorial_zero,Nat.cast_one] using
      regular a (fun i => isEmptyElim i) norm
  | succ d ih =>
    by_cases good : ∀ i, 2 ≤ ∑ j, bit (i ∈ letters a j)
    · exact (regular a good norm).trans (Nat.one_le_cast.mpr (Nat.factorial_pos _))
    obtain ⟨i,j,hit,uniq⟩ := singleton a h good
    have sz : Fintype.card (Rest i) = d := by
      unfold Rest
      rw [Fintype.card_subtype_compl (fun x => x = i),hd]
      simp
    rw [remove i (form a u) (cancel a i hu hit uniq),abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have part (r : Rest i) (_ : r ∈ univ) :
        |∑ x : Rest i ↪ Fin n, form a u (x ∘ put i id r)| ≤ (d.factorial:ℝ) :=
      ih (fun j => put i id r ∘ a j) (collapse a i h r) sz
    refine (sum_le_sum part).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,sz,Nat.factorial_succ,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

end Incidence
end Babai.Alt
end

noncomputable section -- Babai.Shape
/-! A shape describes the equality pattern of two tuples.
Only a cover by the shapes will be needed. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

abbrev Shape (q h : ℕ) := Tuples h q × Tuples h q

def Full (s : Shape q h) : Prop :=
  ∀ i, (∃ j, s.1 j = i) ∨ (∃ j, s.2 j = i)

def shapes (q h : ℕ) := univ.filter (fun s : Shape q h => Full s)

def pairAt (s : Shape q h) (x : Tuples n h) := (face s.1 x, face s.2 x)

lemma pairAt_action (s : Shape q h) (g : A n) (x : Tuples n h) :
    pairAt s (g • x) = g • pairAt s x := rfl

lemma Full.inj {s : Shape q h} (hs : Full s) :
    Function.Injective (pairAt (n:=n) s) := by
  intro x y he
  apply Function.Embedding.ext
  intro i
  rcases hs i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact DFunLike.congr_fun (congrArg Prod.fst he) j
  exact DFunLike.congr_fun (congrArg Prod.snd he) j

lemma shape_exists (x y : Tuples n q) :
    ∃ h ∈ Icc q (2*q), ∃ s ∈ shapes q h, ∃ z : Tuples n h, pairAt s z = (x,y) := by
  let X := univ.image x
  let Y := univ.image y
  let U := X ∪ Y
  have cx : X.card = q := by simp [X,card_image_of_injective _ x.injective]
  have cy : Y.card = q := by simp [Y,card_image_of_injective _ y.injective]
  have ql : q ≤ U.card := cx.ge.trans (card_le_card subset_union_left)
  have qu : U.card ≤ 2*q := (card_union_le X Y).trans (by omega)
  let e := U.equivFin.symm
  let z : Tuples n U.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  have l (i : Fin q) : x i ∈ U := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have r (i : Fin q) : y i ∈ U := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  let a : Tuples U.card q :=
    ⟨fun i => e.symm ⟨x i,l i⟩,fun _ _ g => x.injective (congrArg Subtype.val (e.symm.injective g))⟩
  let b : Tuples U.card q :=
    ⟨fun i => e.symm ⟨y i,r i⟩,fun _ _ g => y.injective (congrArg Subtype.val (e.symm.injective g))⟩
  have ax (i : Fin q) : z (a i) = x i := congrArg Subtype.val (e.apply_symm_apply ⟨x i,l i⟩)
  have by' (i : Fin q) : z (b i) = y i := congrArg Subtype.val (e.apply_symm_apply ⟨y i,r i⟩)
  refine ⟨U.card,mem_Icc.mpr ⟨ql,qu⟩,(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,z,
    Prod.ext (Function.Embedding.ext ax) (Function.Embedding.ext by')⟩
  intro i
  have hi : z i ∈ U := (e i).2
  rcases mem_union.mp hi with h|h
  · obtain ⟨j,_,hj⟩ := mem_image.mp h
    exact Or.inl ⟨j,z.injective ((ax j).trans hj)⟩
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  exact Or.inr ⟨j,z.injective ((by' j).trans hj)⟩

def tensor (s : Shape q h) (u : Tuples n q → ℝ) (x : Tuples n h) :=
  u (face s.1 x) * u (face s.2 x)

lemma tensor_abs {s : Shape q h} (hu : ∀ x, |u x| ≤ a) (x : Tuples n h) :
    |tensor s u x| ≤ a^2 := by
  rw [tensor,abs_mul,sq]
  exact mul_le_mul (hu _) (hu _) (abs_nonneg _) ((abs_nonneg _).trans (hu (face s.1 x)))

private def chooseSide (s : Shape q h) (j : Bool) := if j then s.1 else s.2

private lemma full_side {s : Shape q h} (hs : Full s) (i : Fin h) :
    ∃ j k, chooseSide s j k = i := by
  rcases hs i with ⟨k,e⟩|⟨k,e⟩
  · exact ⟨true,k,e⟩
  exact ⟨false,k,e⟩

theorem tensor_signed {s : Shape q h} {t : Shape h b} (hs : Full s) (ht : Full t)
    (hu : Harmonic u) (norm : energy u ≤ 1) :
    |∑ z, tensor t (tensor s u) z| ≤ (b.factorial:ℝ) := by
  let a (j : Bool × Bool) (l : Fin q) := chooseSide t j.1 (chooseSide s j.2 l)
  have cov : Incidence.covers a := by
    intro i
    obtain ⟨j,k,hk⟩ := full_side ht i
    obtain ⟨l,m,hm⟩ := full_side hs k
    refine ⟨(j,l),(Incidence.mem_letters _ _ _).mpr ⟨m,?_⟩⟩
    simp only [a,hm,hk]
  have e (z : Tuples n b) : tensor t (tensor s u) z = Incidence.form a u z := by
    rw [Incidence.form,Fintype.prod_prod_type]
    simp only [Fintype.prod_bool]
    unfold tensor
    simp_rw [← padded_at u]
    rfl
  simp_rw [e]
  simpa only [Fintype.card_fin] using Incidence.signed a hu norm cov

end Babai.Alt
end

noncomputable section -- Babai.ShapeBound
/-! A cover by equality patterns and the exact pullback norm on a shape. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

def countShapes (q : ℕ) : ℝ := (q+1:ℝ)*(2*(q:ℝ))^(2*q)

lemma shape_card (hh : h ≤ 2*q) : ((shapes q h).card:ℝ) ≤ (2*(q:ℝ))^(2*q) := by
  have t : Fintype.card (Tuples h q) ≤ (2*q)^q := by
    rw [tuple_card]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hh _)
  have b : (shapes q h).card ≤ (2*q)^(2*q) := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul t t).trans_eq (by rw [← pow_add,← two_mul])
  exact_mod_cast b

lemma shape_sum (f : Tuples n q × Tuples n q → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hc : 0 ≤ c)
    (hs : ∀ h, q ≤ h → h ≤ 2*q → ∀ s : Shape q h, Full s →
      ∑ z, f (pairAt s z) ≤ c) :
    ∑ x, f x ≤ countShapes q * c := by
  let D := (Icc q (2*q)).sigma (fun h => (shapes q h) ×ˢ (univ : Finset (Tuples n h)))
  let g (x : Σ h, Shape q h × Tuples n h) := pairAt x.2.1 x.2.2
  have cov : D.image g = univ := by
    apply eq_univ_of_forall
    rintro ⟨x,y⟩
    obtain ⟨h,hh,s,hs,z,hz⟩ := shape_exists x y
    exact mem_image.mpr ⟨⟨h,s,z⟩,mem_sigma.mpr ⟨hh,mem_product.mpr ⟨hs,mem_univ _⟩⟩,hz⟩
  rw [← cov]
  refine (sum_image_le_of_nonneg (fun x _ => hn x)).trans ?_
  unfold D
  rw [sum_sigma]
  have card : ((Icc q (2*q)).card:ℝ) = q+1 := by
    rw [Nat.card_Icc,show 2*q+1-q=q+1 by omega]
    push_cast
    rfl
  rw [countShapes,mul_assoc,← card,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨lo,hi⟩ := mem_Icc.mp hh
  rw [sum_product]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (shape_card hi) hc)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun s hs' => hs _ lo hi s (mem_filter.mp hs').2

def slots (n q : ℕ) : ℝ := (n.descFactorial q:ℝ)

lemma slots_card (n q : ℕ) : (Fintype.card (Tuples n q):ℝ) = slots n q := by
  rw [tuple_card,slots]

lemma slots_pos (hq : q ≤ n) : 0 < slots n q := by
  have : Nonempty (Tuples n q) := ⟨Fin.castLEEmb hq⟩
  rw [← slots_card]
  exact Nat.cast_pos.mpr Fintype.card_pos

lemma slots_le (n q : ℕ) : slots n q ≤ (n:ℝ)^q := by
  unfold slots
  exact_mod_cast Nat.descFactorial_le_pow n q

lemma slots_pow (hq : 2*q ≤ n) : ((n:ℝ)/2)^q ≤ slots n q := by
  have l : (n:ℝ)/2 ≤ ((n+1-q:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact_mod_cast (show n ≤ (n+1-q)*2 by omega)
  refine (pow_le_pow_left₀ (by positivity) l _).trans ?_
  unfold slots
  exact_mod_cast Nat.pow_sub_le_descFactorial n q

lemma face_energy (hn : h+2 ≤ n) (e : Fin q ↪ Fin h) (u : Tuples n q → ℝ) :
    (slots n h)⁻¹ * ∑ z, u (face e z)^2 = (slots n q)⁻¹ * energy u := by
  have le : q ≤ h := by simpa using Fintype.card_le_of_embedding e
  have : Nonempty (Tuples n h) := ⟨Fin.castLEEmb (by omega)⟩
  have t := transitive (n:=n) (k:=q) (by omega)
  have ht := @unif_quotient (A n) (Tuples n q) (Tuples n h) _ _ _ _ _ _ _ t
    (face e) (face_action e) (fun t => u t^2)
  simpa only [unif,slots_card,energy] using ht

lemma pair_energy (hn : h+2 ≤ n) (s : Shape q h) (u : Tuples n q → ℝ) :
    ∑ z, |u (face s.1 z) * u (face s.2 z)| ≤
      slots n h * ((slots n q)⁻¹ * energy u) := by
  apply (inv_mul_le_iff₀ (slots_pos (show h ≤ n by omega))).mp
  have w := slots_pos (show h ≤ n by omega)
  have e : ∑ z, |u (face s.1 z) * u (face s.2 z)| ≤
      ∑ z, (u (face s.1 z)^2 + u (face s.2 z)^2)*(2:ℝ)⁻¹ := by
    refine sum_le_sum fun z _ => ?_
    rw [abs_mul]
    nlinarith only [sq_nonneg (|u (face s.1 z)| - |u (face s.2 z)|),
      sq_abs (u (face s.1 z)),sq_abs (u (face s.2 z))]
  refine (mul_le_mul_of_nonneg_left e (inv_nonneg.mpr w.le)).trans_eq ?_
  rw [← sum_mul,sum_add_distrib,← mul_assoc,mul_add,face_energy hn,face_energy hn]
  ring

end Babai.Alt
end
