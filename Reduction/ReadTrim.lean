import Reduction.ReadSlice

/-! §3, pruning the first cubic witness. We work on ordered injective
tuples up to the last step, then extend both predicates by false to
all lists. The collision error multiplies the density. -/

noncomputable section
open Real Finset Classical Vtlean.NonVN
namespace Babai.Alt.Reading
open Slot
variable {n a t : ℕ} {S : Finset (A n)} {r ε H p u : ℝ}

/-- The data used by both random array constructions in §4. -/
structure Trimmed [NeZero n] (S : Finset (A n)) (r : ℝ)
    (Rminus Rplus : Listing n a → Prop) (d : ℝ) : Prop where
  density : (flat (Listing n a)).prob Rminus = d / n
  fibre : ∀ (i : Fin a) (x : Listing n a),
    ((univ.filter (fun y => Rplus (Function.update x i y))).card : ℝ) ≤ 30*d
  sub : ∀ x, Rminus x → Rplus x
  move : ∀ w ∈ ball S (3*r), ∀ x, Rminus x → Rplus (fun i => w.val (x i))
  inj : ∀ x, Rplus x → Function.Injective x
  lower : 1/30 ≤ d
  upper : d ≤ (n:ℝ)/10^12

namespace Pruning

def asList (x : Tuples n a) : Listing n a := fun i => x i

def extendRel (R : Tuples n a → Prop) (x : Listing n a) : Prop :=
  ∃ y, asList y = x ∧ R y

lemma extend_injective {R : Tuples n a → Prop} {x : Listing n a} (h : extendRel R x) :
    Function.Injective x := by
  obtain ⟨y,rfl,_⟩ := h
  exact y.injective

lemma extend_density [NeZero n] [Nonempty (Tuples n a)] (R : Tuples n a → Prop) :
    (flat (Listing n a)).prob (extendRel R) =
      (flat (Listing n a)).prob (fun x => Function.Injective x) *
      (flat (Tuples n a)).prob R := by
  have inj : Function.Injective (asList (n:=n) (a:=a)) := by
    intro x y h
    exact Function.Embedding.ext (fun i => congrFun h i)
  have all : (univ.filter (fun x : Listing n a => Function.Injective x)) =
      univ.image (asList (n:=n) (a:=a)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · exact fun h => ⟨⟨x,h⟩,rfl⟩
    rintro ⟨y,rfl⟩
    exact y.injective
  have part : univ.filter (extendRel R) = (univ.filter R).image asList := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image,extendRel]
    exact ⟨fun ⟨y,h,g⟩ => ⟨y,g,h⟩,fun ⟨y,g,h⟩ => ⟨y,h,g⟩⟩
  have cp : 0 < (Fintype.card (Tuples n a):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cq : 0 < (Fintype.card (Listing n a):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [flat_count,flat_count,flat_count,part,all,
    card_image_of_injective _ inj,card_image_of_injective _ inj,card_univ]
  field_simp

def minus (f : Tuples n (t+1) → ℝ) (u p : ℝ) (x : Tuples n (t+1)) : Prop :=
  u ≤ f x ∧ ∀ i, sliceMean i (softFourth f u) (sliceDrop i x) ≤ 5*p

def plus (f : Tuples n (t+1) → ℝ) (u p : ℝ) (x : Tuples n (t+1)) : Prop :=
  4/5*u ≤ f x ∧ ∀ i, sliceMean i (softFourth f u) (sliceDrop i x) ≤ 6*p

variable [Nonempty (Tuples n (t+1))] {f : Tuples n (t+1) → ℝ}

lemma minus_sub (h : CubicWitness S r ε f u p) {x : Tuples n (t+1)}
    (hx : minus f u p x) : plus f u p x := by
  exact ⟨by linarith only [hx.1,h.upos],fun i => by linarith only [hx.2 i,h.ppos]⟩

lemma minus_move (h : CubicWitness S r ε f u p)
    (he : 0 ≤ ε) (tiny : exp (4*ε) ≤ 6/5)
    {w : A n} (hw : w ∈ ball S (3*r)) {x : Tuples n (t+1)}
    (hx : minus f u p x) : plus f u p (w • x) := by
  constructor
  · have v := h.change w⁻¹ (mem_ball_inv hw) (w • x)
    have back : w⁻¹ • (w • x) = x := Function.Embedding.ext (fun i => w.val.symm_apply_apply (x i))
    rw [back] at v
    have e : exp ε ≤ 6/5 := (Real.exp_le_exp.mpr (by linarith only [he])).trans tiny
    linarith only [v,hx.1,h.upos,mul_le_mul_of_nonneg_right e (h.pos (w • x)).le]
  intro i
  have eq : sliceDrop i (w • x) = w • sliceDrop i x :=
    Function.Embedding.ext (fun _ => rfl)
  rw [eq]
  refine (slice_change i (softFourth_change h.toAdmissible he h.upos hw)
    (sliceDrop i x)).trans ?_
  exact (mul_le_mul_of_nonneg_left (hx.2 i) (Real.exp_pos _).le).trans
    (by linarith only [mul_le_mul_of_nonneg_right tiny h.ppos.le])

/-- Every hit in a line comes from the same dropped tuple. Counting
its injective extensions also covers lines with repetitions in x. -/
lemma plus_fibre (h : CubicWitness S r ε f u p)
    (i : Fin (t+1)) (x : Listing n (t+1)) :
    ((univ.filter (fun y => extendRel (plus f u p) (Function.update x i y))).card : ℝ)
      ≤ 15*n*p := by
  let W := univ.filter (fun y => extendRel (plus f u p) (Function.update x i y))
  change (W.card:ℝ) ≤ _
  by_cases ne : W.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) h.ppos.le
  obtain ⟨b,hb⟩ := ne
  obtain ⟨z,hz,good⟩ := (mem_filter.mp hb).2
  let q := sliceDrop i z
  let U := (sliceFibre i q).filter (plus f u p)
  have sub : W ⊆ U.image (fun v => v i) := by
    intro a ha
    obtain ⟨v,hv,gv⟩ := (mem_filter.mp ha).2
    have eq : sliceDrop i v = q := by
      apply Function.Embedding.ext
      intro j
      change asList v (i.succAbove j) = asList z (i.succAbove j)
      rw [hv,hz,Function.update_of_ne (Fin.succAbove_ne i j),
        Function.update_of_ne (Fin.succAbove_ne i j)]
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_sliceFibre.mpr eq,gv⟩,
      (congrFun hv i).trans (Function.update_self _ _ _)⟩
  have card : (W.card:ℝ) ≤ U.card :=
    Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)
  have nt : t+1 ≤ n := by
    simpa using Fintype.card_le_of_injective (asList z) z.injective
  have np : 0 < ((n-t:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have upper : (∑ v ∈ sliceFibre i q, softFourth f u v) ≤ 6*p*((n-t:ℕ):ℝ) := by
    have s := good.2 i
    change ((n-t:ℕ):ℝ)⁻¹ * (∑ v ∈ sliceFibre i q, softFourth f u v) ≤ 6*p at s
    rwa [← div_eq_inv_mul,div_le_iff₀ np] at s
  have lower : (W.card:ℝ)*(4/5:ℝ)^4 ≤ ∑ v ∈ sliceFibre i q, softFourth f u v := by
    calc
      _ ≤ (U.card:ℝ)*(4/5:ℝ)^4 := mul_le_mul_of_nonneg_right card (by norm_num)
      _ = ∑ _v ∈ U, (4/5:ℝ)^4 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, softFourth f u v := by
        apply sum_le_sum
        intro v hv
        have a : 4/5 ≤ f v / u := (le_div_iff₀ h.upos).mpr (mem_filter.mp hv).2.1
        exact le_min (by norm_num) (pow_le_pow_left₀ (by norm_num) a 4)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro v _ _
        exact le_min zero_le_one (by positivity)
  have k : ((n-t:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  linarith only [lower.trans upper,mul_le_mul_of_nonneg_left k h.ppos.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h.ppos.le]


variable [Nonempty (Tuples n t)]

/-- Bound the loss of threshold hits at one heavy coordinate by
integrating the soft weight on the whole slice. -/
lemma lost_at (h : CubicWitness S r ε f u p) (i : Fin (t+1))
    (dev : (flat (Tuples n t)).mean (fun y => |sliceMean i (softFourth f u) y -
      (flat (Tuples n (t+1))).mean (softFourth f u)|) ≤ 4*p*exp (-19*H)) :
    (flat (Tuples n (t+1))).prob (fun x => u ≤ f x ∧
      5*p < sliceMean i (softFourth f u) (sliceDrop i x)) ≤ 20*p*exp (-19*H) := by
  let μ := flat (Tuples n (t+1))
  let ν := flat (Tuples n t)
  let Z := softFourth f u
  let D := sliceMean i Z
  let g (y : Tuples n t) := bit (5*p < D y)
  calc
    _ ≤ μ.mean (fun x => Z x * g (sliceDrop i x)) := by
      apply μ.mono
      intro x _
      change bit (u ≤ f x ∧ 5*p < D (sliceDrop i x)) ≤ Z x * bit (5*p < D (sliceDrop i x))
      by_cases hx : u ≤ f x
      · have z : Z x = 1 := min_eq_left (one_le_pow₀ ((le_div_iff₀ h.upos).mpr (by simpa only [one_mul] using hx)))
        simp [hx,z]
      rw [bit_no (P:=u ≤ f x ∧ 5*p < D (sliceDrop i x)) (fun h' => hx h'.1)]
      exact mul_nonneg (le_min zero_le_one (by positivity)) (bit_pos _)
    _ = ν.mean (fun y => D y * g y) := slice_integrate i Z g
    _ ≤ ν.mean (fun y => 5 * |D y - μ.mean Z|) := by
      apply ν.mono
      intro y _
      unfold g
      by_cases hy : 5*p < D y
      · rw [bit_yes hy,mul_one]
        have m : μ.mean Z ≤ 4*p := h.upper
        linarith only [m,hy,le_abs_self (D y - μ.mean Z)]
      rw [bit_no hy,mul_zero]
      positivity
    _ ≤ _ := by
      rw [ν.scale]
      change ν.mean (fun y => |D y - μ.mean Z|) ≤ 4*p*exp (-19*H) at dev
      linarith only [dev]

lemma minus_mass (h : CubicWitness S r ε f u p)
    (hH : 10000 ≤ H) (short : ((t+1:ℕ):ℝ) ≤ exp (H/10))
    (dev : ∀ i, (flat (Tuples n t)).mean (fun y => |sliceMean i (softFourth f u) y -
      (flat (Tuples n (t+1))).mean (softFourth f u)|) ≤ 4*p*exp (-19*H)) :
    99/100*p ≤ (flat (Tuples n (t+1))).prob (minus f u p) ∧
      (flat (Tuples n (t+1))).prob (minus f u p) ≤ p := by
  let μ := flat (Tuples n (t+1))
  let loss (i : Fin (t+1)) (x : Tuples n (t+1)) :=
    u ≤ f x ∧ 5*p < sliceMean i (softFourth f u) (sliceDrop i x)
  have cost : ((t+1:ℕ):ℝ) * exp (-19*H) ≤ 1/2000 := by
    refine (mul_le_mul_of_nonneg_right short (exp_pos _).le).trans ?_
    rw [← Real.exp_add,show H/10 + -19*H = -(189/10*H) by ring,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hH,add_one_le_exp (189/10*H)])
  have union : μ.prob (fun x => ∃ i, loss i x) ≤ 1/100*p := by
    have a := μ.union_bound univ loss (P:=fun x => ∃ i, loss i x)
      (fun _ _ ⟨i,hi⟩ => ⟨i,mem_univ _,hi⟩)
      (fun i _ => lost_at h i (dev i))
    rw [card_univ,Fintype.card_fin] at a
    linarith only [a,mul_le_mul_of_nonneg_right cost h.ppos.le]
  have split : p ≤ μ.prob (minus f u p) + μ.prob (fun x => ∃ i, loss i x) := by
    refine h.mass.trans_le (μ.split_le ?_)
    intro x _ hx
    by_cases g : ∀ i, sliceMean i (softFourth f u) (sliceDrop i x) ≤ 5*p
    · exact Or.inl ⟨hx,g⟩
    push Not at g
    obtain ⟨i,hi⟩ := g
    exact Or.inr ⟨i,hx,hi⟩
  exact ⟨by linarith only [split,union],
    (μ.prob_mono (P:=minus f u p) (Q:=fun x => u ≤ f x) (fun _ _ hx => hx.1)).trans_eq h.mass.symm⟩

variable [NeZero n]

omit [Nonempty (Tuples n t)] in
/-- The factor for repeated letters is relative, even for exceptionally
sparse relations. -/
lemma list_mass (h : CubicWitness S r ε f u p)
    (few : ((t+1:ℕ):ℝ)^2 * (n:ℝ)⁻¹ ≤ 1/100)
    (mass : 99/100*p ≤ (flat (Tuples n (t+1))).prob (minus f u p) ∧
      (flat (Tuples n (t+1))).prob (minus f u p) ≤ p) :
    98/100*p ≤ (flat (Listing n (t+1))).prob (extendRel (minus f u p)) ∧
      (flat (Listing n (t+1))).prob (extendRel (minus f u p)) ≤ p := by
  let μ := flat (Listing n (t+1))
  let ν := flat (Tuples n (t+1))
  let good (x : Listing n (t+1)) := Function.Injective x
  have col : μ.prob (fun x => ¬good x) ≤ 1/100 := by
    have c := Slot.noninjective n (Fin (t+1))
    rw [Fintype.card_fin] at c
    exact c.trans few
  have prob : 99/100 ≤ μ.prob good := by
    rw [μ.complement good] at col
    linarith only [col]
  rw [extend_density]
  have low := mul_le_mul prob mass.1 (mul_nonneg (by norm_num) h.ppos.le) (μ.prob_nonneg good)
  have high := mul_le_mul (μ.prob_le_one good) mass.2 (ν.prob_nonneg _) zero_le_one
  exact ⟨(by linarith only [h.ppos] : 98/100*p ≤ 99/100*(99/100*p)).trans low,
    high.trans_eq (one_mul p)⟩

/-- The relations, including their distribution on all lists and their
one-coordinate bounds after any other entries have been fixed. -/
theorem build (h : CubicWitness S r ε f u p)
    (he : 0 ≤ ε) (tiny : exp (4*ε) ≤ 6/5)
    (hH : 10000 ≤ H) (short : ((t+1:ℕ):ℝ) ≤ exp (H/10))
    (few : ((t+1:ℕ):ℝ)^2 * (n:ℝ)⁻¹ ≤ 1/100)
    (dev : ∀ i, (flat (Tuples n t)).mean (fun y => |sliceMean i (softFourth f u) y -
      (flat (Tuples n (t+1))).mean (softFourth f u)|) ≤ 4*p*exp (-19*H)) :
    99/100*p ≤ (flat (Tuples n (t+1))).prob (minus f u p) ∧
      ∃ d : ℝ, 98/100*n*p ≤ d ∧ d ≤ n*p ∧
      Trimmed S r (extendRel (minus f u p)) (extendRel (plus f u p)) d := by
  have mass := minus_mass h hH short dev
  have bound := list_mass h few mass
  let R := extendRel (minus f u p)
  let U := extendRel (plus f u p)
  let μ := flat (Listing n (t+1))
  let d := (n:ℝ) * μ.prob R
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have dl : 98/100*n*p ≤ d := by
    unfold d
    exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left bound.1 hn.le)
  have dh : d ≤ n*p := mul_le_mul_of_nonneg_left bound.2 hn.le
  have sub : ∀ x, R x → U x := by
    rintro _ ⟨y,rfl,hy⟩
    exact ⟨y,rfl,minus_sub h hy⟩
  have fibre (i : Fin (t+1)) (x : Listing n (t+1)) :
      ((univ.filter (fun y => U (Function.update x i y))).card : ℝ) ≤ 30*d := by
    refine (plus_fibre h i x).trans ?_
    linarith only [dl,mul_pos hn h.ppos]
  refine ⟨mass.1,d,dl,dh,?_,fibre,sub,?_,fun _ hx => extend_injective hx,?_,?_⟩
  · exact (eq_div_iff hn.ne').mpr (mul_comm _ _)
  · rintro w hw _ ⟨y,rfl,hy⟩
    exact ⟨w • y,rfl,minus_move h he tiny hw hy⟩
  · have hit : ∃ x, R x := by
      by_contra! none
      have zero : μ.prob R ≤ 0 := μ.cap _ _ (fun x _ => (bit_no (none x)).le)
      have lower : 98/100*p ≤ μ.prob R := bound.1
      linarith only [zero,lower,h.ppos]
    obtain ⟨x,hx⟩ := hit
    have mem : x 0 ∈ univ.filter (fun y => U (Function.update x 0 y)) := by
      exact mem_filter.mpr ⟨mem_univ _,by simpa using sub x hx⟩
    have one : (1:ℝ) ≤ ((univ.filter (fun y => U (Function.update x 0 y))).card : ℝ) := by
      exact_mod_cast (show 1 ≤ (univ.filter (fun y => U (Function.update x 0 y))).card
        from card_pos.mpr ⟨x 0,mem⟩)
    linarith only [one.trans (fibre 0 x)]
  · linarith only [dh,mul_le_mul_of_nonneg_left h.small hn.le,hn]

/-- The parameters of the first concentrating level suffice directly. -/
theorem first_level {k : ℕ} (kt : k ≤ t) (hH : 10000 ≤ H) (hL : H ≤ log n)
    (short : ((t+1:ℕ):ℝ) ≤ exp (H/10))
    (h : CubicWitness S r (levelEta k (t+1) H (log n)) f u p)
    (dev : ∀ g : Tuples n t → ℝ, Admissible S r (levelEta k t H (log n)) g →
      (flat (Tuples n t)).mean (fun y => |g y - 1|) ≤ exp (-19*H)) :
    99/100*p ≤ (flat (Tuples n (t+1))).prob (minus f u p) ∧
      ∃ d : ℝ, 98/100*n*p ≤ d ∧ d ≤ n*p ∧
      Trimmed S r (extendRel (minus f u p)) (extendRel (plus f u p)) d := by
  let δ := levelEta k (t+1) H (log n)
  have hd : 0 ≤ δ := by unfold δ levelEta; positivity
  have hs : δ ≤ 1/24 := by
    have hl : 1 ≤ log n := by linarith only [hH,hL]
    unfold δ levelEta
    refine (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans ?_
    refine (div_le_self (exp_pos _).le (one_le_pow₀ hl)).trans ?_
    rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hH,add_one_le_exp (500*H)])
  have tiny : exp (4*δ) ≤ 6/5 := by
    have b : 5/6 ≤ exp (-(4*δ)) := by
      linarith only [hs,add_one_le_exp (-(4*δ))]
    rw [Real.exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at b
    linarith only [b]
  have few : ((t+1:ℕ):ℝ)^2 * (n:ℝ)⁻¹ ≤ 1/100 := by
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [←div_eq_mul_inv,div_le_iff₀ hn]
    have aux : 100 * ((t+1:ℕ):ℝ)^2 ≤ n := by
      calc
        _ ≤ exp (log n - (H/10+H/10)) * exp (H/10)^2 :=
          mul_le_mul (by linarith only [hL,hH,add_one_le_exp (log n - (H/10+H/10))])
            (pow_le_pow_left₀ (by positivity) short _) (by positivity) (exp_pos _).le
        _ = n := by rw [sq,← Real.exp_add,← Real.exp_add,sub_add_cancel,Real.exp_log hn]
    linarith only [aux]
  exact build h hd tiny hH short few (fun i => slice_deviation i kt h dev)

#print axioms first_level

end Pruning
end Babai.Alt.Reading
end
