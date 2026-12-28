import Six.RouteInduction

/-!
# Singleton routes with two successful paths

Paper.tex 1894–1914 and 2393–2398. On both sides the prescribed letter
must succeed and end at the sampled common image. We then charge failure
of an extra letter on the source side, using the joint cap for success.
-/
noncomputable section
namespace Six.RouteLeaf
open Real Finset Babai.Alt RouteLate RouteRec RouteWeights RouteSplit
open scoped RealInnerProductSpace

variable {n k i D : ℕ} {I : Type} [Fintype I] {X : Type} [Fintype X]

/-- Each sample is one walk, with a success flag for each starting letter. -/
structure Walk (I : Type) [Fintype I] (n : ℕ) where
  p : RouteRec.Law I
  w : I → A n
  ok : Fin n → I → Bool

namespace Walk
variable (v : Walk I n)

def slice (x t : Fin n) (j : I) :=
  if v.ok x j ∧ (v.w j).val x = t then v.p.mass j else 0

def row (x t : Fin n) := ∑ j, v.slice x t j

def joint (x a t r : Fin n) :=
  ∑ j, if v.ok a j ∧ (v.w j).val a = r then v.slice x t j else 0

def failure (a : Fin n) := ∑ j, if v.ok a j then 0 else v.p.mass j

def common (x y : Fin n) :=
  univ.filter fun t => 0.9 / (n:ℝ) ≤ v.row x t ∧ 0.9 / (n:ℝ) ≤ v.row y t

lemma slice_nn (x t : Fin n) (j : I) : 0 ≤ v.slice x t j := by
  unfold slice; split; exact v.p.nn j; exact le_rfl

def cond (x t : Fin n) : RouteRec.Law I :=
  if h : 0 < v.row x t then
    ⟨fun j => v.slice x t j / v.row x t,
     fun j => div_nonneg (v.slice_nn x t j) h.le,
     by rw [← sum_div]; exact div_self h.ne'⟩
  else v.p

lemma cond_eq {x t : Fin n} (h : 0 < v.row x t) (j : I) :
    (v.cond x t).mass j = v.slice x t j / v.row x t := by
  simp [cond, h]

lemma hit {x t : Fin n} (h : 0 < v.row x t) {j : I}
    (hj : (v.cond x t).mass j ≠ 0) : (v.w j).val x = t := by
  by_contra bad
  simp [v.cond_eq h,slice,bad] at hj

variable {v} {x y a t : Fin n}

def Flat (v : Walk I n) (x : Fin n) :=
  0.999 ≤ ∑ t, min (v.row x t) (1/(n:ℝ))

lemma common_large (hn : 0 < (n:ℝ)) (hx : v.Flat x) (hy : v.Flat y) :
    0.9*(n:ℝ) ≤ (v.common x y).card := by
  have h (t : Fin n) : min (v.row x t) (1/(n:ℝ))*n + min (v.row y t) (1/(n:ℝ))*n ≤
      1.9 + (if 0.9 / (n:ℝ) ≤ v.row x t ∧ 0.9 / (n:ℝ) ≤ v.row y t then (0.1:ℝ) else 0) := by
    have up (a : Fin n) : min (v.row a t) (1/(n:ℝ))*n ≤ 1 :=
      (le_div_iff₀ hn).mp (min_le_right _ _)
    have lo (a : Fin n) (ha : ¬ 0.9/(n:ℝ) ≤ v.row a t) :
        min (v.row a t) (1/(n:ℝ))*n ≤ 0.9 :=
      (le_div_iff₀ hn).mp ((min_le_left _ _).trans (lt_of_not_ge ha).le)
    split
    · linarith only [up x,up y]
    · rename_i bad
      rcases not_and_or.mp bad with ex|ey
      · linarith only [lo x ex, up y]
      · linarith only [up x, lo y ey]
  have total := sum_le_sum (s := univ) fun t _ => h t
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_filter,
    sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at total
  unfold Flat at hx hy
  unfold common
  linarith only [total, mul_le_mul_of_nonneg_right hx hn.le,
    mul_le_mul_of_nonneg_right hy hn.le, hn]

def targets (v : Walk I n) (x y : Fin n) (h : 0 < ((v.common x y).card : ℝ)) :
    RouteRec.Law (Fin n) where
  mass t := if t ∈ v.common x y then 1 / ((v.common x y).card : ℝ) else 0
  nn t := by split <;> positivity
  total := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    field_simp

def law (v : Walk I n) (x y : Fin n) (h : 0 < ((v.common x y).card : ℝ)) :=
  (v.targets x y h).joint fun t => (v.cond y t).joint fun _ => v.cond x t

def undo (v : Walk I n) (j : Fin n × I × I) := (v.w j.2.1)⁻¹ * v.w j.2.2

lemma active {h : 0 < ((v.common x y).card : ℝ)}
    (ht : (v.targets x y h).mass t ≠ 0) :
    0.9 / (n:ℝ) ≤ v.row x t ∧ 0.9 / (n:ℝ) ≤ v.row y t := by
  by_contra he
  simp [targets,common,he] at ht

lemma cond_cap (hn : 0 < (n:ℝ)) (ht : 0.9 / (n:ℝ) ≤ v.row x t)
    (bound : ∀ r, v.joint x a t r ≤ 3.5/(n:ℝ)^2)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) (hu : ∀ j, f j ≤ 1) :
    (v.cond x t).mean (fun j => f ((v.w j).val a)) ≤
      cap n * ∑ r, f r + (v.cond x t).mean (fun j => if v.ok a j then 0 else 1) := by
  have hr := lt_of_lt_of_le (by positivity) ht
  have h (r : Fin n) :
      (∑ j, if v.ok a j ∧ (v.w j).val a = r then (v.cond x t).mass j else 0) ≤ cap n := by
    rw [show (∑ j, if v.ok a j ∧ (v.w j).val a = r then (v.cond x t).mass j else 0) =
        v.joint x a t r / v.row x t by simp [joint, sum_div, ite_div, v.cond_eq hr]]
    apply (div_le_iff₀ hr).mpr
    refine (bound r).trans ((show 3.5/(n:ℝ)^2 ≤ cap n * (0.9/n) by
      unfold cap; field_simp; norm_num).trans
      (mul_le_mul_of_nonneg_left ht (by unfold cap; positivity)))
  have good : (v.cond x t).mean
      (fun j => if v.ok a j then f ((v.w j).val a) else 0) ≤ cap n * ∑ r, f r := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum (s := univ) fun r _ => mul_le_mul_of_nonneg_right (h r) (hf r))
    simp only [RouteLaw.Law.mean,sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun (r : Fin n) (j : I) =>
      if v.ok a j ∧ (v.w j).val a = r then (v.cond x t).mass j * f r else 0)]
    exact sum_le_sum fun j _ => by cases v.ok a j <;> simp
  refine le_trans ?_ (add_le_add good le_rfl)
  rw [← RouteLaw.Law.add]
  exact (v.cond x t).mono fun j => by
    cases v.ok a j <;> simp [hu]

lemma mix_bound (hn : 0 < (n:ℝ)) (hc : 0.9*(n:ℝ) ≤ (v.common x y).card)
    (h : 0 < ((v.common x y).card : ℝ)) (j : I) :
    (v.targets x y h).mean (fun t => (v.cond x t).mass j) ≤ 2 * v.p.mass j := by
  refine le_trans (b := ∑ t, 2 * v.slice x t j) (sum_le_sum (fun t _ => ?_)) ?_
  · by_cases ht : (v.targets x y h).mass t = 0
    · rw [ht,zero_mul]; exact mul_nonneg (by norm_num) (v.slice_nn x t j)
    have hr := (active ht).1
    have hp := lt_of_lt_of_le (by positivity) hr
    have hh : t ∈ v.common x y := mem_filter.mpr ⟨mem_univ _,active ht⟩
    dsimp only
    rw [v.cond_eq hp, show (v.targets x y h).mass t = 1 / ((v.common x y).card : ℝ)
      by simp [targets,hh], div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
    have hu : 1 ≤ 2 * (((v.common x y).card:ℝ) * v.row x t) := by
      have ht' := mul_le_mul hc hr (by positivity) (by positivity)
      rw [show 0.9*(n:ℝ) * (0.9/n) = 0.81 by field_simp; ring] at ht'
      linarith only [ht']
    rw [mul_right_comm]
    exact le_mul_of_one_le_left (v.slice_nn x t j) hu
  · cases ho : v.ok x j
    · simp [slice,ho,v.p.nn]
    · simp [slice,ho]

lemma mixed_failure (hn : 0 < (n:ℝ)) (hc : 0.9*(n:ℝ) ≤ (v.common x y).card)
    (h : 0 < ((v.common x y).card : ℝ)) (a : Fin n) :
    (v.targets x y h).mean (fun t => (v.cond x t).mean (fun j =>
      if v.ok a j then 0 else 1)) ≤ 2 * v.failure a := by
  unfold RouteLaw.Law.mean failure
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  cases hh : v.ok a j
  · simpa [RouteLaw.Law.mean] using mix_bound hn hc h j
  · simp

lemma extra (hn : 0 < (n:ℝ)) (hc : 0.9*(n:ℝ) ≤ (v.common x y).card)
    (h : 0 < ((v.common x y).card : ℝ))
    (bound : ∀ t r, v.joint x a t r ≤ 3.5/(n:ℝ)^2) :
    (v.law x y h).Diffuse (fun j => (v.undo j).val a) (cap n) (2*v.failure a) := by
  intro f hf hu
  unfold law
  rw [RouteLaw.Law.tower]
  apply le_trans _ (add_le_add le_rfl (mixed_failure hn hc h a))
  rw [← (v.targets x y h).const (cap n * ∑ r, f r), ← RouteLaw.Law.add]
  apply sum_le_sum
  intro t _
  dsimp only
  rcases (v.targets x y h).nn t |>.eq_or_lt with ht|ht
  · rw [← ht,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [RouteLaw.Law.tower]
  refine le_trans ((v.cond y t).mono (g := fun _ => cap n * ∑ r, f r +
    (v.cond x t).mean (fun j => if v.ok a j then 0 else 1)) ?_) ((v.cond y t).const _).le
  intro b
  have h' := cond_cap hn (active ht.ne').1 (bound t)
    (f ∘ (v.w b).val.symm) (fun _ => hf _) (fun _ => hu _)
  simp only [Function.comp_apply, Equiv.sum_comp] at h'
  exact h'

lemma pos (k : ℕ) (h : 0 < ((v.common x x).card : ℝ)) :
    Pos k (v.law x x h) v.undo := by
  intro z
  rw [Fintype.sum_prod_type]
  apply sum_nonneg
  intro t _
  have pp := positive_leaf (v.cond x t).mass (fun j => op k (v.w j)) z
  rw [Fintype.sum_prod_type] at pp
  apply (mul_nonneg ((v.targets x x h).nn t) pp).trans_eq
  rw [mul_sum, Fintype.sum_prod_type, sum_comm (s := univ) (t := univ)
    (f := fun (b j : I) => (v.law x x h).mass (t,b,j) * ⟪op k (v.undo (t,b,j)) z,z⟫)]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  have eq : op k ((v.w b)⁻¹ * v.w j) z = (op k (v.w b)).symm (op k (v.w j) z) := by
    apply (op k (v.w b)).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    let ρ := TraceFinal.copies (A n) k
    change (ρ (v.w b) * ρ ((v.w b)⁻¹ * v.w j)) z = ρ (v.w j) z
    rw [← map_mul, mul_inv_cancel_left]
  change _ = ((v.targets x x h).mass t * ((v.cond x t).mass b * (v.cond x t).mass j))
    * ⟪op k ((v.w b)⁻¹ * v.w j) z,z⟫
  rw [eq, mul_comm ((v.cond x t).mass b),mul_assoc ((v.targets x x h).mass t)]
  rfl

lemma on_support (h : 0 < ((v.common x y).card : ℝ)) (hn : 0 < (n:ℝ))
    (j : Fin n × I × I) (hj : (v.law x y h).mass j ≠ 0) :
    (v.undo j).val x = y := by
  rcases j with ⟨t,b,l⟩
  change (v.targets x y h).mass t * ((v.cond y t).mass b * (v.cond x t).mass l) ≠ 0 at hj
  rw [mul_ne_zero_iff,mul_ne_zero_iff] at hj
  have hh := active hj.1
  change (v.w b).val.symm ((v.w l).val x) = y
  rw [Equiv.symm_apply_eq,v.hit (lt_of_lt_of_le (by positivity) hh.1) hj.2.2,
    v.hit (lt_of_lt_of_le (by positivity) hh.2) hj.2.1]

variable {L : Layers n} {z : OnAlt.Vector n k} {B : ℝ}

structure Good (v : Walk I n) (L : Layers n) (z : OnAlt.Vector n k) (i : ℕ) (B : ℝ) : Prop where
  fixed : ∀ j, ∀ f ∈ L.F i, (v.w j).val f = f
  short : ∀ j, TraceFinal.D z (v.w j) ≤ B
  low : 0 ≤ B
  flat : ∀ x ∈ L.U i, v.Flat x
  bad : ∀ a, v.failure a ≤ L.g i a
  two : ∀ x ∈ L.U i, ∀ a, a ≠ x → ∀ t r, v.joint x a t r ≤ 3.5/(n:ℝ)^2

lemma route (hn : 0 < (n:ℝ)) (hk : 1 ≤ kappa n) (d : Good v L z i B)
    (x y : Tuple n 1) (hx : Inside L i x) (hy : Inside L i y)
    (h : 0 < ((v.common (x 0) (y 0)).card : ℝ)) :
    Route L z i D x y 0 (2*B) (v.law (x 0) (y 0) h) v.undo := by
  have hc := common_large hn (d.flat _ (hx 0)) (d.flat _ (hy 0))
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨t,b,l⟩ f hf
    change (v.w b).val.symm ((v.w l).val f) = f
    rw [d.fixed l f hf,Equiv.symm_apply_eq,d.fixed b f hf]
  · apply sum_nonpos
    intro j _
    dsimp only
    by_cases hg : (v.law (x 0) (y 0) h).mass j = 0
    · rw [hg,zero_mul]
    have hs : (v.undo j).val ∘ x = (y : Fin 1 → Fin n) := by
      funext l
      rw [Subsingleton.elim l 0]
      exact on_support h hn j hg
    rw [hs]
    simp [mistakes]
  · let p := v.law (x 0) (y 0) h
    change √(p.mean fun j => TraceFinal.D z (v.undo j)^2) ≤ 2*B
    apply sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) d.low, ?_⟩
    refine le_trans (p.mono (g := fun _ => (2*B)^2) ?_) (p.const _).le
    rintro ⟨t,b,l⟩
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (TraceFinal.D_mul z (v.w b)⁻¹ (v.w l)).trans ?_
    rw [TraceFinal.D_inv,two_mul]
    exact add_le_add (d.short b) (d.short l)
  · intro a ha f hf hu
    apply (extra hn hc h (d.two _ (hx 0) _ (ha 0)) f hf hu).trans
    apply add_le_add le_rfl
    have hh : 0 ≤ v.failure a := sum_nonneg fun j _ => by
      split; exact le_rfl; exact v.p.nn j
    simp only [spill,Nat.cast_one,sub_self,mul_zero,zero_mul,add_zero]
    exact (mul_le_mul_of_nonneg_left (d.bad a) (by norm_num)).trans
      (le_mul_of_one_le_left (mul_nonneg (by norm_num) (hh.trans (d.bad a))) (one_le_pow₀ hk))

def amounts (B : ℝ) : Costs := ⟨2*B,2*B,2*B,2*B⟩

theorem single (hn : 0 < (n:ℝ)) (hk : 1 ≤ kappa n) (d : Good v L z i B) :
    Laws L z i D 1 zero (amounts B) := by
  have pos_card (x y : Tuple n 1) (hx : Inside L i x) (hy : Inside L i y) :
      0 < ((v.common (x 0) (y 0)).card:ℝ) :=
    lt_of_lt_of_le (by positivity) (common_large hn (d.flat _ (hx 0)) (d.flat _ (hy 0)))
  have offer (x y : Tuple n 1) (hx : Inside L i x) (hy : Inside L i y) :
      Offer L z i D x y 0 (2*B) (Fin n × I × I) :=
    ⟨_,_,route hn hk d x y hx hy (pos_card x y hx hy)⟩
  have loop (x : Tuple n 1) (hx : Inside L i x) :
      Loop L z i D x 0 (2*B) (Fin n × I × I) :=
    ⟨_,_,route hn hk d x x hx hx (pos_card x x hx hx),pos k _⟩
  exact ⟨⟨Fin n × I × I,inferInstance,offer⟩,
    ⟨Fin n × I × I,inferInstance,fun x y hx hy _ => offer x y hx hy⟩,
    ⟨Fin n × I × I,inferInstance,fun x hx _ => loop x hx⟩,
    ⟨Fin n × I × I,inferInstance,loop⟩⟩

end Walk
end Six.RouteLeaf
