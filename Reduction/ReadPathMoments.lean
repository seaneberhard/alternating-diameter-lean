import Reduction.Bank
import Reduction.ReadSplitPaths

/-! §7. The three estimates for two random strings and the resulting
simultaneous choice of generators for almost every starting letter. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Classical Nest Paths

variable {n a j k m L : ℕ} {P : Finset (Fin n)} {N p e δ M : ℝ}
  {B : Finset (Tape n (a+a))} {ν : Law B} {X : Tuples n 1}
  {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'}

/-- The lists are written in reverse execution order. -/
lemma common_prefix_mass (ha : 0 < a) (hj : j ≤ L) :
    (pairs ha L).prob (fun q => q.1.drop (L-j) = q.2.drop (L-j)) = ((a:ℝ)^j)⁻¹ := by
  induction L with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simpa using same_string ha 0
  | succ L ih =>
    by_cases h : j = L+1
    · subst j
      simpa using same_string ha (L+1)
    rw [Law.prob, pairs_step]
    simp only [show L+1-j = (L-j)+1 by omega, addLetters, List.drop_succ_cons, Law.const]
    exact ih (by omega)

def prefixWeight (L : ℕ) (q : List (Fin (a+a)) × List (Fin (a+a))) : ℝ :=
  ∑ j ∈ range (L+1), (4:ℝ)^j * bit (q.1.drop (L-j) = q.2.drop (L-j))

lemma prefix_average (ha : 0 < a) (L : ℕ) :
    (pairs ha L).mean (prefixWeight L) = ∑ j ∈ range (L+1), (4/(a:ℝ))^j := by
  unfold prefixWeight
  rw [(pairs ha L).linear_sum (range (L+1)) (fun i q => (4:ℝ)^i * bit (q.1.drop (L-i) = q.2.drop (L-i)))]
  refine sum_congr rfl fun j hj => ?_
  rw [Law.scale, div_pow, div_eq_mul_inv]
  exact congrArg (fun z => (4:ℝ)^j * z) (common_prefix_mass ha (Nat.le_of_lt_succ (mem_range.mp hj)))

private lemma geom_price (r : ℝ) (hr : 0 ≤ r) (lt : r < 1) (L : ℕ) :
    ∑ j ∈ range (L+1), r^j ≤ (1-r)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr lt)]
  linarith only [geom_sum_mul r (L+1), pow_nonneg hr (L+1)]

private lemma shared_price {z : ℝ} (hp : 1/4 ≤ z) (hj : j ≤ L) :
    z^(2*L-j) ≤ z^(2*L) * 4^j := by
  have t : (1:ℝ) ≤ (z*4)^j := one_le_pow₀ (by linarith)
  rw [mul_pow] at t
  refine (le_mul_of_one_le_right (pow_nonneg (by linarith : 0 ≤ z) (2*L-j)) t).trans_eq ?_
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : j ≤ 2*L)]

lemma square_hits (ν : Law B) (ha : 0 < a) (X : Tuples n 1) (L : ℕ) :
    ν.mean (fun Y => (Paths.hits ha X L Y)^2) = joint ν ha X L := by
  calc
    _ = ν.mean (fun Y => (pairs ha L).prob (fun q => Together X q.1 q.2 Y)) :=
      ν.congr fun Y _ => ((draw ha L).same_events (fun l => clean X Y l)).symm
    _ = _ := ν.swap (pairs ha L) (fun Y q => bit (Together X q.1 q.2 Y))

/-- The exact shared execution prefix is used once per pair of strings.
Bounding its contribution by the sum over all smaller shared prefixes
costs the finite geometric sum. -/
theorem joint_prefix_estimate (ha : 0 < a) (ha' : 4 < (a:ℝ))
    {z r : ℝ} (hz : 1/4 ≤ z)
    (split : ∀ l ∈ strings a L, ∀ l' ∈ strings a L, ∃ j ≤ L,
      l.drop (L-j) = l'.drop (L-j) ∧
      ν.prob (Together X l l') ≤ z^(2*L-j) + r) :
    joint ν ha X L ≤ z^(2*L)/(1-4/(a:ℝ)) + r := by
  have bound : joint ν ha X L ≤
      (pairs ha L).mean (fun q => z^(2*L)*prefixWeight L q + r) := by
    apply Law.mono
    rintro ⟨l,l'⟩ h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨j,hj,eq,estimate⟩ := split l h₁ l' h₂
    refine estimate.trans (add_le_add_left ((shared_price hz hj).trans ?_) _)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith : 0 ≤ z) _)
    unfold prefixWeight
    have lower := single_le_sum (s:=range (L+1))
      (f:=fun i => (4:ℝ)^i * bit (l.drop (L-i) = l'.drop (L-i)))
      (fun i _ => mul_nonneg (by positivity) (bit_pos _))
      (mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [bit_yes eq, mul_one] at lower
    exact lower
  rw [Law.mean_add, Law.const, Law.scale, prefix_average] at bound
  rw [div_eq_mul_inv (z^(2*L))]
  exact bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (geom_price _ (by positivity) ((div_lt_one (by positivity : 0 < (a:ℝ))).mpr ha') L)
    (pow_nonneg (by linarith : 0 ≤ z) _)) _)

private lemma transfer_joint (t : Transfer κ V κ' V' k (a+a) δ) (hn : 1 ≤ n)
    (ha : 0 < a) (X : Tuples n 1) (hk : L+L ≤ k) :
    joint (tapes κ V (a+a)) ha X L ≤ joint (tapes κ' V' (a+a)) ha X L + δ := by
  unfold joint
  rw [← (pairs ha L).const δ, ← Law.mean_add]
  apply Law.mono
  rintro ⟨l,l'⟩ h
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  have c : (l.length+l'.length)*1 ≤ k := by rw [length_eq h₁,length_eq h₂,mul_one]; exact hk
  have b := t.traced hn c X (Together X l l') (fun _ _ f => by
    rw [Together,Together,f.1.clean_iff,f.2.clean_iff])
  exact sub_le_iff_le_add'.mp (abs_le.mp b).2

/-- Additive cost of allowing a meeting after a split. -/
def meetingCost (L : ℕ) (N e : ℝ) := (L:ℝ)*(((L:ℝ)+1)*single N e)

private lemma collisions (h : Model ν P N p) (u : Room m N e) (ha : 0 < a)
    (hx : Disjoint (labels X) P) (cap : 2*L+4 ≤ m) :
    second ν ha X L ≤ meetingCost L N e + ((a:ℝ)^L)⁻¹ := by
  unfold second
  rw [← same_string ha L,Law.prob,← (pairs ha L).const (meetingCost L N e),
    ← (pairs ha L).mean_add]
  apply Law.mono
  rintro ⟨l,l'⟩ hl
  obtain ⟨v,w⟩ := mem_product.mp hl
  change ν.prob _ ≤ _ + bit (l = l')
  by_cases eq : l = l'
  · rw [bit_yes eq]
    have s := u.prob h.pos
    exact (ν.prob_le_one _).trans (le_add_of_nonneg_left (by unfold meetingCost; positivity))
  rw [bit_no eq,add_zero]
  exact split_collision h u hx cap v w eq

theorem path_moments (h : Model (tapes κ' V' (a+a)) P N p) (u : Room m N e)
    (t : Transfer κ V κ' V' k (a+a) δ) (ha : 0 < a) (large : 4 < (a:ℝ))
    (hn : 1 ≤ n) (cap : 2*L+4 ≤ m) (hk : L+L ≤ k) (hp : 1/4 ≤ p) (pe : e ≤ p)
    (hx : Disjoint (labels X) P) :
    (p-e)^L - δ ≤ (tapes κ V (a+a)).mean (Paths.hits ha X L) ∧
    (tapes κ V (a+a)).mean (fun Y => (Paths.hits ha X L Y)^2) ≤
      (p+e/2)^(2*L)/(1-4/(a:ℝ)) + meetingCost L N e + δ ∧
    (tapes κ V (a+a)).mean (chance ha X L) ≤ meetingCost L N e + ((a:ℝ)^L)⁻¹ + δ := by
  obtain ⟨fl,cl⟩ := t.scores hn ha X (by omega : (L+L)*1 ≤ k)
  rw [first_eq, square_hits, second_eq]
  refine ⟨(sub_le_sub_right (h.first_ge u hx (by omega : L ≤ m)
    (sub_nonneg.mpr pe) ha) _).trans fl,?_,
    cl.trans (add_le_add_left (collisions h u ha hx cap) _)⟩
  exact (transfer_joint t hn ha X hk).trans (add_le_add_left
    (joint_prefix_estimate (r:=meetingCost L N e) (ν:=tapes κ' V' (a+a)) (X:=X) (L:=L) ha large (by linarith only [hp,u.pos] : 1/4 ≤ p+e/2)
      (fun _ hl _ hl' => split_paths h u hx cap hl hl')) _)

/-- Relative prices for the two powers, by Bernoulli's inequality. -/
private lemma powers (hp : 1/4 ≤ p) (ep : 0 < e) (tiny : 10^7*((L:ℝ)+1)*e ≤ 1) :
    e ≤ p ∧ 99999/100000*p^L ≤ (p-e)^L ∧
    (p+e/2)^(2*L) ≤ 100001/100000*(p^L)^2 := by
  have x := mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) ep.le
  have et : e ≤ 1/10^7 := by linarith only [tiny,x]
  have pp : 0 < p := by linarith
  refine ⟨by linarith,?_,?_⟩
  · have q : 99999/100000 ≤ (1 + -(4*e))^L := by
      apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -(4*e)) _)
      linarith only [tiny,ep]
    refine (mul_le_mul_of_nonneg_right q (pow_nonneg pp.le _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) pp.le)
      (by linarith only [mul_le_mul_of_nonneg_right hp ep.le]) _
  have q : 100000/100001 ≤ (1 + -(2*e))^(2*L) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -(2*e)) _)
    push_cast
    linarith only [tiny,ep]
  have w := mul_le_mul_of_nonneg_right q (pow_nonneg (by positivity : 0 ≤ p+e/2) (2*L))
  rw [← mul_pow] at w
  have z := w.trans (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity))
    (by linarith only [mul_le_mul_of_nonneg_right hp ep.le,sq_nonneg e] :
      (1 + -(2*e))*(p+e/2) ≤ p) (2*L))
  rw [show p^(2*L)=(p^L)^2 by rw [Nat.mul_comm 2 L,pow_mul]] at z
  linarith only [z]

private lemma paid {c d : ℝ} (hp : 1/4 ≤ p) (p1 : p ≤ 1)
    (large : 10^6 ≤ (a:ℝ)) (hm : 1 ≤ M) (ep : 0 < e) (dd : 0 ≤ d) (cc : 0 ≤ c)
    (tiny : 10^7*((L:ℝ)+1)*e ≤ 1)
    (cost : M*(c+((a:ℝ)^L)⁻¹+d) ≤ ((16:ℝ)^L)⁻¹/10^5) :
    e ≤ p ∧ 99998/100000*p^L ≤ (p-e)^L-d ∧
    (p+e/2)^(2*L)/(1-4/(a:ℝ))+c+d ≤ 100005/100000*(p^L)^2 ∧
    M*(c+((a:ℝ)^L)⁻¹+d) ≤ (p^L)^2/10^5 := by
  have pp : 0 < p := by linarith
  have lower : ((16:ℝ)^L)⁻¹ ≤ (p^L)^2 := by
    rw [← inv_pow,← pow_mul,Nat.mul_comm L 2,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hp]) _
  have budget := cost.trans (div_le_div_of_nonneg_right lower (by norm_num))
  have x := (le_mul_of_one_le_left (by positivity : 0 ≤ c+((a:ℝ)^L)⁻¹+d) hm).trans budget
  have z : p^L ≤ 1 := pow_le_one₀ pp.le p1
  have pl := pow_nonneg pp.le L
  have l : 0 ≤ ((a:ℝ)^L)⁻¹ := by positivity
  obtain ⟨pe,lo,hi⟩ := powers hp ep tiny
  refine ⟨pe,by linarith only [lo,x,l,cc,mul_le_mul_of_nonneg_left z pl],?_,budget⟩
  have d4 : 4/(a:ℝ) ≤ 1/100000 := by
    rw [div_le_iff₀ (by linarith : 0 < (a:ℝ))]
    linarith
  have h : (p+e/2)^(2*L)/(1-4/(a:ℝ)) ≤ 100004/100000*(p^L)^2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-4/(a:ℝ))]
    exact hi.trans (by
      linarith only [mul_le_mul_of_nonneg_right d4 (sq_nonneg (p^L)),sq_nonneg (p^L)])
  linarith only [h,x,l]

/-- Cauchy--Schwarz forces a collision on a small image when the
survival mass is large. Chebyshev controls the remaining outcomes. -/
theorem small_path_image (ha : 0 < a) {c : ℝ} (hc : 0 < c) (hm : 0 ≤ M)
    (first_bound : 99998/100000*c ≤ ν.mean (Paths.hits ha X L))
    (second_bound : ν.mean (fun Y => (Paths.hits ha X L Y)^2) ≤ 100005/100000*c^2)
    (meet_bound : M*ν.mean (chance ha X L) ≤ c^2/10^5) :
    ν.prob (fun Y => ((endpoints X L Y).card:ℝ) < M) ≤ 1/1000 := by
  let f := Paths.hits ha X L
  have cheb : (c/2)^2 * ν.prob (fun Y => f Y ≤ c/2) ≤
      ν.mean (fun Y => (f Y-c)^2) := by
    apply ν.markov (fun _ _ => sq_nonneg _)
    intro Y _ hY
    rw [← neg_sq (f Y-c)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [ν.deviation] at cheb
  have other : (c/2)^2 * ν.prob (fun Y => (c/2)^2 ≤ M * chance ha X L Y) ≤
      M * ν.mean (chance ha X L) := by
    rw [← ν.scale]
    exact ν.markov (fun _ _ => mul_nonneg hm ((pairs ha L).prob_nonneg _)) (fun _ _ h => h)
  have split : ν.prob (fun Y => ((endpoints X L Y).card:ℝ) < M) ≤
      ν.prob (fun Y => f Y ≤ c/2) +
      ν.prob (fun Y => (c/2)^2 ≤ M * chance ha X L Y) := by
    apply ν.split_le
    intro Y _ hy
    rcases le_total (f Y) (c/2) with h|h
    · exact Or.inl h
    exact Or.inr ((pow_le_pow_left₀ (by positivity) h 2).trans
      ((image_ineq ha X L Y).trans (mul_le_mul_of_nonneg_right hy.le ((pairs ha L).prob_nonneg _))))
  apply split.trans
  apply le_of_mul_le_mul_left _ (show 0 < (c/2)^2 by positivity)
  unfold f at cheb ⊢
  linarith only [cheb,other,meet_bound,second_bound,mul_le_mul_of_nonneg_left first_bound hc.le,
    sq_nonneg c]

private lemma simultaneous (ν : Law B) (hn : 1 ≤ n)
    (bound : ∀ x ∉ P, ν.prob (fun Y =>
      ((endpoints (Babai.Alt.singleton x) L Y).card:ℝ) < M) ≤ 1/1000) :
    ∃ Y ∈ B, ∃ bad : Finset (Fin n), (bad.card:ℝ) ≤ (n:ℝ)/100 ∧
      ∀ x : Fin n, x ∉ P → x ∉ bad → M ≤ ((endpoints (Babai.Alt.singleton x) L Y).card:ℝ) := by
  let small (x : Fin n) (Y : Tape n (a+a)) :=
    ((endpoints (Babai.Alt.singleton x) L Y).card:ℝ) < M
  let bad (Y : Tape n (a+a)) := Pᶜ.filter (fun x => small x Y)
  have upper : ν.mean (fun Y => ((bad Y).card:ℝ)) ≤ (n:ℝ)/1000 := by
    unfold bad
    rw [ν.mean_count Pᶜ small]
    have t := sum_le_card_nsmul Pᶜ (fun x => ν.prob (small x)) (1/1000)
      (fun x hx => bound x (mem_compl.mp hx))
    rw [nsmul_eq_mul] at t
    have q : (Pᶜ.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ Pᶜ).trans_eq (Fintype.card_fin n)
    linarith only [t,q]
  have good : ∃ Y ∈ B, ((bad Y).card:ℝ) ≤ (n:ℝ)/100 := by
    by_contra! neg
    have lo := ν.lower (fun Y => ((bad Y).card:ℝ)) ((n:ℝ)/100) (fun Y hY => (neg Y hY).le)
    linarith only [lo,upper,Nat.one_le_cast (α:=ℝ) |>.mpr hn]
  obtain ⟨Y,hY,ok⟩ := good
  exact ⟨Y,hY,bad Y,ok,fun x hx hy => le_of_not_gt (fun e =>
    hy (mem_filter.mpr ⟨mem_compl.mpr hx,e⟩))⟩

/-- One choice works for the vast majority of starts. The explicit prices
control the exposure error and the chances of meeting and transfer. -/
theorem many_starts
    (h : Model (tapes κ' V' (a+a)) P N p) (u : Room m N e)
    (t : Transfer κ V κ' V' k (a+a) δ) (ha : 10^6 ≤ (a:ℝ))
    (hn : 1 ≤ n) (cap : 2*L+4 ≤ m) (hk : L+L ≤ k) (hp : 1/4 ≤ p)
    (hm : 1 ≤ M) (tiny : 10^7*((L:ℝ)+1)*e ≤ 1)
    (cost : M*((L:ℝ)*(((L:ℝ)+1)*single N e) + ((a:ℝ)^L)⁻¹ + δ) ≤ ((16:ℝ)^L)⁻¹/10^5) :
    ∃ w ∈ pool F (a+a), ∃ bad : Finset (Fin n), (bad.card:ℝ) ≤ (n:ℝ)/100 ∧
      ∀ x : Fin n, x ∉ P → x ∉ bad →
        M ≤ ((endpoints (Babai.Alt.singleton x) L (produce V w)).card:ℝ) := by
  have a0 : 0 < a := Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [ha])
  have pp : 0 < p := by linarith
  have md : 0 ≤ M := zero_le_one.trans hm
  have dd : 0 ≤ δ := by
    obtain ⟨η,hη,_,bound⟩ := t.cert
    exact le_trans (by positivity) bound
  have cc : 0 ≤ meetingCost L N e := by
    have := u.prob h.pos
    unfold meetingCost
    positivity
  obtain ⟨pe,lo,hi,budget⟩ := paid hp h.one ha hm u.pos dd cc tiny cost
  have good (x : Fin n) (hx : x ∉ P) :
      (tapes κ V (a+a)).prob (fun Y =>
        ((endpoints (Babai.Alt.singleton x) L Y).card:ℝ) < M) ≤ 1/1000 := by
    have off : Disjoint (labels (Babai.Alt.singleton x)) P := by
      apply disjoint_left.mpr
      intro z hz hP
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact hx hP
    obtain ⟨f,g,c⟩ := path_moments h u t a0 (by linarith) hn cap hk hp pe off
    exact small_path_image a0 (pow_pos pp L) md (lo.trans f) (g.trans hi)
      ((mul_le_mul_of_nonneg_left c md).trans budget)
  obtain ⟨Y,hY,bad,few,large⟩ := simultaneous (tapes κ V (a+a)) hn good
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hY
  exact ⟨w,hw,bad,few,large⟩

end Babai.Alt.Reading
end
