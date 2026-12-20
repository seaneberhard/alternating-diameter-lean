import Quantitative.Terminal

/-!
# Decoding by conditional log probabilities

A single score uses all the posterior probabilities of a trial. The true
label is controlled by a negative exponential moment. A wrong label has
a bounded positive exponential moment, so all the wrong labels can be
discarded at once. The same record determines the scores under transfer.
-/

noncomputable section
open Real Finset
namespace Babai.Law
variable {G Y : Type*} {B : Finset G} {D : Finset Y}
  (μ : Law B) (hd : D.Nonempty) {m : ℕ}

lemma batch_product (f : G × Y → ℝ) :
    (μ.batch hd m).mean (fun z => ∏ i, f (z.1 i,z.2 i)) =
      (μ.independent (uniform hd)).mean f ^ m := by
  change (μ.iid m).mean (fun v => (uniform (pool_ready hd m)).mean
    (fun x => ∏ i, f (v i,x i))) = (μ.mean (fun v => (uniform hd).mean
      (fun x => f (v,x)))) ^ m
  have e (v : Fin m → G) : (uniform (pool_ready hd m)).mean (fun x => ∏ i, f (v i,x i)) =
      ∏ i, (uniform hd).mean (fun x => f (v i,x)) :=
    uniform_product hd (fun i x => f (v i,x))
  rw [(μ.iid m).congr (fun v _ => e v),μ.iid_product (fun _ v =>
    (uniform hd).mean (fun x => f (v,x))),prod_const,card_univ,Fintype.card_fin]

lemma batch_exp (f : G × Y → ℝ) (s : ℝ) :
    (μ.batch hd m).mean (fun z => exp (s * ∑ i, f (z.1 i,z.2 i))) =
      (μ.independent (uniform hd)).mean (fun v => exp (s*f v)) ^ m := by
  simp_rw [mul_sum,Real.exp_sum]
  exact μ.batch_product hd (fun v => exp (s*f v))

end Babai.Law
end

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Scores
open Classical Nest Cube Finish
variable {n k d m t i j u a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

lemma exp_one_way (b : ℝ) (M : ℕ) (h : b ≤ (101/100:ℝ)^M) :
    b ≤ exp ((M:ℝ)/100) := by
  rw [show (M:ℝ)/100 = (M:ℝ)*(1/100) by ring, Real.exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (by norm_num)
    (by linarith only [Real.add_one_le_exp (1/100)]) _)

lemma chord {y : ℝ} (hp : 0 ≤ y) (hu : y ≤ 1) :
    exp (-2*y) ≤ 1 - 17/20*y := by
  have b : exp (-2) ≤ 3/20 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    have z := exp_one_way 7 200 (by norm_num)
    norm_num at z
    linarith only [z]
  have l : exp (-2*y)*(2*y+1) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*y)) (exp_pos _).le).trans_eq ?_
    rw [←exp_add,show -2*y+2*y=0 by ring,exp_zero]
  have r : exp (-2*y)*(-2+2*y+1) ≤ 3/20 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2+2*y)) (exp_pos _).le) ?_
    rw [←exp_add,show -2*y+(-2+2*y) = -2 by ring]
    exact b
  linarith only [mul_le_mul_of_nonneg_right l (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right r hp]

def value (ν : Law C) (I : Finset (Fin n)) (x z : Fin n) (w : A n) :=
  log (max 1 ((n:ℝ)*ν.posterior (viewAt I) (atLabel x) (viewAt I w) (atLabel z w)))

def targetRate (n : ℕ) := -2/log (n:ℝ)

def score (ν : Law C) (s : ℝ) (I : Finset (Fin n)) (x z : Fin n) :=
  ν.mean fun w => exp (s*value ν I x z w)

def trial (ν : Law C) (s : ℝ) (x z : Fin n) (I : Finset (Fin n)) (v : Sym n) :=
  score ν s I (v x) (v z)

lemma trial_size (ν : Law C) {s : ℝ} (hs : s ≤ 1) (x z : Fin n)
    (I : Finset (Fin n)) (v : Sym n) :
    |trial ν s x z I v| ≤ (n:ℝ) := by
  unfold trial score
  rw [abs_of_nonneg (ν.lower _ 0 (fun _ _ => (exp_pos _).le))]
  apply ν.cap
  intro w _
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt x.isLt)
  unfold value
  refine le_trans (exp_le_exp.mpr (mul_le_of_le_one_left (log_nonneg (le_max_left _ _)) hs)) ?_
  rw [exp_log (zero_lt_one.trans_le (le_max_left _ _))]
  exact max_le hn (mul_le_of_le_one_right (Nat.cast_nonneg _) (ν.post_le _ _ _ _))

lemma trial_queries (ν : Law C) (s : ℝ) (x z : Fin n) (I : Finset (Fin n)) :
    Queries {x,z} (trial ν s x z I) := by
  intro v w h
  rw [trial,trial,h x (by simp),h z (by simp)]

lemma true_entropy (hn : Large n) (ν : Law C) (I : Finset (Fin n)) (x : Fin n) :
    20/17*log (n:ℝ)*(score ν (targetRate n) I x x-3/20) ≤ ν.given (viewAt I) (atLabel x) := by
  rw [ν.chain,score,←ν.const (3/20),←ν.mean_sub,←ν.scale]
  apply ν.mono_pos
  intro w _ hw
  let p := ν.posterior (viewAt I) (atLabel x) (viewAt I w) (atLabel x w)
  have hp : 0 < p := ν.post_pos _ _ hw
  have b : max 1 ((n:ℝ)*p) ≤ n :=
    max_le hn.one.le (mul_le_of_le_one_right hn.pos.le (ν.post_le _ _ _ _))
  let a := value ν I x x w
  have lo : 0 ≤ a := log_nonneg (le_max_left _ _)
  have hi : a ≤ log (n:ℝ) := log_le_log (zero_lt_one.trans_le (le_max_left _ _)) b
  have c : log (n:ℝ)+log p ≤ a := by
    rw [←log_mul hn.pos.ne' hp.ne']
    exact log_le_log (mul_pos hn.pos hp) (le_max_right _ _)
  have h := chord (div_nonneg lo hn.plus.le) ((div_le_one hn.plus).mpr hi)
  rw [show -2*(a/log (n:ℝ)) = -2/log (n:ℝ)*a by ring] at h
  have f := mul_le_mul_of_nonneg_right h hn.plus.le
  rw [sub_mul,one_mul,show 17/20*(a/log (n:ℝ))*log (n:ℝ) = 17/20*a by
    rw [mul_assoc,div_mul_cancel₀ _ hn.plus.ne']] at f
  change 20/17*log (n:ℝ)*(exp (targetRate n*a)-3/20) ≤ -log p
  unfold targetRate
  linarith only [f,c]

lemma wrong_sum (ν : Law C) (I : Finset (Fin n)) (x : Fin n) :
    ∑ z, score ν 1 I x z ≤ 2*(n:ℝ) := by
  unfold score
  rw [← ν.linear_sum _ (fun z w => exp (1*value ν I x z w))]
  apply ν.cap
  intro w _
  let f := ν.posterior (viewAt I) (atLabel x) (viewAt I w)
  have e : ∑ z, f (w.val z) ≤ 1 :=
    (Equiv.sum_comp w.val f).le.trans (ν.post_sum _ _ _ (D:=univ) (fun _ _ => mem_univ _))
  apply le_trans (b:=∑ z, (1+(n:ℝ)*f (w.val z)))
  · apply sum_le_sum
    intro z _
    rw [one_mul,value,exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    have f0 : 0 ≤ f (w.val z) := ν.post_nn _ _ _ _
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n)]
def ideal (ν : Law C) (s : ℝ) (I : Finset (Fin n)) (x z : Fin n) :=
  (randomPerm n).mean (fun v => trial ν s x z (rename v I) v)

lemma ideal_eq (a : x ∉ I) (b : y ∉ P) (e : I.card = P.card) :
    ideal ν s I x x = ideal ν s P y y := by
  obtain ⟨v,rfl,rfl⟩ := together_to a b e
  refine Eq.trans (perm_right v (fun u => trial ν s x x (rename u I) u)).symm ?_
  apply Law.congr
  intro u _
  rw [rename_mul]
  rfl

lemma ideal_wrong (b : z ∉ I) (c : y ∉ I) (e : x ≠ z) (f : x ≠ y) :
    ideal ν s I x z = ideal ν s I x y := by
  refine Eq.trans (perm_right (Equiv.swap z y)
    (fun u => trial ν s x z (rename u I) u)).symm ?_
  apply Law.congr
  intro u _
  rw [rename_mul,swap_off b c,trial,trial,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne e f]

lemma wrong_average (ν : Law C) (I : Finset (Fin n)) (x : Fin n) :
    ∑ z, ideal ν 1 I x z ≤ 2*(n:ℝ) := by
  unfold ideal
  rw [← Law.linear_sum _ _ (fun z v => trial ν 1 x z (rename v I) v)]
  apply Law.cap
  intro v _
  exact le_trans (Equiv.sum_comp v (fun y => score ν 1 (rename v I) (v x) y)).le
    (wrong_sum ν (rename v I) (v x))

lemma ideal_wrong_le (a : x ∉ I) (b : z ∉ I) (e : x ≠ z) :
    ((n:ℝ)-I.card-1)*ideal ν 1 I x z ≤ 2*(n:ℝ) := by
  have c : (((insert x I)ᶜ.card:ℕ):ℝ) = (n:ℝ)-I.card-1 := by
    have h := card_le_univ (insert x I)
    rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa only [Fintype.card_fin] using h),
      card_insert_of_notMem a,Nat.cast_add,Nat.cast_one]
    ring
  rw [←c,←nsmul_eq_mul]
  refine le_trans ?_ (wrong_average ν I x)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (insert x I)ᶜ)
    (fun y _ _ => (randomPerm n).lower _ _ (fun _ _ => ν.lower _ 0 (fun _ _ => (Real.exp_pos _).le))))
  apply card_nsmul_le_sum
  intro y hy
  simp only [mem_compl,mem_insert,not_or] at hy
  exact (ideal_wrong b hy.2 e (Ne.symm hy.1)).le


def posteriorScore (ν : Law C) (x z : Fin n) (a : Aux n × A n) :=
  value ν (rename a.1.2.val a.1.1) (a.1.2.val x) (a.1.2.val z) a.2

def tilt (x z : Fin n) : ℝ := if x = z then targetRate n else 1

def control (ν : Law C) (t : ℕ) (p : ℝ) :=
  ∀ I : Finset (Fin n), I.card = t → ∀ x ∉ I, p ≤ ideal ν (targetRate n) I x x

def bias (μ : Law B) (ν : Law C) (t : ℕ) (T : Finset (Fin n))
    (x z : Fin n) :=
  Cube.avg (powersetCard t T) (discrepancy μ (trial ν (tilt x z) x z))

def stable (μ : Law B) (ν : Law C) (t : ℕ) (T : Finset (Fin n)) :=
  ∀ x z, |bias μ ν t T x z| ≤ (n:ℝ)⁻¹

lemma choose_stable (a : Nest.Range n k t u d)
    (e : d ≤ k-1) (law : μ.Mixes (Tuples n k) (precision n k))
    (cost : (n:ℝ)^2 * Nest.rate n k t u d ≤ 1/2*(n:ℝ)⁻¹) (ν : Law C) :
    ∃ T : Finset (Fin n), T.card = u ∧ stable μ ν t T := by
  let ρ := Law.uniform (layer_ready a.bn.le)
  let f (p : Fin n × Fin n) (T : Finset (Fin n)) := bias μ ν t T p.1 p.2
  have g (p : Fin n × Fin n) (_ : p ∈ univ) :
      ρ.mean (fun T => |f p T|) ≤ Nest.rate n k t u d := by
    have b := card_insert_le p.1 {p.2}
    rw [card_singleton] at b
    exact smaller a law (U:={p.1,p.2}) (by omega)
      (trial_queries ν (tilt p.1 p.2) p.1 p.2) (trial_size ν (s:=tilt p.1 p.2) (by
        unfold tilt targetRate
        split
        · exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.log_natCast_nonneg _)).trans zero_le_one
        exact le_rfl) p.1 p.2)
  have n0 := a.large
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have c := ρ.bad_cost univ f (inv_pos.mpr np) g (c:=1/2)
    (by simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq] using cost)
  obtain ⟨T,hT,b⟩ := ρ.choose_ok (c.trans_lt (by norm_num))
  exact ⟨T,layer_mem.mp hT,fun x z => b (x,z) (mem_univ _)⟩

lemma bias_eq (ht : (powersetCard t T).Nonempty) (μ : Law B)
    (ν : Law C) (x z : Fin n) :
    bias μ ν t T x z = ((sample ht μ).independent ν).mean (fun a => exp (tilt x z * posteriorScore ν x z a)) -
      (Law.uniform ht).mean (fun I => ideal ν (tilt x z) I x z) := by
  exact (Law.uniform ht).mean_sub
    (fun D => μ.mean (fun v => trial ν (tilt x z) x z (rename v.val D) v.val))
    (fun D => ideal ν (tilt x z) D x z)


lemma stable.true_bound (a : stable μ ν t T) (ht : (powersetCard t T).Nonempty)
    (b : ¬control ν t p) (hx : x ∉ T) :
    ((sample ht μ).independent ν).mean (fun w => exp (targetRate n * posteriorScore ν x x w))
      ≤ p+(n:ℝ)⁻¹ := by
  unfold control at b
  push Not at b
  obtain ⟨I,hi,y,hy,h⟩ := b
  have u := (abs_le.mp (a x x)).2
  rw [bias_eq ht,tilt,ite_eq_left rfl] at u
  have q : (Law.uniform ht).mean (fun D => ideal ν (targetRate n) D x x) ≤ p := by
    apply Law.cap
    intro D hD
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hD
    exact le_trans (ideal_eq (fun e => hx (sub e)) hy (c.trans hi.symm)).le h.le
  linarith only [u,q]

lemma stable.false_bound (hn : Large n) (a : stable μ ν t T) (ht : (powersetCard t T).Nonempty)
    (u : (n:ℝ)/6 ≤ (n:ℝ)-t-1) (hx : x ∉ T) (hz : z ∉ T) (e : x ≠ z) :
    ((sample ht μ).independent ν).mean (fun w => exp (1 * posteriorScore ν x z w)) ≤ 13 := by
  have b := (abs_le.mp (a x z)).2
  rw [bias_eq ht,tilt,ite_eq_right e] at b
  have q : (Law.uniform ht).mean (fun D => ideal ν 1 D x z) ≤ 12 := by
    apply Law.cap
    intro D hD
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hD
    have r := ideal_wrong_le (ν:=ν) (I:=D) (fun g => hx (sub g)) (fun g => hz (sub g)) e
    rw [c] at r
    have w : 0 ≤ ideal ν 1 D x z :=
      (randomPerm n).lower _ _ (fun _ _ => ν.lower _ _ (fun _ _ => (exp_pos _).le))
    apply le_of_mul_le_mul_left _ hn.pos
    linarith only [r,mul_le_mul_of_nonneg_right u w]
  linarith only [b,q,inv_le_one_of_one_le₀ hn.one.le]

def bound (n : ℕ) (p : ℝ) := 20/17*log (n:ℝ)*(p-3/20)

namespace control
variable (h : control ν t p)
include h

lemma unknown (hn : Large n) (ht : t < n)
    (hi : I.card ≤ t) (hx : x ∉ I) :
    bound n p ≤ (randomPerm n).mean
      (fun v => ν.given (viewAt (rename v I)) (atLabel (v x))) := by
  obtain ⟨P,sub,le,eq⟩ := exists_subsuperset_card_eq
    (show I ⊆ ({x}ᶜ : Finset (Fin n)) by simpa [subset_iff] using hx)
    hi (show t ≤ ({x}ᶜ : Finset (Fin n)).card by
      rw [card_compl,card_singleton,Fintype.card_fin];omega)
  have b : x ∉ P := fun hp => (mem_compl.mp (le hp)) (mem_singleton_self x)
  have m : 0 ≤ 20/17*log (n:ℝ) := by have := hn.plus;positivity
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (h P eq x b) (3/20)) m)
  rw [ideal,← (randomPerm n).const (3/20),← Law.mean_sub,← Law.scale]
  apply Law.mono
  intro v _
  apply le_trans (true_entropy hn ν (rename v P) (v x))
  exact ν.given_mono _ _ _ (fun _ _ _ _ e => Law.seen_sub (map_subset_map.mpr sub) e)

end control

end Babai.Alt.Scores
end
