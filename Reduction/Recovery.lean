import Reduction.Bank

noncomputable section -- Babai.ShortList
/-! Threshold lists from pointwise conditional probabilities. -/

open Real Finset
namespace Babai.Law
open Classical
variable {G X Y : Type*} {B : Finset G} (μ : Law B) {s : ℝ}

def shortlist [Fintype Y] (f : G → X) (g : G → Y) (s : ℝ) (x : X) :=
  univ.filter fun y => exp (-s) ≤ μ.posterior f g x y

lemma shortlist_card [Fintype Y] (f : G → X) (g : G → Y) (s : ℝ) (x : X) :
    ((μ.shortlist f g s x).card:ℝ) ≤ exp s := by
  rw [←inv_inv (exp s),←exp_neg,←one_div,le_div_iff₀ (by positivity)]
  apply le_trans _ (μ.post_sum f g x (D:=univ) (fun _ _ => mem_univ _))
  have h := card_nsmul_le_sum (μ.shortlist f g s x) (μ.posterior f g x) (exp (-s))
    (fun y hy => (mem_filter.mp hy).2)
  rw [nsmul_eq_mul] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => μ.post_nn f g x y)

lemma shortlist_cost [Fintype Y] (f : G → X) (g : G → Y) (s : ℝ) :
    s * (1-μ.prob (fun u => g u ∈ μ.shortlist f g s (f u))) ≤ μ.given f g := by
  rw [μ.chain,prob,← μ.const 1,← μ.mean_sub,← μ.scale]
  apply μ.mono_pos
  intro u _ hu
  by_cases a : g u ∈ μ.shortlist f g s (f u)
  · rw [bit_yes a,sub_self,mul_zero]
    exact neg_nonneg.mpr (log_nonpos (μ.post_nn _ _ _ _) (μ.post_le _ _ _ _))
  rw [bit_no a,sub_zero,mul_one]
  have d : μ.posterior f g (f u) (g u) < exp (-s) :=
    lt_of_not_ge (fun e => a (mem_filter.mpr ⟨mem_univ _,e⟩))
  have c := Real.log_lt_log (μ.post_pos f g hu) d
  rw [log_exp] at c
  linarith only [c]

end Babai.Law
end

noncomputable section -- Babai.LocalGuess
/-! A local list for an image conditional on a restriction of a word. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

def atLabel (x : Fin n) (w : A n) := w.val x
abbrev viewAt (I : Finset (Fin n)) := Law.seen atLabel I

def list (ν : Law C) (s : ℝ) (I : Finset (Fin n)) (x : Fin n) (w : A n) :=
  ν.shortlist (viewAt I) (atLabel x) s (viewAt I w)

def accepts (ν : Law C) (s : ℝ) (I : Finset (Fin n)) (x z : Fin n) (w : A n) :=
  w.val z ∈ list ν s I x w

def success (ν : Law C) (s : ℝ) (I : Finset (Fin n)) (x z : Fin n) :=
  ν.prob (accepts ν s I x z)

def trial (ν : Law C) (s : ℝ) (x z : Fin n) (I : Finset (Fin n)) (v : Sym n) :=
  success ν s I (v x) (v z)

lemma trial_size (ν : Law C) (s : ℝ) (x z : Fin n) (I : Finset (Fin n)) (v : Sym n) :
    |trial ν s x z I v| ≤ (n:ℝ) := by
  refine le_trans ((abs_of_nonneg (ν.prob_nonneg _)).le.trans (ν.prob_le_one _)) ?_
  exact Nat.one_le_cast.mpr (Nat.zero_lt_of_lt x.isLt)

lemma trial_queries (ν : Law C) (s : ℝ) (x z : Fin n) (I : Finset (Fin n)) :
    Queries {x,z} (trial ν s x z I) := by
  intro v w h
  rw [trial,trial,h x (by simp),h z (by simp)]

lemma list_size (ν : Law C) (s : ℝ) (I : Finset (Fin n)) (x : Fin n) (w : A n) :
    ((list ν s I x w).card:ℝ) ≤ exp s :=
  ν.shortlist_card _ _ _ _

lemma list_same (a : ∀ i ∈ I, v.val i = w.val i) :
    list ν s I x v = list ν s I x w := by
  have e : viewAt I v = viewAt I w := Law.seen_eq.mpr a
  rw [list,list,e]

lemma true_cost (ν : Law C) (s : ℝ) (I : Finset (Fin n)) (x : Fin n) :
    s*(1-success ν s I x x) ≤ ν.given (viewAt I) (atLabel x) :=
  ν.shortlist_cost _ _ _

lemma wrong_sum (ν : Law C) (s : ℝ) (I : Finset (Fin n)) (x : Fin n) :
    ∑ z, success ν s I x z ≤ exp s := by
  unfold success Law.prob
  rw [← ν.linear_sum _ (fun z w => bit (accepts ν s I x z w))]
  apply ν.cap
  intro w _
  refine le_trans ?_ (list_size ν s I x w)
  rw [bit_sum]
  exact Nat.cast_le.mpr (card_le_card_of_injOn w.val
    (fun _ hz => (mem_filter.mp hz).2) w.val.injective.injOn)

end Babai.Alt.Finish
end

noncomputable section -- Babai.IdealGuess
/-! The one-letter averages in the uniform permutation comparison. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

lemma swap_off (a : x ∉ I) (b : y ∉ I) : rename (Equiv.swap x y) I = I := by
  apply eq_of_subset_of_card_le _ (renamed_card _ _).ge
  intro z hz
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hz
  change (Equiv.swap x y) k ∈ I
  rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction)
    (by rintro rfl;contradiction)]
  exact hk

lemma together_to (a : x ∉ I) (b : y ∉ P) (e : I.card = P.card) :
    ∃ v : Sym n, rename v I = P ∧ v x = y := by
  obtain ⟨u,rfl⟩ := rename_to e
  exact ⟨Equiv.swap (u x) y * u,
    (rename_mul _ _ _).trans (swap_off (by simpa using a) b),Equiv.swap_apply_left _ _⟩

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

lemma wrong_average (ν : Law C) (s : ℝ) (I : Finset (Fin n)) (x : Fin n) :
    ∑ z, ideal ν s I x z ≤ exp s := by
  unfold ideal
  rw [← Law.linear_sum _ _ (fun z v => trial ν s x z (rename v I) v)]
  apply Law.cap
  intro v _
  exact le_trans (Equiv.sum_comp v (fun y => success ν s (rename v I) (v x) y)).le
    (wrong_sum ν s (rename v I) (v x))

lemma ideal_wrong_le (a : x ∉ I) (b : z ∉ I) (e : x ≠ z) :
    ((n:ℝ)-I.card-1)*ideal ν s I x z ≤ exp s := by
  have c : (((insert x I)ᶜ.card:ℕ):ℝ) = (n:ℝ)-I.card-1 := by
    have h := card_le_univ (insert x I)
    rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa only [Fintype.card_fin] using h),
      card_insert_of_notMem a,Nat.cast_add,Nat.cast_one]
    ring
  rw [←c,←nsmul_eq_mul]
  refine le_trans ?_ (wrong_average ν s I x)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (insert x I)ᶜ)
    (fun y _ _ => (randomPerm n).lower _ _ (fun _ _ => ν.prob_nonneg _)))
  apply card_nsmul_le_sum
  intro y hy
  simp only [mem_compl,mem_insert,not_or] at hy
  exact (ideal_wrong b hy.2 e (Ne.symm hy.1)).le

end Babai.Alt.Finish
end

noncomputable section -- Babai.MeanRecord
/-! High conditional entropy on a uniform t-set implies many
restrictions on most sets of size t. Only one layer is needed. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

def thin (ν : Law C) (t : ℕ) (s p : ℝ) :=
  ∀ I : Finset (Fin n), I.card = t → ∀ x ∉ I, ideal ν s I x x ≤ p

def width (C : Finset (A n)) (P : Finset (Fin n)) :=
  log ((C.image (viewAt P)).card:ℝ)

lemma thin.unknown (a : thin ν t s p) (hs : 0 ≤ s) (ht : t < n)
    (hi : I.card ≤ t) (hx : x ∉ I) :
    s*(1-p) ≤ (randomPerm n).mean
      (fun v => ν.given (viewAt (rename v I)) (atLabel (v x))) := by
  obtain ⟨P,sub,le,eq⟩ := exists_subsuperset_card_eq
    (show I ⊆ ({x}ᶜ : Finset (Fin n)) by simpa [subset_iff] using hx)
    hi (show t ≤ ({x}ᶜ : Finset (Fin n)).card by
      rw [card_compl,card_singleton,Fintype.card_fin];omega)
  have b : x ∉ P := fun hp => (mem_compl.mp (le hp)) (mem_singleton_self x)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (a P eq x b) 1) hs)
  rw [ideal,← (randomPerm n).const 1,← Law.mean_sub,← Law.scale]
  apply Law.mono
  intro v _
  apply le_trans (true_cost ν s (rename v P) (v x))
  exact ν.given_mono _ _ _ (fun _ _ _ _ e => Law.seen_sub (map_subset_map.mpr sub) e)

lemma thin.revealed (a : thin ν t s p) (hs : 0 ≤ s) (ht : t < n)
    (hi : I.card ≤ t) :
    I.card * (s*(1-p)) ≤ (randomPerm n).mean (fun v => ν.info (viewAt (rename v I))) := by
  induction I using Finset.induction_on with
  | empty => simp [viewAt,rename,Law.seen_empty,Law.const]
  | @insert x I hx ih =>
    rw [card_insert_of_notMem hx] at hi ⊢
    have d (v : Sym n) : ν.info (viewAt (rename v (insert x I))) =
        ν.info (viewAt (rename v I)) + ν.given (viewAt (rename v I)) (atLabel (v x)) := by
      rw [rename,map_insert]
      exact ν.info_insert atLabel _ _
    simp_rw [d]
    rw [Law.mean_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add (ih (by omega)) (a.unknown hs ht (by omega) hx)

lemma info_width (ν : Law C) (P : Finset (Fin n)) : ν.info (viewAt P) ≤ width C P := by
  apply ν.info_card _ (D:=C.image (viewAt P)) (fun _ hx => mem_image_of_mem _ hx) _ le_rfl
  exact Nat.cast_pos.mpr (card_pos.mpr (ν.nonempty.image _))

lemma thin.width_mean (a : thin ν t s p) (hs : 0 ≤ s) (ht : t < n) :
    t * (s*(1-p)) ≤ Cube.avg (layer (Fin n) t) (width C) := by
  obtain ⟨I,hI⟩ := layer_ready ht.le
  have hi := layer_mem.mp hI
  have b := a.revealed hs ht hi.le
  rw [←hi,←rename_mean I]
  apply b.trans
  exact Law.mono _ (fun _ _ => info_width _ _)

end Babai.Alt.Finish
end

noncomputable section -- Babai.BadCost
/-! A common exceptional-set bound for finite lists of tests. -/

open Real Finset
namespace Babai.Law
open Classical
variable {G X Y : Type*} {B : Finset G} (μ : Law B) {s : ℝ}

variable {c e r : ℝ}

lemma bad_cost (D : Finset X) (f : X → G → ℝ) (he : 0 < e)
    (h : ∀ x ∈ D, μ.mean (fun g => |f x g|) ≤ r) (price : D.card*r ≤ c*e) :
    μ.prob (fun g => ¬∀ x ∈ D, |f x g| ≤ e) ≤ c := by
  apply le_trans (μ.union_bound D (fun x g => e < |f x g|) (r:=r/e) ?_ ?_)
  · rwa [←mul_div_assoc,div_le_iff₀ he]
  · intro g _ b
    push Not at b
    exact b
  intro x hx
  rw [le_div_iff₀ he,mul_comm]
  exact (μ.markov (fun _ _ => abs_nonneg _) (fun _ _ a => a.le)).trans (h x hx)

lemma choose_ok {P : G → Prop} (a : μ.prob (fun x => ¬P x) < 1) : ∃ x ∈ B, P x := by
  by_contra! bad
  apply a.not_ge
  exact μ.lower _ _ (fun x hx => (bit_yes (bad x hx)).ge)

end Babai.Law
end

noncomputable section -- Babai.TryRecord
/-! A common set T on which all ordered input pairs pass the
nested-test tolerance. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

abbrev Aux (n : ℕ) := Finset (Fin n) × A n

def prompt (ν : Law C) (s : ℝ) (x z : Fin n) (a : Aux n × A n) :=
  accepts ν s (rename a.1.2.val a.1.1) (a.1.2.val x) (a.1.2.val z) a.2

def sample {T : Finset (Fin n)} (ht : (powersetCard t T).Nonempty) (μ : Law B) :=
  (Law.uniform ht).independent μ

def trialBias (μ : Law B) (ν : Law C) (s : ℝ) (t : ℕ) (T : Finset (Fin n))
    (x z : Fin n) :=
  Cube.avg (powersetCard t T) (discrepancy μ (trial ν s x z))

def accurate (μ : Law B) (ν : Law C) (s : ℝ) (t : ℕ) (T : Finset (Fin n)) :=
  ∀ x z, |trialBias μ ν s t T x z| ≤ (n:ℝ)⁻¹

lemma choose_accurate (a : Nest.Range n k t u d)
    (e : d ≤ k-1) (law : μ.Mixes (Tuples n k) (precision n k))
    (cost : (n:ℝ)^2 * Nest.rate n k t u d ≤ 1/2*(n:ℝ)⁻¹) (ν : Law C) (s : ℝ) :
    ∃ T : Finset (Fin n), T.card = u ∧ accurate μ ν s t T := by
  let ρ := Law.uniform (layer_ready a.bn.le)
  let f (p : Fin n × Fin n) (T : Finset (Fin n)) := trialBias μ ν s t T p.1 p.2
  have g (p : Fin n × Fin n) (_ : p ∈ univ) :
      ρ.mean (fun T => |f p T|) ≤ Nest.rate n k t u d := by
    have b := card_insert_le p.1 {p.2}
    rw [card_singleton] at b
    exact smaller a law (U:={p.1,p.2}) (by omega)
      (trial_queries ν s p.1 p.2) (trial_size ν s p.1 p.2)
  have n0 := a.large
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have c := ρ.bad_cost univ f (inv_pos.mpr np) g (c:=1/2)
    (by simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq] using cost)
  obtain ⟨T,hT,b⟩ := ρ.choose_ok (c.trans_lt (by norm_num))
  exact ⟨T,layer_mem.mp hT,fun x z => b (x,z) (mem_univ _)⟩

lemma trialBias_eq (ht : (powersetCard t T).Nonempty) (μ : Law B)
    (ν : Law C) (s : ℝ) (x z : Fin n) :
    trialBias μ ν s t T x z = ((sample ht μ).independent ν).prob (prompt ν s x z) -
      (Law.uniform ht).mean (fun I => ideal ν s I x z) := by
  exact (Law.uniform ht).mean_sub
    (fun D => μ.mean (fun v => trial ν s x z (rename v.val D) v.val))
    (fun D => ideal ν s D x z)

lemma accurate.true_lower (a : accurate μ ν s t T) (ht : (powersetCard t T).Nonempty)
    (b : ¬ thin ν t s p) (hx : x ∉ T) :
    p-(n:ℝ)⁻¹ ≤ ((sample ht μ).independent ν).prob (prompt ν s x x) := by
  unfold thin at b
  push Not at b
  obtain ⟨I,hi,y,hy,h⟩ := b
  have u := (abs_le.mp (a x x)).1
  rw [trialBias_eq ht] at u
  have q : p ≤ (Law.uniform ht).mean (fun D => ideal ν s D x x) := by
    apply Law.lower
    intro D hD
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hD
    exact h.le.trans_eq (ideal_eq hy (fun e => hx (sub e)) (hi.trans c.symm))
  linarith only [u,q]

lemma accurate.false_upper (a : accurate μ ν s t T) (ht : (powersetCard t T).Nonempty)
    (u : (n:ℝ)/6 ≤ (n:ℝ)-t-1) (hx : x ∉ T) (hz : z ∉ T) (e : x ≠ z) :
    ((sample ht μ).independent ν).prob (prompt ν s x z) ≤ 6*exp s/n+(n:ℝ)⁻¹ := by
  have b := (abs_le.mp (a x z)).2
  rw [trialBias_eq ht] at b
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt x.isLt)
  have q : (Law.uniform ht).mean (fun D => ideal ν s D x z) ≤ 6*exp s/n := by
    apply Law.cap
    intro D hD
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hD
    have r := ideal_wrong_le (ν:=ν) (s:=s) (I:=D) (fun g => hx (sub g)) (fun g => hz (sub g)) e
    rw [c] at r
    rw [le_div_iff₀ np]
    have w : 0 ≤ ideal ν s D x z :=
      (randomPerm n).lower _ _ (fun _ _ => ν.prob_nonneg _)
    linarith only [r,mul_le_mul_of_nonneg_right u w]
  linarith only [q,b]

end Babai.Alt.Finish
end

noncomputable section -- Babai.BatchProb
/-! Mixing an auxiliary iid law with a uniform list of words. -/

open Real Finset
namespace Babai.Law
open Classical
variable {G Y : Type*} {B : Finset G} {D : Finset Y} (μ : Law B) (hd : D.Nonempty)
  {m j : ℕ} {u : Finset (Fin m)} {P : G × Y → Prop} {s r : ℝ}

def batch (m : ℕ) := (μ.iid m).independent (uniform (pool_ready hd m))

def testAt (P : G × Y → Prop) (i : Fin m) (z : (Fin m → G) × (Fin m → Y)) :=
  P (z.1 i,z.2 i)

def frequent (P : G × Y → Prop) (j : ℕ) (z : (Fin m → G) × (Fin m → Y)) :=
  j ≤ (univ.filter fun i => testAt P i z).card

lemma batch_all (u : Finset (Fin m)) (P : G × Y → Prop) :
    (μ.batch hd m).prob (fun z => ∀ i ∈ u, testAt P i z) =
      (μ.independent (uniform hd)).prob P ^ u.card := by
  rw [batch,independent_prob,independent_prob]
  let f (i : Fin m) (x : G) := (uniform hd).prob (fun y => i ∈ u → P (x,y))
  have e (v : Fin m → G) :
      (uniform (pool_ready hd m)).prob (fun x => ∀ i ∈ u, testAt P i (v,x)) =
        ∏ i, f i (v i) := uniform_iid hd (fun i x => i ∈ u → P (v i,x))
  rw [(μ.iid m).congr (fun v _ => e v),μ.iid_product f]
  rw [← prod_subset (subset_univ u) (fun i _ hi => by
    unfold f
    simp [hi,prob,const])]
  rw [←prod_const]
  exact prod_congr rfl (fun i hi => by simp [f,hi])

lemma batch_one (P : G × Y → Prop) (i : Fin m) :
    (μ.batch hd m).prob (testAt P i) = (μ.independent (uniform hd)).prob P := by
  simpa using μ.batch_all hd {i} P

lemma batch_two (P : G × Y → Prop) {i l : Fin m} (e : i ≠ l) :
    (μ.batch hd m).prob (fun z => testAt P i z ∧ testAt P l z) =
      (μ.independent (uniform hd)).prob P ^ 2 := by
  simpa [e] using μ.batch_all hd {i,l} P

lemma frequent_up (h : (μ.independent (uniform hd)).prob P ≤ r) (j m : ℕ) :
    (μ.batch hd m).prob (frequent P j) ≤ 2^m*r^j := by
  let W := powersetCard j (univ : Finset (Fin m))
  apply le_trans ((μ.batch hd m).union_bound W (fun u z => ∀ i ∈ u, testAt P i z)
    (r:=r^j) ?_ ?_)
  · have v := ((μ.independent (uniform hd)).prob_nonneg P).trans h
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have c : W ⊆ (univ : Finset (Fin m)).powerset :=
      fun u _ => mem_powerset.mpr (subset_univ _)
    simpa only [card_powerset,card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
      Nat.cast_le (α:=ℝ) |>.mpr (card_le_card c)
  · intro z _ hz
    obtain ⟨u,e⟩ := powersetCard_nonempty.mpr
      (show j ≤ (univ.filter fun i => testAt P i z).card from hz)
    obtain ⟨hu,eq⟩ := mem_powersetCard.mp e
    exact ⟨u,mem_powersetCard.mpr ⟨subset_univ _,eq⟩,fun _ a => (mem_filter.mp (hu a)).2⟩
  intro u hu
  rw [batch_all,(mem_powersetCard.mp hu).2]
  exact pow_le_pow_left₀ (prob_nonneg _ _) h j

end Babai.Law
end

noncomputable section -- Babai.BatchTrue
/-! Concentration for the number of true positives. -/

open Real Finset
namespace Babai.Law
open Classical
variable {G Y : Type*} {B : Finset G} {D : Finset Y} (μ : Law B) (hd : D.Nonempty)
  {m j : ℕ} {u : Finset (Fin m)} {P : G × Y → Prop} {s r : ℝ}

lemma frequent_down
    (h : 1000 + 2*(j:ℝ) ≤ m*(μ.independent (uniform hd)).prob P) :
    (μ.batch hd m).prob (fun z => ¬frequent P j z) ≤ 1/100 := by
  let p := (μ.independent (uniform hd)).prob P
  let f := fun z : (Fin m → G) × (Fin m → Y) =>
    ((univ.filter fun i => testAt P i z).card:ℝ)
  have u : (μ.batch hd m).mean f = m*p := by
    unfold f
    rw [mean_count _ univ (testAt P)]
    simp only [batch_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,p]
  have v := (μ.batch hd m).second_count univ (testAt P) (sq_nonneg p)
    (fun _ _ _ _ a => (μ.batch_two hd P a).le)
  rw [card_univ,Fintype.card_fin] at v
  have t : 1000 + 2*(j:ℝ) ≤ m*p := h
  have g : 1000 ≤ m*p := by linarith only [t,Nat.cast_nonneg (α:=ℝ) j]
  have b : 0 < m*p := by linarith
  refine le_trans ((μ.batch hd m).prob_mono ?_) ((μ.batch hd m).half_bound f b ?_ ?_)
  · intro z _ ne
    have l : f z < j := Nat.cast_lt.mpr (not_le.mp ne)
    linarith only [l,t]
  · rw [u]
    linarith only [b]
  refine le_trans v ?_
  change (μ.batch hd m).mean f + _ ≤ _
  rw [u]
  linarith only [mul_le_mul_of_nonneg_right g b.le]

end Babai.Law
end

noncomputable section -- Babai.InputTally
/-! The expected number of recoverable inputs for the short-list rule. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Tails
abbrev Inputs (n m : ℕ) := Fin m → Aux n
variable {V : Inputs n (m+1)} {Y Z : ArrayG n (m+1)}

def located (ν : Law C) (s : ℝ) (j : ℕ) (T : Finset (Fin n))
    (V : Inputs n m) (Y : ArrayG n m) (x : Fin n) :=
  x ∈ T ∨ (Law.frequent (prompt ν s x x) j (V,Y) ∧
    ∀ z ∉ T, Law.frequent (prompt ν s x z) j (V,Y) → x = z)

def recovered (ν : Law C) (s : ℝ) (j : ℕ) (T : Finset (Fin n))
    (w : Inputs n m × ArrayG n m) := ∑ x, bit (located ν s j T w.1 w.2 x)

variable (ht : (powersetCard t T).Nonempty) (hc : C.Nonempty)

lemma located_lower (a : accurate μ (Law.uniform hc) s t T)
    (b : ¬thin (Law.uniform hc) t s p) (u : (n:ℝ)/6 ≤ (n:ℝ)-t-1)
    (yes : 1000 + 2*(j:ℝ) ≤ m*(p-(n:ℝ)⁻¹))
    (no : (n:ℝ)*(2^m*(6*exp s/n+(n:ℝ)⁻¹)^j) ≤ 1/100) (x : Fin n) :
    98/100 ≤ ((sample ht μ).batch hc m).prob
      (fun w => located (Law.uniform hc) s j T w.1 w.2 x) := by
  let ρ := (sample ht μ).batch hc m
  let pass (z : Fin n) := Law.frequent (m:=m) (prompt (Law.uniform hc) s x z) j
  by_cases hx : x ∈ T
  · exact ρ.lower _ _ (fun w _ => by simp [located,hx];norm_num)
  have d : ρ.prob (fun w => ¬pass x w) ≤ 1/100 :=
    (sample ht μ).frequent_down hc
      (yes.trans (mul_le_mul_of_nonneg_left (a.true_lower ht b hx) (Nat.cast_nonneg _)))
  let Bad := fun w => ∃ z ∉ T, x ≠ z ∧ pass z w
  have f : ρ.prob Bad ≤ 1/100 := by
    conv at no => lhs;lhs;rw [←Fintype.card_fin n,←card_univ]
    refine le_trans (ρ.union_bound univ (fun z w => z ∉ T ∧ x ≠ z ∧ pass z w) ?_ ?_) no
    · rintro w _ ⟨z,hz,e⟩;exact ⟨z,mem_univ _,hz,e⟩
    intro z _
    by_cases k : z ∉ T ∧ x ≠ z
    · apply le_trans _ ((sample ht μ).frequent_up hc (a.false_upper ht u hx k.1 k.2) j m)
      exact ρ.prob_mono (fun _ _ e => e.2.2)
    apply ρ.cap
    intro w _
    rw [bit_no (fun v => k ⟨v.1,v.2.1⟩)]
    positivity
  have w : ρ.prob (fun y => ¬located (Law.uniform hc) s j T y.1 y.2 x) ≤ 1/100+1/100 := by
    refine le_trans (ρ.split_le ?_) (add_le_add d f)
    intro y _ fail
    by_cases h : pass x y
    · right
      by_contra bad
      exact fail (Or.inr ⟨h,fun z hz he => of_not_not fun ne => bad ⟨z,hz,ne,he⟩⟩)
    exact Or.inl h
  rw [ρ.complement] at w
  linarith only [w]

lemma tally_lower (a : accurate μ (Law.uniform hc) s t T)
    (b : ¬thin (Law.uniform hc) t s p) (u : (n:ℝ)/6 ≤ (n:ℝ)-t-1)
    (yes : 1000 + 2*(j:ℝ) ≤ m*(p-(n:ℝ)⁻¹))
    (no : (n:ℝ)*(2^m*(6*exp s/n+(n:ℝ)⁻¹)^j) ≤ 1/100) :
    n*(98/100) ≤ ((sample ht μ).batch hc m).mean (recovered (Law.uniform hc) s j T) := by
  have l := sum_le_sum (s:=univ) (fun x _ => located_lower ht hc a b u yes no x)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  unfold recovered
  rw [((sample ht μ).batch hc m).linear_sum univ (fun x w => bit (located (Law.uniform hc) s j T w.1 w.2 x))]
  exact l

end Babai.Alt.Finish
end
