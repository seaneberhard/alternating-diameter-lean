import Reduction.ReadPieces
import Reduction.ReadWrong
import Reduction.ReadCommute

/-! Reading version of §8. The tests on pieces use all colours.
The two error bounds concern the original pair of independent draws.
In particular the left-hand test is analysed with the correct right
factor, without conditioning on success of the first test. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical

variable {n m t q N : ℕ} {S B U : Finset (A n)} {μ : Law B} {r : ℝ}
  {g a b u V W : A n} {T : Finset (Fin n)} {x : Fin n}

/-- Choose, once for each letter on a long cycle, the piece used to decode it. -/
def UsesPieces (g : A n) (t : ℕ) (P : Fin n → Finset (Fin n)) : Prop :=
  ∀ x, x ∉ shortCycles g t →
    x ∈ P x ∧ t ≤ (P x).card ∧ (P x).card ≤ 2*t ∧
      ∃ y, P x = segment g y (P x).card

lemma choosePieces (g : A n) (ht : 0 < t) : ∃ P, UsesPieces g t P := by
  obtain ⟨Q,_,cov,sizes⟩ := split_pieces g ht
  have h : ∀ x : Fin n, ∃ T : Finset (Fin n), x ∉ shortCycles g t →
      x ∈ T ∧ t ≤ T.card ∧ T.card ≤ 2*t ∧ ∃ y, T = segment g y T.card := by
    intro x
    by_cases hx : x ∈ shortCycles g t
    · exact ⟨∅, fun h => (h hx).elim⟩
    have hx' : x ∈ Q.biUnion id := by rw [cov]; exact mem_compl.mpr hx
    obtain ⟨T,hT,hxT⟩ := mem_biUnion.mp hx'
    exact ⟨T,fun _ => ⟨hxT,sizes T hT⟩⟩
  choose P hP using h
  exact ⟨P,hP⟩

/-- On a cycle segment, equality at one position suffices to identify a
commuting restriction. -/
lemma piece_agree {c d : A n} (hc : c*g = g*c) (hd : d*g = g*d)
    (h : ∃ y, T = segment g y T.card) (hx : x ∈ T) {z : Fin n} (hz : z ∈ T) :
    c.val z = d.val z ↔ c.val x = d.val x := by
  obtain ⟨y,hy⟩ := h
  rw [hy] at hx hz
  exact (segment_agree hc hd hz).trans (segment_agree hc hd hx).symm

/-- The conjugate in the record is inverted, as in Z = a V b Y⁻¹. -/
def recordZ (a b u W V : A n) := word a b u⁻¹ W V

lemma recordZ_eq (a b u W V : A n) :
    recordZ a b u W V = a * V * b * (W*u*W⁻¹)⁻¹ := by
  simp only [recordZ, word, signal, mul_inv_rev, inv_inv, mul_assoc]

def PieceDecoded (U : Finset (A n)) (P : Fin n → Finset (Fin n)) (g a b u : A n)
    (p : A n × A n) (x : Fin n) :=
  Decodes U x a (fun d => testL (P x) (log (n:ℝ)) a b u⁻¹ d p) ∧
  Decodes U x b (fun d => testR (P x) g (log (n:ℝ)) a b u⁻¹ d p)

variable {P : Fin n → Finset (Fin n)}

/-- At a prescribed letter both restrictions are determined except on an
event of probability at most 1/40. -/
lemma pieceDecoded_bound (hn : 1000000 ≤ n)
    (hc : ∀ d ∈ U, d*g = g*d) (ha : a ∈ U) (hb : b ∈ U)
    (hx : x ∈ P x) (seg : ∃ y, P x = segment g y (P x).card)
    (trueL : (μ.independent μ).prob (fun p => ¬ testL (P x) (log (n:ℝ)) a b u⁻¹ a p) ≤ 11/1000)
    (trueR : (μ.independent μ).prob (fun p => ¬ testR (P x) g (log (n:ℝ)) a b u⁻¹ b p) ≤ 11/1000)
    (falseL : ∀ d : A n, (∀ z ∈ P x, a.val z ≠ d.val z) →
      (μ.independent μ).prob (testL (P x) (log (n:ℝ)) a b u⁻¹ d) ≤ 2/(n:ℝ)^2)
    (falseR : ∀ d : A n, (∀ z ∈ P x, b.val z ≠ d.val z) →
      (μ.independent μ).prob (testR (P x) g (log (n:ℝ)) a b u⁻¹ d) ≤ 2/(n:ℝ)^2) :
    (μ.independent μ).prob (fun p => ¬ PieceDecoded U P g a b u p x) ≤ 1/40 := by
  have hl : (μ.independent μ).prob
      (fun p => ¬ Decodes U x a (fun d => testL (P x) (log (n:ℝ)) a b u⁻¹ d p)) ≤ 1/80 := by
    refine decode_bound _ (testL (P x) (log (n:ℝ)) a b u⁻¹) hn ?_ trueL ?_
    · intro c hcu d hdu he p
      have e (R : A n) : leftScore (P x) R c = leftScore (P x) R d := by
        apply filter_congr
        intro z hz
        rw [(piece_agree (hc _ hcu) (hc _ hdu) seg hx hz).mpr he]
      unfold testL
      rw [e]
    intro d hd he
    exact falseL d fun z hz => mt (piece_agree (hc _ ha) (hc _ hd) seg hx hz).mp he
  have hr : (μ.independent μ).prob
      (fun p => ¬ Decodes U x b (fun d => testR (P x) g (log (n:ℝ)) a b u⁻¹ d p)) ≤ 1/80 := by
    refine decode_bound _ (testR (P x) g (log (n:ℝ)) a b u⁻¹) hn ?_ trueR ?_
    · intro c hcu d hdu he p
      have e (Z V : A n) : colourScore (P x) g Z V c = colourScore (P x) g Z V d := by
        apply filter_congr
        intro z hz
        rw [(piece_agree (hc _ hcu) (hc _ hdu) seg hx hz).mpr he]
      unfold testR
      rw [e]
    intro d hd he
    exact falseR d fun z hz => mt (piece_agree (hc _ hb) (hc _ hd) seg hx hz).mp he
  refine le_trans ((μ.independent μ).split_le ?_) ((add_le_add hl hr).trans (by norm_num))
  exact fun _ _ hbad => not_and_or.mp hbad

def badLetters (U : Finset (A n)) (P : Fin n → Finset (Fin n))
    (g a b u : A n) (p : A n × A n) :=
  univ.filter fun x => ¬ PieceDecoded U P g a b u p x

/-- A tenth of the letters can be discarded while decoding both words. -/
def twoGood (U : Finset (A n)) (P : Fin n → Finset (Fin n))
    (g a b u : A n) (p : A n × A n) : Prop :=
  10 * (badLetters U P g a b u p).card < n

lemma twoGood_prob (hn : 0 < n)
    (hs : 100*(shortCycles g t).card ≤ n)
    (h : ∀ x ∉ shortCycles g t,
      (μ.independent μ).prob (fun p => ¬ PieceDecoded U P g a b u p x) ≤ 1/40) :
    1/2 ≤ (μ.independent μ).prob (twoGood U P g a b u) := by
  let ν := μ.independent μ
  let D := shortCycles g t
  let F (x : Fin n) (p : A n × A n) := ¬ PieceDecoded U P g a b u p x
  have hb (x : Fin n) (_ : x ∈ univ) : ν.prob (F x) ≤ 1/40 + bit (x ∈ D) := by
    by_cases hd : x ∈ D
    · rw [bit_yes hd]
      exact (ν.prob_le_one _).trans (by norm_num)
    rw [bit_no hd,add_zero]
    exact h x hd
  have ha : ν.mean (fun p => ((badLetters U P g a b u p).card:ℝ)) ≤
      (n:ℝ)*(1/40) + D.card := by
    unfold badLetters
    rw [ν.mean_count univ F]
    apply le_trans (sum_le_sum hb)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,bit_sum]
    have he : (univ.filter fun i => i ∈ D) = D := by ext; simp
    rw [he,card_univ,Fintype.card_fin]
  have hf : ((n:ℝ)/10) * ν.prob (fun p => ¬ twoGood U P g a b u p) ≤
      (n:ℝ)*(1/40) + D.card := by
    refine le_trans (ν.markov (fun _ _ => by positivity) ?_) ha
    intro p _ hp
    have e : (n:ℝ) ≤ 10*((badLetters U P g a b u p).card:ℝ) := by
      exact_mod_cast (le_of_not_gt hp : n ≤ 10*(badLetters U P g a b u p).card)
    linarith only [e]
  rw [ν.complement] at hf
  have hd : 100*(D.card:ℝ) ≤ n := by exact_mod_cast hs
  have np : 0 < (n:ℝ) := by positivity
  change 1/2 ≤ ν.prob (twoGood U P g a b u)
  apply le_of_mul_le_mul_left _ np
  linarith only [hd,np,hf]

private lemma goodAt (hx : x ∉ badLetters U P g a b u (W,V)) :
    PieceDecoded U P g a b u (W,V) x := by
  simpa [badLetters] using hx

/-- Decode the right factor by colour, then the left factor by equality.
The same right factor must be used for both left-hand tests. -/
theorem recoverZ {a' b' u' : A n} (hiso : Isolated S (12*r)) (hr : 0 ≤ r)
    (hU : U ⊆ ball S (6*r))
    (ha : a ∈ U) (hb : b ∈ U) (ha' : a' ∈ U) (hb' : b' ∈ U)
    (h : twoGood U P g a b u (W,V)) (h' : twoGood U P g a' b' u' (W,V))
    (he : recordZ a b u W V = recordZ a' b' u' W V) :
    (a,b,u) = (a',b',u') := by
  unfold twoGood at h h'
  unfold recordZ at he
  have hd : 4*(badLetters U P g a b u (W,V)).card ≤ n := by omega
  have hd' : 4*(badLetters U P g a' b' u' (W,V)).card ≤ n := by omega
  have eb : b = b' := by
    refine hiso.agree hr (hU hb) (hU hb') hd hd' ?_
    intro x hx hx'
    symm
    apply (goodAt hx).2.2 _ hb'
    change 60*log (n:ℝ) ≤ ((colourScore (P x) g (word a b u⁻¹ W V) V b').card:ℝ)
    rw [he]
    exact (goodAt hx').2.1
  subst b'
  have ea : a = a' := by
    refine hiso.agree hr (hU ha) (hU ha') hd hd' ?_
    intro x hx hx'
    symm
    apply (goodAt hx).1.2 _ ha'
    change 60*log (n:ℝ) ≤ ((leftScore (P x) (readLeft (word a b u⁻¹ W V) (V*b)) a').card:ℝ)
    rw [he]
    exact (goodAt hx').1.1
  subst a'
  have eu : u = u' := inv_injective (mul_left_cancel (mul_right_cancel (mul_left_cancel he)))
  rw [eu]

theorem countZ {F : Finset (A n)} (μ : Law (ball S r))
    (hr : 0 ≤ r) (hiso : Isolated S (12*r))
    (hU : U ⊆ ball S (6*r)) (hF : F ⊆ ball S (3*r))
    (hp : ∀ a ∈ U, ∀ b ∈ U, ∀ u ∈ F,
      1/2 ≤ (μ.independent μ).prob (twoGood U P g a b u)) :
    U.card * (U.card * F.card) ≤ 2*(ball S (18*r)).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := recordZ d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) := twoGood U P g d.1 d.2.1 d.2.2
  rw [← card_product,← card_product]
  refine (μ.independent μ).coding X _ E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx
    exact hp a hx.1 b hx.2.1 u hx.2.2
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact word_length hr (hU hx.1) (hU hx.2.1) (mem_ball_inv (hF hx.2.2)) hp.1 hp.2
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact recoverZ hiso hr hU hx.1 hx.2.1 hy.1 hy.2.1

private lemma fixed_inv_eq (u : A n) : fixed u⁻¹ = fixed u := by
  ext x
  rw [mem_fixed,mem_fixed]
  change u.val.symm x = x ↔ u.val x = x
  rw [u.val.symm_apply_eq,eq_comm]

/-- Only divisors of the power used to form the signal enter the count. -/
lemma powerCount (fam : Family g N m) (powers : ShortPowers S r g N)
    (hr : 0 ≤ r) (hiso : Isolated S (18*r))
    {j : ℕ} (hj : 0 < j) (hj' : j ≤ N) :
    (ball S r).card ≤ (commuters S (6*r) g).card * (conjugates S r (g^j)).card := by
  have sub : commuters S (6*r) (g^j) ⊆ commuters S (6*r) g := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_commuters.mp hv
    refine mem_commuters.mpr ⟨hv,commuteOfDivisors hj hr (by positivity)
      (fun p hp _ => fam.sparse p hp)
      (fun d hd lt => powers d (Nat.pos_of_dvd_of_pos hd hj) (lt.le.trans hj')) ?_ hv he⟩
    intro u hu ne
    have h := hiso u (ball_mono (by linarith : 2*(6*r)+2*r ≤ 18*r) hu) ne
    omega
  exact (conjugates_card S hr (g^j)).trans (Nat.mul_le_mul_right _ (card_le_card sub))

/-- The uniform test bounds are used for each fixed input triple.
Averaging gives a single pair of words which distinguishes half the triples. -/
theorem twoWordsThin {μ : Law (ball S r)}
    (fam : Family g N m) (powers : ShortPowers S r g N)
    (hr : 0 ≤ r) (sep : Separated S (18*r)) (hL : 10^8 ≤ log (n:ℝ))
    (hn : 1000000 ≤ n) (hm : 1000000 ≤ m)
    (room : 20*q ≤ n) (logq : log (n:ℝ) ≤ q) (cut : 9*(q:ℝ) ≤ 60*log (n:ℝ))
    (tpos : 0 < t) (ht : 2*t*m ≤ 202*q*n)
    (many : 100*log (n:ℝ) ≤ (t:ℝ)*m/n)
    (hc : ((sameColour g).card:ℝ) ≤ 2/10^6*(n:ℝ)*m)
    (hshort : 100*(shortCycles g t).card ≤ n)
    (hs : Spread μ (fun g => g) (2*q) (n:ℝ)⁻¹) :
    ThinCentralizer S g r := by
  have np : 0 < n := by omega
  have lp : 0 < log (n:ℝ) := by linarith only [hL]
  have qp : 0 < q := Nat.cast_pos (α:=ℝ) |>.mp (lp.trans_le logq)
  have price : 1/log (n:ℝ) ≤ 11/1000 := by
    rw [div_le_iff₀ lp]
    linarith only [hL]
  have iso := sep.isolated np hL
  obtain ⟨j,hj,hj',hjfix⟩ := fam.witness
  let U := commuters S (6*r) g
  let F := conjugates S r (g^j)
  have hU : U ⊆ ball S (6*r) := fun _ ha => (mem_commuters.mp ha).1
  have com : ∀ d ∈ U, d*g = g*d := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (3*r) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [show 3*r = r+2*r by ring]
    exact conjugate_length hr hr (powers _ hj hj') hv
  obtain ⟨P,hP⟩ := choosePieces g tpos
  refine (Nat.mul_le_mul_left U.card (powerCount fam powers hr iso hj hj')).trans
    (countZ (P:=P) (g:=g) μ hr (iso.mono (by linarith)) hU hF ?_)
  intro a ha b hb u hu
  have hf : (fixed u⁻¹).card = m := by
    rw [fixed_inv_eq]
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact (fixed_conjugate v _).trans hjfix
  refine twoGood_prob np hshort ?_
  intro x hx
  obtain ⟨hx',lo,hi,seg⟩ := hP x hx
  have big : 100*log (n:ℝ) ≤ (P x).card*(fixed u⁻¹).card/(n:ℝ) := by
    rw [hf]
    try push_cast
    exact many.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lo) (by positivity)) (by positivity))
  have cap : (P x).card*m ≤ 202*q*n := (Nat.mul_le_mul_right m hi).trans ht
  refine pieceDecoded_bound hn com ha hb hx' seg ?_ ?_ ?_ ?_
  · exact (true_testL (by omega) (by omega) hs (by positivity) le_rfl lp big).trans price
  · exact (true_testR (by omega) (by omega) hs (by positivity) le_rfl lp big (com _ ha)).trans price
  · intro d hd
    exact wrongL hs (by omega) hm room logq cut cap hd b u⁻¹
  · intro d hd
    exact wrongR hs (by omega) hm room logq cut cap hc (com _ ha) hd u⁻¹

/-- The volume form of the bound, with Δ = E(36r) - E(r). -/
theorem twoWordsBound (hr : 0 ≤ r) (thin : ThinCentralizer S g r) :
    ((commuters S (6*r) g).card:ℝ) ≤ 2 * exp (volume S (36*r) - volume S r) := by
  unfold ThinCentralizer at thin
  have bound := thin.trans (Nat.mul_le_mul_left 2
    (card_le_card (ball_mono (by linarith : 18*r ≤ 36*r) (S:=S))))
  unfold volume
  rw [exp_sub,exp_log (Vtlean.NonVN.card_pos _ _),exp_log (Vtlean.NonVN.card_pos _ _),
    ← mul_div_assoc,le_div_iff₀ (Vtlean.NonVN.card_pos _ _)]
  exact_mod_cast bound

end Babai.Alt.Reading
end
