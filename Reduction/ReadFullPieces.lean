import Reduction.ReadImages

/-! Redraft Lemma 8.7. The rule reads only W, V and the observed product.
Both estimates use the original independent draws. Restrict Markov's
inequality to long cycles to obtain an error tending to zero. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.FullPieces
open Classical

variable {n t q N m : ℕ} {S U B : Finset (A n)} {μ : Law B}
  {r : ℝ} {g a b u : A n} {P : Fin n → Finset (Fin n)}

/-- Parameter of the existing tests, adjusted to the redraft's acceptance count. -/
def level (n : ℕ) := 50*log (n:ℝ)/60

lemma fifty (n : ℕ) : 60*level n = 50*log (n:ℝ) := by unfold level; ring

def right (P : Fin n → Finset (Fin n)) (g V Z : A n) (x : Fin n) (d : A n) :=
  60*level n ≤ ((colourScore (P x) g Z V d).card:ℝ)

def left (P : Fin n → Finset (Fin n)) (V Z b : A n) (x : Fin n) (d : A n) :=
  60*level n ≤ ((leftScore (P x) (readLeft Z (V*b)) d).card:ℝ)

def errors (U : Finset (A n)) (a : A n) (T : Fin n → A n → Prop) :=
  univ.filter fun x => ¬ Decodes U x a (T x)

def qualifies (U : Finset (A n)) (T : Fin n → A n → Prop) (a : A n) :=
  a ∈ U ∧ 10*(errors U a T).card < n

def pick (U : Finset (A n)) (T : Fin n → A n → Prop) :=
  if h : ∃ a, qualifies U T a then Classical.choose h else 1

/-- Select b by colour, then a by exact agreement, and undo the conjugation. -/
def rule (U : Finset (A n)) (P : Fin n → Finset (Fin n)) (g W V Z : A n) :=
  let b := pick U (right P g V Z)
  let a := pick U (left P V Z b)
  (a,b,W⁻¹*(Z⁻¹*a*V*b)*W)

lemma pick_eq (hi : Isolated S (12*r)) (hr : 0 ≤ r) (sub : U ⊆ ball S (6*r))
    (T : Fin n → A n → Prop) (ha : qualifies U T a) : pick U T = a := by
  have ex : ∃ c, qualifies U T c := ⟨a,ha⟩
  have hc : qualifies U T (pick U T) := by
    rw [pick,dite_eq_left ex]
    exact Classical.choose_spec ex
  refine hi.agree hr (sub hc.1) (sub ha.1)
    (D:=errors U (pick U T) T) (E:=errors U a T)
    (by have := hc.2; omega) (by have := ha.2; omega) ?_
  intro x hx hy
  have ec : Decodes U x (pick U T) (T x) := by simpa [errors] using hx
  have ea : Decodes U x a (T x) := by simpa [errors] using hy
  exact ea.2 _ hc.1 ec.1

/-- A union over possible images at one letter suffices for an entire piece. -/
private lemma one_piece {G : Type} {C : Finset G} (ν : Law C) (T : A n → G → Prop)
    {x : Fin n} (hl : 0 < log (n:ℝ)) (hn : 0 < n)
    (eq : ∀ c ∈ U, ∀ d ∈ U, c.val x = d.val x → ∀ p, T c p ↔ T d p)
    (hit : ν.prob (fun p => ¬ T a p) ≤ 1/log (n:ℝ))
    (miss : ∀ d ∈ U, a.val x ≠ d.val x → ν.prob (T d) ≤ 2/(n:ℝ)^2) :
    ν.prob (fun p => ¬ Decodes U x a (fun d => T d p)) ≤ 3/log (n:ℝ) := by
  let Q (y : Fin n) (p : G) := ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y ∧ T d p
  have hq (y) (_ : y ∈ univ) : ν.prob (Q y) ≤ 2/(n:ℝ)^2 := by
    by_cases h : ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y
    · obtain ⟨d,hd,rfl,hy⟩ := h
      refine le_trans (ν.prob_mono ?_) (miss d hd hy)
      rintro p _ ⟨c,hc,e,_,hp⟩
      exact (eq _ hc _ hd e _).mp hp
    rw [ν.zero_prob (fun _ _ ⟨d,hd,e,hy,_⟩ => h ⟨d,hd,e,hy⟩)]
    positivity
  let bad (p : G) := ∃ d ∈ U, a.val x ≠ d.val x ∧ T d p
  have hb : ν.prob bad ≤ (n:ℝ)*(2/(n:ℝ)^2) := by
    simpa only [card_univ,Fintype.card_fin] using ν.union_bound univ Q
      (P:=bad) (fun _ _ ⟨d,hd,hx,hp⟩ => ⟨_,mem_univ _,d,hd,rfl,hx,hp⟩) hq
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have price : (n:ℝ)*(2/(n:ℝ)^2) ≤ 2/log (n:ℝ) := by
    rw [show (n:ℝ)*(2/(n:ℝ)^2) = 2/n by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) hl
      (by linarith only [Real.log_le_sub_one_of_pos np])
  refine le_trans (ν.split_le ?_) ((add_le_add hit (hb.trans price)).trans_eq ?_)
  · intro p _ hp
    by_cases ht : T a p
    · right
      by_contra hbad
      exact hp ⟨ht,fun d hd hdp => by
        by_contra hne
        exact hbad ⟨d,hd,Ne.symm hne,hdp⟩⟩
    exact .inl ht
  rw [← add_div]
  norm_num

/-- At least .09 n errors must be on the long cycles if a correct
candidate fails to qualify. No independence between pieces is needed. -/
private lemma whole {G : Type} {C : Finset G} (ν : Law C)
    (T : G → Fin n → A n → Prop) (D : Finset (Fin n))
    (hn : 0 < n) (hl : 0 < log (n:ℝ)) (hs : 100*D.card ≤ n)
    (hi : Isolated S (12*r)) (hr : 0 ≤ r) (sub : U ⊆ ball S (6*r)) (ha : a ∈ U)
    (each : ∀ x ∉ D, ν.prob (fun p => ¬ Decodes U x a (T p x)) ≤ 3/log (n:ℝ)) :
    ν.prob (fun p => pick U (T p) ≠ a) ≤ 34/log (n:ℝ) := by
  let F (x : Fin n) (p : G) := ¬ Decodes U x a (T p x)
  let bad (p : G) := Dᶜ.filter (fun x => F x p)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have avg : ν.mean (fun p => ((bad p).card:ℝ)) ≤ n*(3/log (n:ℝ)) := by
    unfold bad
    rw [ν.mean_count Dᶜ F]
    have lim : Dᶜ.card ≤ n := by simpa using card_le_univ Dᶜ
    refine (sum_le_sum (fun x hx => each x (mem_compl.mp hx))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lim) (by positivity)
  have hbad (p : G) (_ : p ∈ C) (h : pick U (T p) ≠ a) :
      9*(n:ℝ)/100 ≤ (bad p).card := by
    have many : n ≤ 10*(errors U a (T p)).card :=
      le_of_not_gt fun e => h (pick_eq hi hr sub _ ⟨ha,e⟩)
    have cover : errors U a (T p) ⊆ D ∪ bad p := by
      intro x hx
      by_cases d : x ∈ D
      · exact mem_union_left _ d
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr d,(mem_filter.mp hx).2⟩)
    have size := (card_le_card cover).trans (card_union_le _ _)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 100)]
    exact_mod_cast (show 9*n ≤ (bad p).card*100 by omega)
  have mark := (ν.markov (f:=fun p => ((bad p).card:ℝ))
    (fun _ _ => Nat.cast_nonneg _) hbad).trans avg
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 9*(n:ℝ)/100)
  refine mark.trans ?_
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [np]

private lemma true_right (hn : 2 ≤ n) (hk : 2 ≤ 2*q)
    (hs : Spread μ (fun v => v) (2*q) (n:ℝ)⁻¹)
    (hl : 0 < log (n:ℝ)) {T : Finset (Fin n)}
    (many : 100*log (n:ℝ) ≤ T.card*(fixed u).card/(n:ℝ)) (ha : a*g = g*a) :
    (μ.independent μ).prob (fun p => ¬ testR T g (level n) a b u b p) ≤ 1/log (n:ℝ) := by
  refine le_trans ((μ.independent μ).prob_mono ?_)
    (true_testR (b:=b) hn hk hs (by positivity) le_rfl hl many ha)
  intro p _ e h
  apply e
  exact le_trans (by rw [fifty]; linarith only [hl] :
    60*level n ≤ 60*log (n:ℝ)) h

private lemma true_left (hn : 2 ≤ n) (hk : 2 ≤ 2*q)
    (hs : Spread μ (fun v => v) (2*q) (n:ℝ)⁻¹)
    (hl : 0 < log (n:ℝ)) {T : Finset (Fin n)}
    (many : 100*log (n:ℝ) ≤ T.card*(fixed u).card/(n:ℝ)) :
    (μ.independent μ).prob (fun p => ¬ testL T (level n) a b u a p) ≤ 1/log (n:ℝ) := by
  refine le_trans ((μ.independent μ).prob_mono ?_)
    (true_testL (a:=a) (b:=b) hn hk hs (by positivity) le_rfl hl many)
  intro p _ e h
  apply e
  exact le_trans (by rw [fifty]; linarith only [hl] :
    60*level n ≤ 60*log (n:ℝ)) h

private lemma undo (W V a b u : A n) :
    W⁻¹*((recordZ a b u W V)⁻¹*a*V*b)*W = u := by
  rw [recordZ_eq]
  group

/-- One fixed rule for all triples. The bound is for the joint experiment,
without conditioning on the first stage being correct. -/
theorem success (hn : 4 ≤ n) (hm : 1000000 ≤ m)
    (hl : 0 < log (n:ℝ)) (room : 20*q ≤ n) (logq : log (n:ℝ) ≤ q)
    (cut : 9*(q:ℝ) ≤ 50*log (n:ℝ))
    (ht : 2*t*m ≤ 202*q*n) (many : 100*log (n:ℝ) ≤ (t:ℝ)*m/n)
    (hc : ((sameColour g).card:ℝ) ≤ 2/10^6*(n:ℝ)*m)
    (short : 100*(shortCycles g t).card ≤ n)
    (hs : Spread μ (fun v => v) (2*q) (n:ℝ)⁻¹)
    (hi : Isolated S (12*r)) (hr : 0 ≤ r) (sub : U ⊆ ball S (6*r))
    (com : ∀ d ∈ U, d*g = g*d) (pieces : UsesPieces g t P)
    (ha : a ∈ U) (hb : b ∈ U) (hu : (fixed u).card = m) :
    1-68/log (n:ℝ) ≤ (μ.independent μ).prob
      (fun p => rule U P g p.1 p.2 (recordZ a b u p.1 p.2) = (a,b,u)) := by
  let Z (p : A n × A n) := recordZ a b u p.1 p.2
  let R (p : A n × A n) := right P g p.2 (Z p)
  let L (p : A n × A n) := left P p.2 (Z p) b
  let ν := μ.independent μ
  have np : 0 < n := by omega
  have qp : 0 < q := Nat.cast_pos (α:=ℝ) |>.mp (hl.trans_le logq)
  have cut' : 9*(q:ℝ) ≤ 60*level n := by rwa [fifty]
  have fixed_inv : fixed u⁻¹ = fixed u := by
    ext x
    rw [mem_fixed,mem_fixed]
    change u.val.symm x = x ↔ u.val x = x
    rw [u.val.symm_apply_eq,eq_comm]
  have big (x) (lo : t ≤ (P x).card) :
      100*log (n:ℝ) ≤ (P x).card*(fixed u⁻¹).card/(n:ℝ) := by
    rw [fixed_inv,hu]
    exact many.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lo) (by positivity)) (by positivity))
  have hrgt : ν.prob (fun p => pick U (R p) ≠ b) ≤ 34/log (n:ℝ) := by
    refine whole ν R _ np hl short hi hr sub hb ?_
    intro x hx
    obtain ⟨hx',lo,up,seg⟩ := pieces x hx
    refine one_piece ν (testR (P x) g (level n) a b u⁻¹) hl np ?_
      (true_right (by omega) (by omega) hs hl (big x lo) (com a ha)) ?_
    · intro c hcu d hdu he p
      have e (Z V : A n) : colourScore (P x) g Z V c = colourScore (P x) g Z V d := by
        apply filter_congr
        intro z hz
        rw [(piece_agree (com _ hcu) (com _ hdu) seg hx' hz).mpr he]
      unfold testR
      rw [e]
    intro d hd he
    exact wrongR hs hn hm room logq cut' ((Nat.mul_le_mul_right m up).trans ht)
      hc (com _ ha) (fun z hz => mt (piece_agree (com _ hb) (com _ hd) seg hx' hz).mp he) u⁻¹
  have hlft : ν.prob (fun p => pick U (L p) ≠ a) ≤ 34/log (n:ℝ) := by
    refine whole ν L _ np hl short hi hr sub ha ?_
    intro x hx
    obtain ⟨hx',lo,up,seg⟩ := pieces x hx
    refine one_piece ν (testL (P x) (level n) a b u⁻¹) hl np ?_
      (true_left (by omega) (by omega) hs hl (big x lo)) ?_
    · intro c hcu d hdu he p
      have e (R : A n) : leftScore (P x) R c = leftScore (P x) R d := by
        apply filter_congr
        intro z hz
        rw [(piece_agree (com _ hcu) (com _ hdu) seg hx' hz).mpr he]
      unfold testL
      rw [e]
    intro d hd he
    exact wrongL hs hn hm room logq cut' ((Nat.mul_le_mul_right m up).trans ht)
      (fun z hz => mt (piece_agree (com _ ha) (com _ hd) seg hx' hz).mp he) b u⁻¹
  let ok (p : A n × A n) := rule U P g p.1 p.2 (Z p) = (a,b,u)
  have fail : ν.prob (fun p => ¬ ok p) ≤ 34/log (n:ℝ)+34/log (n:ℝ) := by
    refine le_trans (ν.split_le ?_) (add_le_add hrgt hlft)
    intro p _ h
    by_cases er : pick U (R p) = b
    · right
      intro el
      apply h
      change rule U P g p.1 p.2 (Z p) = _
      unfold R at er
      unfold L at el
      simp only [rule,er,el]
      exact congrArg (fun x => (a,b,x)) (undo p.1 p.2 a b u)
    exact .inl er
  rw [ν.complement,← add_div,show (34:ℝ)+34=68 by norm_num] at fail
  change 1-68/log (n:ℝ) ≤ ν.prob ok
  linarith only [fail]

/-- One consecutive window starting at each letter suffices. On long cycles
the window has exactly t letters. The estimate sums the error probabilities
over starting letters and needs no disjointness. -/
theorem consecutive_windows (g : A n) (ht : 0 < t) :
    UsesPieces g t (fun x => segment g x t) := by
  intro x long
  have len : t ≤ period g x := by
    simpa [shortCycles] using long
  have size := segment_card len
  refine ⟨mem_segment.mpr ⟨0,ht,by rw [pow_zero]; rfl⟩,size.ge,
    size.le.trans (by omega : t ≤ 2*t),x,?_⟩
  rw [size]

set_option exponentiation.threshold 1000000 in
/-- Lemma 8.7, with the exact cutoffs τ = ⌈100 n log n / m⌉ and
j = ⌈log n⌉. The support of the given opening law need not be the current
ball. The third output is the conjugate, and the first two are the words. -/
theorem lemma8_8_windows (hn : 0 < n) (hl : 10^8 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (fam : Family g N m) (cap : n^(2*10^11) ≤ N)
    (hm : (m:ℝ) ≤ (n:ℝ)^(99/100:ℝ))
    (sep : Separated S (12*r)) (hk : start n + 2 ≤ n)
    (mix : μ.Mixes (Tuples n (start n)) (precision n (start n))) :
    ∃ decode : A n → A n → A n → A n × A n × A n,
      ∀ a ∈ commuters S (6*r) g, ∀ b ∈ commuters S (6*r) g, ∀ u : A n,
      (fixed u).card = m →
      1 - 68/log (n:ℝ) ≤ (μ.independent μ).prob
        (fun p => decode p.1 p.2 (recordZ a b u p.1 p.2) = (a,b,u)) := by
  let t := ⌈100*(n:ℝ)*log n/m⌉₊
  let j := ⌈log (n:ℝ)⌉₊
  obtain ⟨s,q,sc,_,sn,qk,_,uq⟩ := mask_scales hn hl fam.root_le hm
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := sc.many; omega)
  have lp : 0 < log (n:ℝ) := by linarith only [hl]
  have jp : log (n:ℝ) ≤ j := Nat.le_ceil _
  have jq : j ≤ q := Nat.ceil_le.mpr sc.logarithmic
  have room : 20*j ≤ n := by
    have x := sc.below.trans (Nat.mul_le_mul_right m sn)
    rw [mul_comm n] at x
    have := Nat.le_of_mul_le_mul_right x hn
    have rare := sc.rare
    omega
  have cut : 9*(j:ℝ) ≤ 50*log (n:ℝ) := by
    linarith only [uq,lp,Nat.cast_le (α:=ℝ) |>.mpr jq]
  have rare : 1000000*m ≤ n := by
    have h : (1000000:ℝ) ≤ (n:ℝ)^(1/100:ℝ) := by
      rw [rpow_def_of_pos np]
      exact le_trans (by linarith only [hl]) (add_one_le_exp _)
    have w := mul_le_mul h hm mp.le (by positivity)
    rw [← rpow_add np,show (1/100:ℝ)+99/100 = 1 by norm_num,rpow_one] at w
    exact_mod_cast w
  have tp : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have many : 100*log (n:ℝ) ≤ (t:ℝ)*m/n := by
    rw [le_div_iff₀ np]
    have low : 100*(n:ℝ)*log n ≤ (t:ℝ)*m := (div_le_iff₀ mp).mp (Nat.le_ceil _)
    linarith only [low]
  have ht : 2*t*m ≤ 202*j*n := by
    have up : (t:ℝ) < 100*(n:ℝ)*log n/m + 1 := Nat.ceil_lt_add_one (by positivity)
    have bound := mul_lt_mul_of_pos_right up mp
    rw [add_mul,one_mul,div_mul_cancel₀ _ mp.ne'] at bound
    have mn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    exact_mod_cast (show 2*(t:ℝ)*m ≤ 202*(j:ℝ)*n by
      linarith only [bound,mn,mul_le_mul_of_nonneg_right jp np.le,
        mul_le_mul_of_nonneg_right hl np.le,np])
  have he : precision n (start n) ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by positivity)
      (le_self_pow₀ (Nat.one_le_cast.mpr hn) (by have := sc.repeats; omega : 10*start n ≠ 0))
  have hs := (spread_of_mix (mix.weaken he) hk).mono (show 2*j ≤ start n by omega)
  have hc := sameColour_bound fam hn
    ((Nat.pow_le_pow_right hn (by decide : 1000000 ≤ 2*10^11)).trans cap) rare
  let P := fun x => segment g x t
  have hP : UsesPieces g t P := consecutive_windows g tp
  refine ⟨rule (commuters S (6*r) g) P g,?_⟩
  intro a ha b hb u hu
  exact success (by have := sc.large; omega) sc.many lp room jp cut ht many hc
    (short_lengths fam cap hn hl hm).le hs (sep.isolated hn hl) hr
    (fun _ h => (mem_commuters.mp h).1) (fun _ h => (mem_commuters.mp h).2)
    hP ha hb hu

set_option exponentiation.threshold 1000000 in
/-- Lemma 8.7 in the notation used to count the conjugates below. -/
theorem lemma8_8 (hn : 0 < n) (hl : 10^8 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (fam : Family g N m) (cap : n^(2*10^11) ≤ N)
    (hm : (m:ℝ) ≤ (n:ℝ)^(99/100:ℝ))
    (sep : Separated S (12*r)) (hk : start n + 2 ≤ n)
    (mix : μ.Mixes (Tuples n (start n)) (precision n (start n))) :
    ∃ decode : A n → A n → A n → A n × A n × A n,
      ∀ a ∈ commuters S (6*r) g, ∀ b ∈ commuters S (6*r) g, ∀ u : A n,
      (fixed u).card = m →
      1 - 68/log (n:ℝ) ≤ (μ.independent μ).prob
        (fun p => decode p.1 p.2 (recordZ a b u p.1 p.2) = (a,b,u)) := by
  exact lemma8_8_windows hn hl hr fam cap hm sep hk mix

#print axioms lemma8_8_windows

/-- Apply Lemma 8.7 to the actual conjugates. The length of Z uses
the opening support only through its inclusion in the current ball. -/
theorem thin (hn : 0 < n) (hl : 10^8 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (fam : Family g N m) (pow : ShortPowers S r g N) (cap : n^(2*10^11) ≤ N)
    (sep : Separated S (18*r)) (hk : start n + 2 ≤ n)
    (mix : μ.Mixes (Tuples n (start n)) (precision n (start n))) (sub : B ⊆ ball S r) :
    ThinCentralizer S g r := by
  obtain ⟨j,hj,hN,hm⟩ := fam.witness
  have small := (sep _ (ball_mono (by linarith : r ≤ 18*r) (pow j hj hN))
    (fam.nontriv j hj hN)).le
  rw [hm] at small
  obtain ⟨decode,correct⟩ := lemma8_8 hn hl hr fam cap small
    (sep.mono (by linarith)) hk mix
  let U := commuters S (6*r) g
  let F := conjugates S r (g^j)
  have hu : U ⊆ ball S (6*r) := fun _ e => (mem_commuters.mp e).1
  have hf : F ⊆ ball S (3*r) := by
    intro u h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    rw [show 3*r = r+2*r by ring]
    exact conjugate_length hr hr (pow _ hj hN) hw
  have half : (1:ℝ)/2 ≤ 1-68/log (n:ℝ) := by
    rw [le_sub_comm,div_le_iff₀ (by linarith only [hl] : 0 < log (n:ℝ))]
    linarith only [hl]
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) :=
    recordZ d.1 d.2.1 d.2.2 p.1 p.2
  let ok (d : A n × A n × A n) (p : A n × A n) :=
    decode p.1 p.2 (E p d) = d
  refine (Nat.mul_le_mul_left U.card
    (powerCount fam pow hr (sep.isolated hn hl) hj hN)).trans ?_
  change U.card * (U.card * F.card) ≤ _
  rw [← card_product,← card_product]
  refine (μ.independent μ).coding X _ E ok ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx
    have hu' : (fixed u).card = m := by
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx.2.2
      exact (fixed_conjugate v _).trans hm
    exact half.trans (correct a hx.1 b hx.2.1 u hu')
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hp hx
    exact word_length hr (hu hx.1) (hu hx.2.1) (mem_ball_inv (hf hx.2.2))
      (sub hp.1) (sub hp.2)
  intro p _ x _ y _ e ex eq
  exact e.symm.trans ((congrArg (decode p.1 p.2) eq).trans ex)

/-- Lemma 8.8. Counting the conjugates gives the bound on the size of A. -/
theorem lemma8_9 (hn : 0 < n) (hl : 10^8 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (fam : Family g N m) (pow : ShortPowers S r g N) (cap : n^(2*10^11) ≤ N)
    (sep : Separated S (18*r)) (hk : start n + 2 ≤ n)
    (mix : μ.Mixes (Tuples n (start n)) (precision n (start n))) (sub : B ⊆ ball S r) :
    ((commuters S (6*r) g).card:ℝ) ≤ 2*exp (volume S (36*r) - volume S r) :=
  twoWordsBound hr (thin hn hl hr fam pow cap sep hk mix sub)


end Babai.Alt.Reading.FullPieces

namespace Babai.Alt.Reading.FullPieces
open Overlap
variable {n K : ℕ} {S : Finset (A n)} {R : ℝ}

/-- The same opening draws serve all later radii. Use the exact
50 log n decoder at twice the radius for product-ball lists. -/
theorem prop8_1 (hK : 10^12 ≤ K) (hn : 0 < n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ R) (h : Level S R (start n)) :
    ∃ g, ShortPowers S ((n:ℝ)^(K+10)*R) g (n^4) ∧
      ∀ r ≥ (n:ℝ)^(K+10)*R, Separated S (36*r) →
        ListData S r g ∧
        (∀ {s : ℕ} (T : Fin s → Fin n) (d : ℕ),
          ((listImages S r T (colour g d)).card:ℝ) ≤ 2*exp (2*(volume S (36*r)-volume S r))) ∧
        (∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) → Level S r k →
          k * log (n:ℝ) ≤ 5*(volume S (36*r)-volume S r)) := by
  have hl : 10^8 ≤ log (n:ℝ) := by
    have k' : (10:ℝ)^12 ≤ K := by exact_mod_cast hK
    linarith only [k',hL]
  have init : R ≤ (n:ℝ)^(K+10)*R :=
    le_mul_of_one_le_left hr (one_le_pow₀ (Nat.one_le_cast.mpr hn))
  obtain ⟨g,m,fam,pow⟩ := chooseSparseFamily (by omega : 1 ≤ K) hn hL hr h
  refine ⟨g,fun a ha ha' => pow a ha (ha'.trans (Nat.pow_le_pow_right hn (by omega : 4 ≤ K))),?_⟩
  intro r rs sep
  have r0 := hr.trans (init.trans rs)
  have cap : n^(2*10^11) ≤ n^K := Nat.pow_le_pow_right hn (by omega)
  obtain ⟨hk,μ,mix⟩ := h
  have thin := thin hn hl (by positivity : 0 ≤ 2*r) fam
    (pow.mono (by linarith)) cap (sep.mono (by linarith)) hk mix (ball_mono (by linarith))
  exact images_of_thin hn hl r0 fam (pow.mono rs) (Nat.pow_le_pow_right hn (by omega : 2 ≤ K)) sep thin

end Babai.Alt.Reading.FullPieces
end
