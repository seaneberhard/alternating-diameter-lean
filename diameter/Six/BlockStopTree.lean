import Six.RouteInduction
import Six.WalkStateCore

/-!
# Ordinary length in the stopping route

For the fixed-letter stop of paper.tex 3230–3241 the displacement calculation
uses the four routes of 2422–2433. Alongside the two usual recurrences we
keep a pointwise ordinary length bound for each of their samples. Each join
uses the left route twice and the right route once.
-/
noncomputable section
namespace Six.BlockStopTree
open Real Finset Babai.Alt RouteLate RouteWeights RouteSplit
open RouteRec hiding Offer Loop Start start combine repeat_combine Laws LocalData Recursive induction_laws
variable {n a m k i h D E b c : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def Offer (L : Layers n) (z : OnAlt.Vector n k) (i D : ℕ) (x : Tuple n a)
    (y : Fin a → Fin n) (P R : ℝ) (I : Type) [Fintype I]
    (ord : WalkState.Ordinary (Babai.Alt.A n)) (B : ℝ) : Prop :=
  ∃ (p : RouteRec.Law I) (u : I → A n), Route L z i D x y P R p u ∧ ∀ j, ord.L (u j) ≤ B

def Loop (L : Layers n) (z : OnAlt.Vector n k) (i D : ℕ) (x : Tuple n a)
    (P R : ℝ) (I : Type) [Fintype I]
    (ord : WalkState.Ordinary (Babai.Alt.A n)) (B : ℝ) : Prop :=
  ∃ (p : RouteRec.Law I) (u : I → A n), Route L z i D x x P R p u ∧ Pos k p u ∧ ∀ j, ord.L (u j) ≤ B

def Start (L : Layers n) (z : OnAlt.Vector n k) (i D : ℕ) (x : Tuple n (b+c))
    (P R : ℝ) (I : Type) [Fintype I]
    (ord : WalkState.Ordinary (Babai.Alt.A n)) (B : ℝ) : Prop :=
  ∃ (p : RouteRec.Law I) (u : I → A n) (f : I → Tuple n c), Side L z i D x P R p u f ∧ ∀ j, ord.L (u j) ≤ B

variable {L : Layers n} {z : OnAlt.Vector n k} {x y : Tuple n (b+c)} {P Q T R S M : ℝ}

variable {ord : WalkState.Ordinary (Babai.Alt.A n)} {B B' : ℝ}

omit [Fintype I] [Fintype J] in
theorem length_assemble {u w : I → A n} {v : I → J → A n}
    (hu : ∀ j, ord.L (u j) ≤ B) (hw : ∀ j, ord.L (w j) ≤ B)
    (hv : ∀ j t, ord.L (v j t) ≤ B') (j : I × J) :
    ord.L (assemble u w v j) ≤ 2 * B + B' := by
  unfold assemble
  refine (ord.sub _ _).trans ?_
  have h := ord.sub (w j.1)⁻¹ (v j.1 j.2)
  rw [ord.inv] at h
  linarith only [h, hu j.1, hw j.1, hv j.1 j.2]

theorem start (hl : 6 ≤ log (n:ℝ)) (hk : 1 ≤ kappa n) (hd : kappa n ^ D ≤ 2)
    (d : SplitData L i b c) (hx : Inside L i x)
    (r : Offer L z i D (head x) (fun j => L.pin i j) P R I ord B)
    (zero : Small n (b+c) → P = 0) : Start L z i D x P R I ord B := by
  obtain ⟨p,u,hu,hL⟩ := r
  obtain ⟨p',f,hf⟩ := side hl hk hd d hx hu zero
  exact ⟨p',u,f,hf,hL⟩

theorem combine (hk : 1 ≤ kappa n) (d : SplitData L i b c)
    (l : Start L z i D x P R I ord B) (r : Start L z i D y Q S J ord B)
    (choice : ∀ a b : Tuple n c, Inside L (i+1) a → Inside L (i+1) b →
      Offer L z (i+1) D a b T M K ord B') :
    Offer L z i (D+1) x y (P+Q+T+overhead n (b+c)) (√(kappa n)*(R+S)+M)
      ((I × J) × K) ord (2 * B + B') := by
  obtain ⟨p,u,f,hf,hL⟩ := l
  obtain ⟨p',w,g,hg,hR⟩ := r
  have aux (j : I × J) := choice (f j.1) (g j.2) (hf.good j.1) (hg.good j.2)
  unfold Offer at aux
  choose q v mid using aux
  let t := p.joint fun _ => p'
  have left := hf.pull t Prod.fst (first _ _)
  have right := hg.pull t Prod.snd (second _ _)
  exact ⟨t.joint q,assemble (u ∘ Prod.fst) (w ∘ Prod.snd) v,
    join (q := q) (v := v) hk d left right (fun j => (mid j).1),
    length_assemble (u := u ∘ Prod.fst) (w := w ∘ Prod.snd) (v := v)
      (fun j => hL j.1) (fun j => hR j.2) (fun j => (mid j).2)⟩

theorem repeat_combine (hk : 1 ≤ kappa n) (d : SplitData L i b c)
    (l : Start L z i D x P R I ord B)
    (choice : ∀ a : Tuple n c, Inside L (i+1) a → Loop L z (i+1) D a T M J ord B') :
    Loop L z i (D+1) x (P+T+overhead n (b+c)) (√(2*kappa n)*R+M) (I × J) ord (2 * B + B') := by
  obtain ⟨p,u,f,hf,hL⟩ := l
  have aux (j : I) := choice (f j) (hf.good j)
  unfold Loop at aux
  choose q v mid using aux
  have h := repeat_join (q := q) (v := v) hk d hf
    (fun j => (mid j).1) (fun j => (mid j).2.1)
  exact ⟨p.joint q, assemble u u v, h.1, h.2,
    length_assemble hL hL (fun j => (mid j).2.2)⟩

/-- The four routing problems in the table of paper.tex 2422–2433. -/
structure Laws (L : Layers n) (z : OnAlt.Vector n k) (i D a : ℕ) (p r : Costs)
    (ord : WalkState.Ordinary (Babai.Alt.A n)) (B : ℝ) : Prop where
  T : ∃ (I : Type) (_ : Fintype I), ∀ x y : Tuple n a, Inside L i x → Inside L i y →
        Offer L z i D x y p.T r.T I ord B
  H : ∃ (I : Type) (_ : Fintype I), ∀ x y : Tuple n a, Inside L i x → Inside L i y →
        Pinned L i y → Offer L z i D x y p.H r.H I ord B
  S : ∃ (I : Type) (_ : Fintype I), ∀ x : Tuple n a, Inside L i x → Pinned L i x →
        Loop L z i D x p.S r.S I ord B
  A : ∃ (I : Type) (_ : Fintype I), ∀ x : Tuple n a, Inside L i x →
        Loop L z i D x p.A r.A I ord B

theorem Laws.mono {p r : Costs} (h : Laws L z i D a p r ord B) (hB : B ≤ B') :
    Laws L z i D a p r ord B' := by
  obtain ⟨I, iI, ht⟩ := h.T
  obtain ⟨J, iJ, hh⟩ := h.H
  obtain ⟨K, iK, hs⟩ := h.S
  obtain ⟨U, iU, ha⟩ := h.A
  refine ⟨⟨I, iI, ?_⟩, ⟨J, iJ, ?_⟩, ⟨K, iK, ?_⟩, ⟨U, iU, ?_⟩⟩
  · intro x y hx hy
    obtain ⟨q,u,rt,hu⟩ := ht x y hx hy
    exact ⟨q,u,rt,fun j => (hu j).trans hB⟩
  · intro x y hx hy hp
    obtain ⟨q,u,rt,hu⟩ := hh x y hx hy hp
    exact ⟨q,u,rt,fun j => (hu j).trans hB⟩
  · intro x hx hp
    obtain ⟨q,u,rt,pos,hu⟩ := hs x hx hp
    exact ⟨q,u,rt,pos,fun j => (hu j).trans hB⟩
  · intro x hx
    obtain ⟨q,u,rt,pos,hu⟩ := ha x hx
    exact ⟨q,u,rt,pos,fun j => (hu j).trans hB⟩

theorem Laws.split {p q r s : Costs}
    (hl : 6 ≤ log (n:ℝ)) (hk : 1 ≤ kappa n) (hd : kappa n ^ D ≤ 2)
    (d : SplitData L i b c) (pin : Tuple n b) (hi : Inside L i pin) (hp : Pinned L i pin)
    (left : Laws L z i D b p r ord B) (right : Laws L z (i+1) D c q s ord B')
    (he : Small n (b+c) → p = zero) :
    Laws L z i (D+1) (b+c) (errors (overhead n (b+c)) p q) (prices (kappa n) r s)
      ord (2 * B + B') := by
  obtain ⟨IH,instH,hh⟩ := left.H
  obtain ⟨IS,instS,ss⟩ := left.S
  obtain ⟨IT,instT,tt⟩ := right.T
  obtain ⟨IA,instA,aa⟩ := right.A
  have startH (x : Tuple n (b+c)) (hx : Inside L i x) : Start L z i D x p.H r.H IH ord B := by
    refine start hl hk hd d hx ?_ (fun h => by rw [he h]; rfl)
    rw [← funext hp]
    exact hh (head x) pin (fun _ => hx _) hi hp
  have startS (x : Tuple n (b+c)) (hx : Inside L i x) (hxp : Pinned L i x) :
      Start L z i D x p.S r.S IS ord B := by
    refine start hl hk hd d hx ?_ (fun h => by rw [he h]; rfl)
    have hp' : Pinned L i (head x) := fun j => hxp (Fin.castAdd c j)
    obtain ⟨p',u,r',_,hL⟩ := ss (head x) (fun _ => hx _) hp'
    rw [← funext hp']
    exact ⟨p',u,r',hL⟩
  exact ⟨⟨(IH × IH) × IT, inferInstance,
          fun x y hx hy => combine hk d (startH x hx) (startH y hy) tt⟩,
        ⟨(IH × IS) × IT, inferInstance,
          fun x y hx hy hpy => combine hk d (startH x hx) (startS y hy hpy) tt⟩,
        ⟨IS × IA, inferInstance,
          fun x hx hpx => repeat_combine hk d (startS x hx hpx) aa⟩,
        ⟨IH × IA, inferInstance,
          fun x hx => repeat_combine hk d (startH x hx) aa⟩⟩

/-- Data that involve the walk and the singleton construction only. -/
structure LocalData (L : Layers n) (z : OnAlt.Vector n k) (C α β : ℝ)
    (m h : ℕ) (ord : WalkState.Ordinary (Babai.Alt.A n)) (P : ℝ) : Prop where
  dense : 3*n ≤ 4*(L.U 0).card
  split : ∀ i b c, i < h → b + c ≤ m → 0 < b → 0 < c → SplitData L i b c
  pin : ∀ i b, i < h → b ≤ m → ∃ x : Tuple n b, Inside L i x ∧ Pinned L i x
  single : ∀ i D, i ≤ h → ∃ r : Costs, Bound α β (C * 2^i) r ∧ Laws L z i D 1 zero r ord (P * 2^i)

def Recursive (L : Layers n) (z : OnAlt.Vector n k) (C α β : ℝ)
    (i D E a : ℕ) (ord : WalkState.Ordinary (Babai.Alt.A n)) (P : ℝ) : Prop :=
  ∃ p r : Costs, RouteLoss.Recurrence (tariff n) D E a p.T p.H p.S p.A ∧
    Recurrence (kappa n) C α β D E i r ∧ (Small n a → p = zero) ∧ Laws L z i D a p r ord (P * (a:ℝ) * 2^(D+i))

variable {C α β : ℝ}

theorem induction_laws (data : LocalData L z C α β m h ord P) (hP : 0 ≤ P)
    (hl : 6 ≤ log (n:ℝ))
    (hk : 1 ≤ kappa n) (hd : kappa n ^ D ≤ 2) (tree : NestTree.Tree D E a)
    (ha : a ≤ m) (hi : i + E ≤ h) : Recursive L z C α β i D E a ord P := by
  induction tree generalizing i with
  | leaf D E =>
    obtain ⟨r,bound,laws⟩ := data.single i D (by omega)
    refine ⟨zero,r,.leaf D E,.leaf bound,fun _ => rfl,laws.mono ?_⟩
    rw [Nat.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) hP
  | @join D E b c tl tr il ir =>
    have hd' := (pow_le_pow_right₀ hk (Nat.le_succ D)).trans hd
    have hh : i < h := by omega
    obtain ⟨p,r,lp,lr,ls,left⟩ := il hd' (by omega) (i := i) hi
    obtain ⟨q,s,rp,rr,rs,right⟩ := ir hd' (by omega) (i := i+1) (by omega)
    obtain ⟨pin,hi',hp⟩ := data.pin i b hh (by omega)
    have d := data.split i b c hh ha (NestTree.tree_iff.mp tl).1 (NestTree.tree_iff.mp tr).1
    have z0 (sm : Small n (b+c)) := ls (small_mono sm (show b ≤ b+c by omega))
    refine ⟨_,_,?_,?_,?_,(Laws.split hl hk hd' d pin hi' hp left right z0).mono ?_⟩
    · have ho : overhead n (b+c) ≤ tariff n * ((b:ℝ)+c)^2 := by
        unfold overhead
        rw [Nat.cast_add]
        split
        · unfold tariff; positivity
        · exact le_rfl
      exact .split lp rp (by simp only [errors]; linarith only [ho])
        (add_le_add le_rfl ho) (add_le_add le_rfl ho) (add_le_add le_rfl ho)
    · exact .split lr rr ⟨le_rfl,le_rfl,by simp only [prices]; exact le_of_eq (by ring),le_rfl⟩
    · intro sm
      have hq := rs (small_mono sm (show c ≤ b+c by omega))
      have ho : overhead n (b+c) = 0 := ite_eq_left sm
      rw [z0 sm,hq,ho]
      simp [errors,zero]

    · rw [Nat.cast_add, show D+1+i = D+i+1 by omega, ← Nat.add_assoc D i 1, pow_succ]
      exact le_of_eq (by ring)

/-- At the root the whole tree uses at most m * 2^D singleton length units. -/
theorem root (data : LocalData L z C α β m h ord P) (hP : 0 ≤ P)
    (hl : 6 ≤ log (n:ℝ)) (hk : 1 ≤ kappa n) (hd : kappa n ^ D ≤ 2)
    (tree : NestTree.Tree D h m) :
    ∃ p r : Costs, RouteLoss.Recurrence (tariff n) D h m p.T p.H p.S p.A ∧
      Recurrence (kappa n) C α β D h 0 r ∧ (Small n m → p = zero) ∧
      Laws L z 0 D m p r ord (P * (m:ℝ) * 2^D) := by
  exact induction_laws data hP hl hk hd tree le_rfl (i := 0) (by simp)

end Six.BlockStopTree
