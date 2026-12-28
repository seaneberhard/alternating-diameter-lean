import Six.RouteRec

/-!
# The route induction

All four laws are constructed on finite sample spaces. For any one of the
four types, the space is independent of the endpoints. This permits the
right child to be called on the two random patched suffixes.
-/
noncomputable section
namespace Six.RouteRec
open Real Finset Babai.Alt RouteLate RouteWeights RouteSplit
variable {n a m k i h D E b c : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def Pinned (L : Layers n) (i : ℕ) (x : Tuple n a) := ∀ j : Fin a, x j = L.pin i j

def Offer (L : Layers n) (z : OnAlt.Vector n k) (i D : ℕ) (x : Tuple n a)
    (y : Fin a → Fin n) (P R : ℝ) (I : Type) [Fintype I] :=
  ∃ (p : Law I) (u : I → A n), Route L z i D x y P R p u

def Loop (L : Layers n) (z : OnAlt.Vector n k) (i D : ℕ) (x : Tuple n a)
    (P R : ℝ) (I : Type) [Fintype I] :=
  ∃ (p : Law I) (u : I → A n), Route L z i D x x P R p u ∧ Pos k p u

def Start (L : Layers n) (z : OnAlt.Vector n k) (i D : ℕ) (x : Tuple n (b+c))
    (P R : ℝ) (I : Type) [Fintype I] :=
  ∃ (p : Law I) (u : I → A n) (f : I → Tuple n c), Side L z i D x P R p u f

variable {L : Layers n} {z : OnAlt.Vector n k} {x y : Tuple n (b+c)} {P Q T R S M : ℝ}

theorem start (hl : 6 ≤ log (n:ℝ)) (hk : 1 ≤ kappa n) (hd : kappa n ^ D ≤ 2)
    (d : SplitData L i b c) (hx : Inside L i x)
    (r : Offer L z i D (head x) (fun j => L.pin i j) P R I)
    (zero : Small n (b+c) → P = 0) : Start L z i D x P R I := by
  obtain ⟨p,u,hu⟩ := r
  obtain ⟨p',f,hf⟩ := side hl hk hd d hx hu zero
  exact ⟨p',u,f,hf⟩

theorem combine (hk : 1 ≤ kappa n) (d : SplitData L i b c)
    (l : Start L z i D x P R I) (r : Start L z i D y Q S J)
    (choice : ∀ a b : Tuple n c, Inside L (i+1) a → Inside L (i+1) b →
      Offer L z (i+1) D a b T M K) :
    Offer L z i (D+1) x y (P+Q+T+overhead n (b+c)) (√(kappa n)*(R+S)+M)
      ((I × J) × K) := by
  obtain ⟨p,u,f,hf⟩ := l
  obtain ⟨p',w,g,hg⟩ := r
  have aux (j : I × J) := choice (f j.1) (g j.2) (hf.good j.1) (hg.good j.2)
  unfold Offer at aux
  choose q v mid using aux
  let t := p.joint fun _ => p'
  have left := hf.pull t Prod.fst (first _ _)
  have right := hg.pull t Prod.snd (second _ _)
  exact ⟨t.joint q,assemble (u ∘ Prod.fst) (w ∘ Prod.snd) v,
    join (q := q) (v := v) hk d left right mid⟩

theorem repeat_combine (hk : 1 ≤ kappa n) (d : SplitData L i b c)
    (l : Start L z i D x P R I)
    (choice : ∀ a : Tuple n c, Inside L (i+1) a → Loop L z (i+1) D a T M J) :
    Loop L z i (D+1) x (P+T+overhead n (b+c)) (√(2*kappa n)*R+M) (I × J) := by
  obtain ⟨p,u,f,hf⟩ := l
  have aux (j : I) := choice (f j) (hf.good j)
  unfold Loop at aux
  choose q v mid using aux
  exact ⟨p.joint q, assemble u u v,
    repeat_join hk d hf (fun j => (mid j).1) (fun j => (mid j).2)⟩

/-- The four routing problems in the table of paper.tex 2422–2433. -/
structure Laws (L : Layers n) (z : OnAlt.Vector n k) (i D a : ℕ) (p r : Costs) : Prop where
  T : ∃ (I : Type) (_ : Fintype I), ∀ x y : Tuple n a, Inside L i x → Inside L i y →
        Offer L z i D x y p.T r.T I
  H : ∃ (I : Type) (_ : Fintype I), ∀ x y : Tuple n a, Inside L i x → Inside L i y →
        Pinned L i y → Offer L z i D x y p.H r.H I
  S : ∃ (I : Type) (_ : Fintype I), ∀ x : Tuple n a, Inside L i x → Pinned L i x →
        Loop L z i D x p.S r.S I
  A : ∃ (I : Type) (_ : Fintype I), ∀ x : Tuple n a, Inside L i x →
        Loop L z i D x p.A r.A I

def errors (B : ℝ) (p q : Costs) : Costs where
  T := p.H+p.H+q.T+B
  H := p.H+p.S+q.T+B
  S := p.S+q.A+B
  A := p.H+q.A+B

def prices (κ : ℝ) (p q : Costs) : Costs where
  T := √κ*(p.H+p.H)+q.T
  H := √κ*(p.H+p.S)+q.T
  S := √(2*κ)*p.S+q.A
  A := √(2*κ)*p.H+q.A

def zero : Costs := ⟨0,0,0,0⟩

theorem Laws.split {p q r s : Costs}
    (hl : 6 ≤ log (n:ℝ)) (hk : 1 ≤ kappa n) (hd : kappa n ^ D ≤ 2)
    (d : SplitData L i b c) (pin : Tuple n b) (hi : Inside L i pin) (hp : Pinned L i pin)
    (left : Laws L z i D b p r) (right : Laws L z (i+1) D c q s)
    (he : Small n (b+c) → p = zero) :
    Laws L z i (D+1) (b+c) (errors (overhead n (b+c)) p q) (prices (kappa n) r s) := by
  obtain ⟨IH,instH,hh⟩ := left.H
  obtain ⟨IS,instS,ss⟩ := left.S
  obtain ⟨IT,instT,tt⟩ := right.T
  obtain ⟨IA,instA,aa⟩ := right.A
  have startH (x : Tuple n (b+c)) (hx : Inside L i x) : Start L z i D x p.H r.H IH := by
    refine start hl hk hd d hx ?_ (fun h => by rw [he h]; rfl)
    rw [← funext hp]
    exact hh (head x) pin (fun _ => hx _) hi hp
  have startS (x : Tuple n (b+c)) (hx : Inside L i x) (hxp : Pinned L i x) :
      Start L z i D x p.S r.S IS := by
    refine start hl hk hd d hx ?_ (fun h => by rw [he h]; rfl)
    have hp' : Pinned L i (head x) := fun j => hxp (Fin.castAdd c j)
    obtain ⟨p',u,r',_⟩ := ss (head x) (fun _ => hx _) hp'
    rw [← funext hp']
    exact ⟨p',u,r'⟩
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
    (m h : ℕ) : Prop where
  dense : 3*n ≤ 4*(L.U 0).card
  split : ∀ i b c, i < h → b + c ≤ m → 0 < b → 0 < c → SplitData L i b c
  pin : ∀ i b, i < h → b ≤ m → ∃ x : Tuple n b, Inside L i x ∧ Pinned L i x
  single : ∀ i D, i ≤ h → ∃ r : Costs, Bound α β (C * 2^i) r ∧ Laws L z i D 1 zero r

def Recursive (L : Layers n) (z : OnAlt.Vector n k) (C α β : ℝ)
    (i D E a : ℕ) :=
  ∃ p r : Costs, RouteLoss.Recurrence (tariff n) D E a p.T p.H p.S p.A ∧
    Recurrence (kappa n) C α β D E i r ∧ (Small n a → p = zero) ∧ Laws L z i D a p r

theorem small_mono (sm : Small n a) (hb : b ≤ a) : Small n b := by
  have ht : 0 ≤ eta n := by unfold eta; positivity
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) ht) (by positivity)).trans sm

variable {C α β : ℝ}

theorem induction_laws (data : LocalData L z C α β m h) (hl : 6 ≤ log (n:ℝ))
    (hk : 1 ≤ kappa n) (hd : kappa n ^ D ≤ 2) (tree : NestTree.Tree D E a)
    (ha : a ≤ m) (hi : i + E ≤ h) : Recursive L z C α β i D E a := by
  induction tree generalizing i with
  | leaf D E =>
    obtain ⟨r,bound,laws⟩ := data.single i D (by omega)
    exact ⟨zero,r,.leaf D E,.leaf bound,fun _ => rfl,laws⟩
  | @join D E b c tl tr il ir =>
    have hd' := (pow_le_pow_right₀ hk (Nat.le_succ D)).trans hd
    have hh : i < h := by omega
    obtain ⟨p,r,lp,lr,ls,left⟩ := il hd' (by omega) (i := i) hi
    obtain ⟨q,s,rp,rr,rs,right⟩ := ir hd' (by omega) (i := i+1) (by omega)
    obtain ⟨pin,hi',hp⟩ := data.pin i b hh (by omega)
    have d := data.split i b c hh ha (NestTree.tree_iff.mp tl).1 (NestTree.tree_iff.mp tr).1
    have z0 (sm : Small n (b+c)) := ls (small_mono sm (show b ≤ b+c by omega))
    refine ⟨_,_,?_,?_,?_,Laws.split hl hk hd' d pin hi' hp left right z0⟩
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

/-- Push the final law to the group. -/
def output (p : Law I) (u : I → A n) : Law (A n) where
  mass g := ∑ j, if u j = g then p.mass j else 0
  nn g := sum_nonneg fun j _ => by split; exact p.nn j; exact le_rfl
  total := by rw [sum_comm]; simp [p.total]

theorem output_mean (p : Law I) (u : I → A n) (f : A n → ℝ) :
    (output p u).mean f = p.mean (f ∘ u) := by
  simp only [RouteLaw.Law.mean, output, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem routed {s r e d q : ℝ}
    (data : LocalData L z (leaf n s r) (CostRoute.aStar e q) (CostRoute.bStar e q)
      m (turns e m))
    (hl : 6 ≤ log (n:ℝ)) (hk : 1 ≤ kappa n) (hd : kappa n ^ depth d m ≤ 2)
    (tree : NestTree.Tree (depth d m) (turns e m) m) (hm : 4*m ≤ n) :
    Routed z s r e d q m := by
  obtain ⟨p,t,lp,lr,_,laws⟩ := induction_laws data hl hk hd tree le_rfl (i := 0)
    (by simp)
  obtain ⟨I,inst,law⟩ := laws.T
  let U := L.U 0
  let inc : U ↪ Fin n := Function.Embedding.subtype (· ∈ U)
  have hU : Fintype.card (Fin m) ≤ Fintype.card U := by
    rw [Fintype.card_fin,Fintype.card_coe]
    have := data.dense
    unfold U
    omega
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le hU
  refine ⟨U,x.trans inc,data.dense,?_⟩
  intro y
  obtain ⟨p',u,h⟩ := law (x.trans inc) (y.trans inc) (fun j => (x j).property)
    (fun j => (y j).property)
  refine ⟨output p' u,p.T,p.H,p.S,p.A,t,lp,lr,?_,(sqrt_nonneg _).trans h.disp,?_⟩
  · rw [output_mean]; exact h.errs
  · rw [output_mean]; exact (sqrt_le_iff.mp h.disp).2

/-- Only the construction of the layers and the one-letter laws remains.
The conclusions here place no requirements on any route of length ≥ 2. -/
def Local (z : OnAlt.Vector n k) (s r e q : ℝ) (m : ℕ) : Prop :=
  ∀ (w : A n) (P : _root_.Law (A n)),
    TraceFinal.D z w ≤ s * (n:ℝ)^(0.002 + CostBounds.fee r + 0.00001) →
    (m:ℝ) ≤ (NestSquare.fixed w.val)^2 / (3*n) →
    NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ) →
    (RouteExitTuple.asMean P).Mixes (Tuples n (projectionSize n m e)) (n:ℝ)⁻¹ →
    OnAlt.Energy z P ≤ (50000*s)^2 →
    4*m ≤ n → (2:ℝ)^turns e m ≤ 2*(n:ℝ)^(0.0748:ℝ) →
    ∃ L : Layers n, LocalData L z (leaf n s r) (CostRoute.aStar e q)
      (CostRoute.bStar e q) m (turns e m)

theorem build {s r e d q : ℝ} (hn : Diameter250.Room n)
    (loc : Local z s r e q m) : Build z s r e d q m := by
  intro w p hw hf hf2 hmix he hm ht tree hk hd
  obtain ⟨L,data⟩ := loc w p hw hf hf2 hmix he hm ht
  exact routed data (by linarith only [hn.long]) hk hd tree hm

end Six.RouteRec
