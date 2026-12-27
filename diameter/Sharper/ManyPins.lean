import SlowStart

/-!
# Many pins in the two-letter argument

For §6 use `impossible_fifth` with the obstruction from `scaled_obstruction`
at prefix length k = j - 2, with r the previous transport radius enlarged
to cover the pair law. `impossible` is the same interface for `Later.Far`.

This adapts the pin-counting portions of Sean Eberhard's Improved modules
at c477f55, listed below. The original relabelling, averaging and covering
lemmas do not need changes. We keep actual cardinalities throughout.
Write Q = floor(log log n). A product of j graphs costs at most Q*j pins.
Each rotation can spend one further vertex, so the combined cost of the
product and the auxiliary set is at most 100000*Q*log n. The corresponding
increase in the final pin count still leaves room in the volume budget.
We retain the support conclusion before it is weakened to n/4.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Faster.Independent.ManyPins
open Initial Later Diameter250.Initial.Duo Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Duo.Rows n}

/-- One graph can use this many pins. Every fixed prefix length fits eventually. -/
def quota (n : ℕ) := ⌊log (log (n:ℝ))⌋₊

lemma quota_big (hn : Tall n) : 600000 ≤ quota n :=
  Nat.le_floor (by push_cast; linarith only [hn.deep])

lemma quota_one (hn : Tall n) : 1 ≤ quota n :=
  le_trans (by decide) (quota_big hn)

lemma quota_pos (hn : Tall n) : (1:ℝ) ≤ quota n := Nat.one_le_cast.mpr (quota_one hn)

lemma quota_eventually (k : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, k ≤ quota n := by
  filter_upwards [eventually_tall, eventually_log (exp (k:ℝ))] with n hn h
  exact Nat.le_floor ((le_log_iff_exp_le hn.plus).mpr h)

lemma allowance_quota (hn : Tall n) :
    allowance n * quota n < log (n:ℝ)^(152/100:ℝ) := by
  have lp := hn.plus
  have hp : 0 < log (log (n:ℝ)) := by linarith only [hn.deep]
  have bound : (quota n:ℝ) ≤ log (n:ℝ)^(1/100:ℝ) := by
    apply le_trans (Nat.floor_le hp.le)
    rw [← log_le_log_iff hp (by positivity),log_rpow lp]
    linarith only [log_deep hn,hp]
  have pos : 0 < (quota n:ℝ) := zero_lt_one.trans_le (quota_pos hn)
  apply (mul_lt_mul_of_pos_right (allowance_lt hn) pos).trans_le
  apply (mul_le_mul_of_nonneg_left bound (by positivity :
    0 ≤ log (n:ℝ)^(151/100:ℝ))).trans
  rw [← rpow_add lp]
  exact le_of_eq (by norm_num)

/- ProfileEnd. The final test counts the actual pins in the narrow case. -/
def SmallMoves (S : Finset (A n)) (r c : ℝ) :=
  ∃ T : Finset (Fin n), (T.card:ℝ) ≤ c ∧
    ∀ g, Allowed S r T g → 5*(moved g).card ≤ n

lemma SmallMoves.mono (h : SmallMoves S r c) (e : c ≤ b) : SmallMoves S r b := by
  obtain ⟨T,t,w⟩ := h
  exact ⟨T,t.trans e,w⟩

lemma few_moved (hy : (99/100:ℝ)*n ≤ Y.card) (w : ∀ x ∈ Y, g.val x = x) :
    5*(moved g).card ≤ n := by
  have sub : moved g ⊆ Yᶜ :=
    fun _ hx => mem_compl.mpr (fun y => Equiv.Perm.mem_support.mp hx (w _ y))
  have p : (Yᶜ.card:ℝ)+Y.card = n := by exact_mod_cast (by simp : Yᶜ.card+Y.card = n)
  have q : 5*(Yᶜ.card:ℝ) ≤ n := by linarith only [hy,p,Nat.cast_nonneg (α:=ℝ) n]
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (by exact_mod_cast q)

lemma too_few (hp : 0 < p) (b : (n:ℝ) < p)
    (hy : (99/100:ℝ)*n ≤ (trusted S r T (n/p)).card) (hg : Allowed S r T g) :
    5*(moved g).card ≤ n := by
  apply few_moved hy
  intro x hx
  by_contra e
  have q : (1:ℝ) ≤ (alternatives S r T x).card := by
    exact_mod_cast (show 1 ≤ (alternatives S r T x).card from
      card_pos.mpr ⟨_,hg.in_alt e⟩)
  exact ((div_lt_one hp).mpr b).not_ge (q.trans (in_trust.mp hx))

section Profile
open Diameter250.Initial.Duo.Kit
variable {K : ℝ} (D : Kit S r a s K b)

def endCost (n : ℕ) := 10*(root n:ℝ)^2*(2*quota n) + 10*(root n:ℝ)*(4*log (n:ℝ)*(3*quota n))
def fullCost (K b : ℝ) (n : ℕ) := repeats (root n) * profileFee K b n + endCost n

def AffordableWide : Prop :=
  (s^root n)^8 ≤ n → D.P.card ≤ (2*quota n) ∧
    ∃ U V Q : Finset (Fin n), Q.card ≤ (3*quota n) ∧ Guard S (18*r) Q U V ∧
      1 ≤ 2*s*density U ∧ density U ≤ 1/2 ∧
        density V ≤ (1+1/(root n:ℝ))*density U

lemma finishWide (hn : (seed K:ℝ) ≤ n) (hs : Wide s) (cheap : AffordableWide D) :
    SmallMoves S (8*r) (fullCost K b n) := by
  have h := D.draw.tall
  have sp := D.scale
  have bp := h.plus
  obtain ⟨T,c,q⟩ := D.profile hn hs (show 1 ≤ root n by have := root_big h;omega)
  rw [show 8*root n = root n*8 by omega,pow_mul] at q
  by_cases room : (s^root n)^8 ≤ n
  · obtain ⟨pc,U,V,Q,qc,guard,lo,hi,z⟩ := cheap room
    obtain ⟨m,e⟩ := screen_length h hs.1 room lo hi z
    obtain ⟨P,p,w⟩ := D.set_traps q (by linarith only [hs.1])
    obtain ⟨H,v,f⟩ := e.clear D.draw D.pos guard w
    have bound : ((P ∪ H).card:ℝ) ≤ endCost n := by
      apply (pin_union _ _ p v).trans
      unfold endCost
      have hP : (D.P.card:ℝ) ≤ (2*quota n) := by exact_mod_cast pc
      have hQ : (Q.card:ℝ) ≤ (3*quota n) := by exact_mod_cast qc
      exact add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul e.short hQ (by positivity)
          (by positivity)) (by positivity))
    refine ⟨T ∪ (P ∪ H),pin_union _ _ c bound,?_⟩
    intro g hg
    have u := hg.mono le_rfl (show P ∪ H ⊆ T ∪ (P ∪ H) from subset_union_right)
    exact few_moved q (fun x _ => f g (hg.mono le_rfl subset_union_left)
      (u.mono le_rfl subset_union_left) (u.mono le_rfl subset_union_right) x)
  have t : 0 ≤ endCost n := by unfold endCost;positivity
  exact ⟨T,c.trans (le_add_of_nonneg_right t),fun _ hg =>
    too_few (by positivity) (not_le.mp room) q hg⟩

/- DuoFees. The total cost is at most the original allowance times the quota. -/
lemma bill (hn : Tall n) (fee : b ≤ 100000*log (n:ℝ)*quota n) :
    fullCost scaleK b n ≤ allowance n * quota n := by
  let c := 100000*log (n:ℝ)
  have x : Kit.profileFee scaleK b n ≤ Kit.profileFee scaleK c n * quota n := by
    unfold Kit.profileFee
    have d : b ≤ c * quota n := fee
    linarith only [d,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (Kit.turns n)),
      mul_le_mul_of_nonneg_left (quota_pos hn) (Nat.cast_nonneg (α:=ℝ) (Kit.seed scaleK))]
  have y : endCost n = Kit.tailFee n * quota n := by
    unfold endCost Kit.tailFee
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_right (main_bill hn (b:=c) le_rfl)
    (Nat.cast_nonneg (α:=ℝ) (quota n)))
  unfold fullCost Kit.profileTotal
  rw [y,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left x (by positivity)) le_rfl

lemma paidWide (D : Kit S r a s scaleK b) (fee : b ≤ 100000*log (n:ℝ)*quota n)
    (hs : (root n:ℝ) ≤ s) (cheap : AffordableWide D) :
    SmallMoves S (8*r) (allowance n * quota n) := by
  have h := D.draw.tall
  have c : (seed scaleK:ℝ) ≤ n :=
    (seed_cost h).trans (by linarith only [log_le_sub_one_of_pos h.pos])
  exact (finishWide D c (wide_of_root h hs) cheap).mono (bill h fee)

end Profile

/- DirectEnd. A row can require a vertex in addition to two sets of pins. -/
lemma directWide {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : 0 ≤ r)
    (hs : 19/10 ≤ s) (small : s ≤ 1000*root n)
    (p : P.card ≤ (3*quota n)) (g : Guard S (18*r) P U V)
    (lo : (9/10:ℝ)*n ≤ s*U.card) (hi : s*V.card ≤ (n:ℝ)) :
    SmallMoves S (8*r) (allowance n * quota n) := by
  obtain ⟨v,hv,b⟩ := sample_all ν (fun x y σ => σ.val x ∈ U ∧ σ.val y ∉ V)
    (fun _ _ xy => row_chance h xy hs lo hi) (row_cost h.tall hs small)
  refine ⟨collect P v,?_,?_⟩
  · apply (collect_bound P v).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (allowance_base h.tall)
      (Nat.cast_nonneg (α:=ℝ) (quota n)))
    have c : (P.card:ℝ) ≤ 3*quota n := by exact_mod_cast p
    have k := root_pos h.tall
    unfold draws_row
    push_cast
    linarith only [mul_le_mul_of_nonneg_left c (pow_pos k 3).le,
      mul_le_mul_of_nonneg_right (root_upper h.tall)
        (mul_nonneg k.le (Nat.cast_nonneg (α:=ℝ) (quota n))),
      mul_nonneg (mul_pos h.tall.plus k).le (Nat.cast_nonneg (α:=ℝ) (quota n))]
  intro σ hσ
  have e (x : Fin n) : σ.val x = x := by
    by_contra ne
    obtain ⟨i,u,w⟩ := b x (σ.val x) (Ne.symm ne)
    have a := g.move hr (s:=8*r) (by positivity) (pool_mem.mp hv i) (by linarith)
    exact w (in_pull.mp (a.act (hσ.collect i) (in_pull.mpr u)))
  exact few_moved (Y:=univ) (by simp;linarith only [h.tall.pos]) (fun x _ => e x)

/- BaseProduct and AxisGraph. Composition adds the pulled-back pin sets. -/
structure WideBase (S : Finset (A n)) (r a : ℝ) where
  μ : Babai.Law (ball S r)
  draw : Draw μ
  pos : 0 ≤ r
  two : 2 ≤ a
  cap : 2*a ≤ n
  P : Finset (Fin n)
  F : Duo.Rows n
  J : Duo.Rows n
  pins : P.card ≤ quota n
  action : Guarded S (20*r) P F J
  deg : Caps J a
  enough : (1-2/log (n:ℝ)^2)*n*a ≤ total F
  simple : 10 ≤ a → Loopless F

namespace WideBase
variable (D : WideBase S r a)
include D
lemma price : 0 < a := lt_of_lt_of_le (by norm_num) D.two

lemma add_loss (i : ℕ) :
    loss n a i + 2/log (n:ℝ)^2 + 1/(n:ℝ)+2*a^i*a/n ≤ loss n a (i+1) := by
  unfold loss
  push_cast
  rw [pow_succ a i]
  have q := mul_le_mul_of_nonneg_right D.two (pow_nonneg D.price.le i)
  have u := div_le_div_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) n)
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [u]

lemma compose (j : ℕ) :
    ∃ (P : Finset (Fin n)) (F J : Duo.Rows n), P.card ≤ quota n*j ∧ Guarded S (18*r) P F J ∧ Caps J (a^j) ∧
      (1-loss n a j)*n*a^j ≤ total F := by
  have rp := D.pos
  have ap := D.price
  induction j with
  | zero =>
    refine ⟨∅,diagonal n,diagonal n,by simp,?_,?_,?_⟩
    · refine ⟨le_rfl,?_⟩
      intro g hg x y hy
      simp only [diagonal,mem_singleton] at hy ⊢
      rw [hy]
    · refine ⟨fun x => by simp [diagonal],fun x => ?_⟩
      have e : Duo.col (diagonal n) x = {x} := by ext y;simp [diagonal,eq_comm]
      simp [e]
    have y : total (diagonal n) = n := by simp [total,diagonal]
    rw [y,pow_zero,mul_one]
    apply mul_le_of_le_one_left (Nat.cast_nonneg _)
    have p := D.draw.tall.plus
    unfold loss
    exact sub_le_self _ (by positivity)
  | succ i ih =>
    obtain ⟨P,F,J,pc,h,c,q⟩ := ih
    obtain ⟨σ,u,t⟩ := add_factor D.draw (D.deg.down D.action.sub) ap.le D.enough
      (c.down h.sub) q
    have g := D.action.move rp (s:=18*r) (by positivity) u (by linarith)
    refine ⟨P ∪ pull σ D.P,_,_,?_,h.join g,?_,?_⟩
    · apply (card_union_le _ _).trans
      rw [pull_size,Nat.mul_succ]
      exact Nat.add_le_add pc D.pins
    · rw [pow_succ]
      exact c.join (D.deg.renamed σ) (by positivity) ap.le
    apply le_trans _ t
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (D.add_loss i) _) (Nat.cast_nonneg _)) (by positivity)

end WideBase

structure WideAxis (S : Finset (A n)) (r a s : ℝ) (j : ℕ) where
  w : Width n a j s
  P : Finset (Fin n)
  F : Duo.Rows n
  J : Duo.Rows n
  cost : P.card ≤ quota n*j
  valid : Guarded S (18*r) P F J
  cap : Caps J (a^j)
  simple : Loopless F
  enough : (1-1/100:ℝ)*n*a^j ≤ total F
  rich : 1000*(root n:ℝ) ≤ s → (1-1/(2*root n:ℝ))*n*a^j ≤ total F

lemma axisExists (w : Width n a j s) (p : P.card ≤ quota n*j) (g : Guarded S (18*r) P F J)
    (c : Caps J (a^j)) (l : Loopless F)
    (u : (1-e)*n*a^j ≤ total F)
    (err : e ≤ 1/100 ∧ (1000*(root n:ℝ) ≤ s → e ≤ 1/(2*root n))) :
    Nonempty (WideAxis S r a s j) := by
  have lower (d : ℝ) (h : e ≤ d) : (1-d)*n*a^j ≤ total F :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left h _) (Nat.cast_nonneg n)) (pow_nonneg w.base.le _)).trans u
  exact ⟨⟨w,P,F,J,p,g,c,l,lower _ err.1,fun b => lower _ (err.2 b)⟩⟩

lemma WideBase.axis (D : WideBase S r a) (w : Width n a j s) : Nonempty (WideAxis S r a s j) := by
  by_cases eq : j = 1
  · subst j
    have c : 10 ≤ a := by
      have z := w.power_big
      rw [pow_one] at z
      linarith only [z,w.tall.long]
    exact axisExists w (by simpa using D.pins) (D.action.down (by linarith only [D.pos]))
      (by simpa using D.deg) (D.simple c) (by simpa using D.enough) (w.both (log_fine w.tall))
  have j2 : 2 ≤ j := by have := w.pos;omega
  obtain ⟨P,F,J,p,g,c,q⟩ := D.compose j
  have jp := pow_pos w.base j
  have e : loss n a j + 1/a^j ≤ 20/log (n:ℝ)+4/s := by
    have np := w.tall.pos
    have sp := w.plus
    have t : 4*a^j/n = 4/s := by rw [← w.factor];field_simp
    unfold loss
    rw [t]
    linarith only [w.total_loss]
  apply axisExists w p g.without_loops
    (c.down (show Duo.cut J ≤ J from fun _ => erase_subset _ _))
    (show Loopless (Duo.cut F) from fun _ => notMem_erase _ _) _ (w.both_large j2 e)
  apply le_trans _ (cut_total F)
  have z : (1-(loss n a j + 1/a^j))*n*a^j = (1-loss n a j)*n*a^j - n := by
    field_simp
    ring
  rw [z]
  exact sub_le_sub q le_rfl

/- AxisUse and Assembly. The direct test needs at most two copies of the graph. -/
namespace WideAxis
variable (E : WideAxis S r a s j)
include E

lemma short (h : j ≤ 2) : E.P.card ≤ (2*quota n) :=
  E.cost.trans (by simpa only [mul_comm] using Nat.mul_le_mul_left (quota n) h)

lemma direct_test {ν : Babai.Law (ball S r)} (d : Draw ν) (hr : 0 ≤ r)
    (small : s ≤ 1000*root n) : SmallMoves S (8*r) (allowance n * quota n) := by
  obtain ⟨x,y⟩ := large_row (b:=(1-1/100)*a^j) E.w.tall
    (le_trans (le_of_eq (by ring)) E.enough)
  have p : (insert x E.P).card ≤ (3*quota n) :=
    (card_insert_le _ _).trans (by have := E.short (E.w.cheap small); have := quota_one E.w.tall; omega)
  apply directWide (s:=s) d hr (by linarith only [E.w.size]) small p (E.valid.row x)
  · linarith only [mul_le_mul_of_nonneg_left y E.w.plus.le,E.w.factor,E.w.tall.pos]
  linarith only [mul_le_mul_of_nonneg_left (E.cap.out x) E.w.plus.le,E.w.factor]

lemma mask_row (s0 : 1000*(root n:ℝ) ≤ s) (room : (s^root n)^8 ≤ n) :
    ∃ U V Q : Finset (Fin n), Q.card ≤ (3*quota n) ∧ Guard S (18*r) Q U V ∧
      1 ≤ 2*s*density U ∧ density U ≤ 1/2 ∧
        density V ≤ (1+1/(root n:ℝ))*density U := by
  let k := (root n:ℝ)
  have hk : 1 ≤ k := by unfold k;exact_mod_cast (show 1 ≤ root n by have := root_big E.w.tall;omega)
  have kp := zero_lt_one.trans_le hk
  have np := E.w.tall.pos
  obtain ⟨x,y⟩ := large_row (b:=(1-1/(2*k))*a^j) E.w.tall
    (le_trans (le_of_eq (by ring)) (E.rich s0))
  have p : (insert x E.P).card ≤ (3*quota n) :=
    (card_insert_le _ _).trans (by have := E.short (E.w.narrow room); have := quota_one E.w.tall; omega)
  have z := E.cap.out x
  have v := pow_pos E.w.base j
  have c : 1/2 ≤ 1-1/(2*k) := by
    have e : 1/(2*k) ≤ 1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by linarith only [hk])
    linarith only [e]
  refine ⟨_,_,_,p,E.valid.row x,?_,?_,?_⟩
  · have q := (mul_le_mul_of_nonneg_right c v.le).trans y
    unfold density
    rw [← mul_div_assoc,le_div_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left q E.w.plus.le,E.w.factor]
  · unfold density
    rw [div_le_iff₀ np]
    have e := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (E.valid.sub x))).trans z
    linarith only [e,E.w.factor,mul_le_mul_of_nonneg_left E.w.size v.le]
  have q : 1 ≤ (1+1/k)*(1-1/(2*k)) := by
    field_simp
    linarith only [hk]
  have l := mul_le_mul_of_nonneg_right q v.le
  have e := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 1+1/k)
  unfold density
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ np.le
  change _ ≤ (1+1/k)*_
  linarith only [z,l,e]

end WideAxis

structure WideAuxiliary (S : Finset (A n)) (r s : ℝ) where
  P : Finset (Fin n)
  U : Finset (Fin n)
  V : Finset (Fin n)
  price : (P.card:ℝ) ≤ 50000*log (n:ℝ)*quota n
  act : Guard S (18*r) P U V
  lo : s^2 ≤ scaleK*U.card
  hi : (V.card:ℝ) ≤ scaleK*s^2

lemma WideBase.run (D : WideBase S r a) (E : WideAxis S r a s j)
    (big : 1000*(root n:ℝ) ≤ s) (A : WideAuxiliary S r s) :
    SmallMoves S (8*r) (allowance n * quota n) := by
  let C := 100000*log (n:ℝ)*quota n
  have p : (E.P.card:ℝ)+A.P.card ≤ C := by
    unfold C
    have pinCount := (Nat.cast_le (α:=ℝ)).mpr E.cost
    push_cast at pinCount
    linarith only [pinCount,A.price,
      mul_le_mul_of_nonneg_right E.w.steps (Nat.cast_nonneg (α:=ℝ) (quota n)),
      mul_nonneg E.w.tall.plus.le (Nat.cast_nonneg (α:=ℝ) (quota n))]
  let L : Kit S r (a^j) s scaleK C :=
    ⟨D.μ,D.draw,D.pos,pow_pos D.price j,E.w.plus,E.w.factor,scaleK_one,
      E.F,E.J,A.U,A.V,E.P,A.P,E.valid,A.act,E.cap,E.simple,E.enough,A.lo,A.hi,p⟩
  have q : (root n:ℝ) ≤ s := by linarith only [big,root_pos E.w.tall]
  exact paidWide L le_rfl q (fun room => ⟨E.short (E.w.narrow room),E.mask_row big room⟩)

lemma wholeWide (w : Width n a j s) (thin : 2*j*log a ≤ log (n:ℝ)+1000) :
    Nonempty (WideAuxiliary S r s) := by
  have p := w.tall.plus
  have np := w.tall.pos
  have sp := w.plus
  have cp := zero_lt_one.trans_le scaleK_one
  refine ⟨⟨∅,univ,univ,by simp;positivity,guard_all,?_,?_⟩⟩
  · rw [card_univ,Fintype.card_fin,← log_le_log_iff (by positivity) (by positivity),
      log_pow,log_mul cp.ne' np.ne',scaleK,log_exp]
    push_cast
    linarith only [w.log_scale,w.reach]
  rw [card_univ,Fintype.card_fin,← log_le_log_iff np (by positivity),
    log_mul cp.ne' (by positivity),log_pow,scaleK,log_exp]
  push_cast
  linarith only [w.log_scale,thin]

lemma adjustWide {m : ℕ} (hn : Tall n)
    (guard : Guard S (18*r) P U V) (price : P.card ≤ 1+(quota n+1)*m)
    (len : (m:ℝ) ≤ 2*log (n:ℝ)) (sp : 0 < s)
    (pad : |p-2*log s| ≤ 2000)
    (lo : exp p/2 ≤ U.card) (hi : (V.card:ℝ) ≤ 2*exp p) :
    Nonempty (WideAuxiliary S r s) := by
  have cp := zero_lt_one.trans_le scaleK_one
  have t : (P.card:ℝ) ≤ 50000*log (n:ℝ)*quota n := by
    have c := (Nat.cast_le (α:=ℝ)).mpr price
    push_cast at c
    linarith only [c,len,hn.long,mul_le_mul_of_nonneg_right len
      (Nat.cast_nonneg (α:=ℝ) (quota n)),mul_le_mul_of_nonneg_left (quota_pos hn) hn.plus.le]
  refine ⟨⟨P,U,V,t,guard,?_,?_⟩⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left lo cp.le)
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul cp.ne' (by positivity),
      log_pow,log_div (by positivity) (by norm_num),log_exp,scaleK,log_exp]
    push_cast
    linarith only [(abs_le.mp pad).1,log_two_lt_d9]
  apply hi.trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul cp.ne' (by positivity),
    log_mul (by norm_num) (by positivity),log_exp,log_pow,scaleK,log_exp]
  push_cast
  linarith only [(abs_le.mp pad).2,log_two_lt_d9]

/- RotateSets and FindSets. Each step spends at most (quota n+1) pins. -/
open Babai.Alt.Slot.Build

def WideSegment (S : Finset (A n)) (r : ℝ) (i : ℕ) (b c : ℝ) :=
  ∃ P U V : Finset (Fin n), P.card ≤ 1+(quota n+1)*i ∧ Guard S (18*r) P U V ∧
    (1-c)*b ≤ U.card ∧ (V.card:ℝ) ≤ (1+c)*b

namespace WideBase
variable (D : WideBase S r a)
include D

lemma expand (seg : WideSegment S r i s c) (sp : 0 < s) (ec : c ≤ 1/2)
    (f : log (s*a) = p) (hi : 40 < log (n:ℝ)-p) :
    WideSegment S r (i+1) (s*a) (c+Tri.charge (log (n:ℝ)) p) := by
  obtain ⟨P,U,V,u,h,l,t⟩ := seg
  have hn := D.draw.tall
  have ap := D.price
  obtain ⟨g,hg,w⟩ := exists_max_image _ (fun g => ((cover (label g D.F) U).card:ℝ))
    D.μ.nonempty
  have rp := D.pos
  have z := D.action.move rp (s:=18*r) (by positivity) hg (by linarith)
  refine ⟨_,_,_,?_,h.step z,?_,?_⟩
  · apply (card_union_le _ _).trans
    rw [pull_size,Nat.mul_succ];have := D.pins;omega
  · have us : (U.card:ℝ) ≤ 2*s := by
      linarith only [t,(Nat.cast_le (α:=ℝ)).mpr (card_le_card h.sub),
        mul_le_mul_of_nonneg_right ec sp.le,sp]
    have a1 : (1-c)*(s*a) ≤ (U.card:ℝ)*a := by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right l ap.le
    have a2 : (U.card:ℝ)*a ≤ 2*(s*a) := by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right us ap.le
    have q := expand_charge hn (mul_pos sp ap) f hi a1 a2 (by positivity)
    apply le_trans _ (D.μ.cap _ _ w)
    apply le_trans _ (spread_lower D.draw (D.deg.down D.action.sub) ap.le D.enough U)
    exact q.trans_eq (by ring)
  apply ((D.deg.renamed g).price _).trans
  linarith only [mul_le_mul_of_nonneg_right t ap.le,
    mul_nonneg (charge_nn hn p) (mul_pos sp ap).le]

lemma best : ∃ x, (1-2/log (n:ℝ)^2)*a ≤ ((D.F x).card:ℝ) :=
  large_row D.draw.tall ((le_of_eq (by ring)).trans D.enough)

lemma meet (seg : WideSegment S r i s c) (sp : 0 < s) (ec : c ≤ 1/2)
    (f : log (s*a/n) = p) :
    WideSegment S r (i+1) (s*a/n) (c+Tri.charge (log (n:ℝ)) p) := by
  obtain ⟨P,U,V,u,h,l,t⟩ := seg
  have hn := D.draw.tall
  have ap := D.price
  have lp := hn.plus
  have np := hn.pos
  obtain ⟨x,lo⟩ := D.best
  have hi := D.deg.out x
  have top : (V.card:ℝ) * (D.J x).card/n ≤ (1+c)*(s*a/n) := by
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul t hi (by positivity) ((Nat.cast_nonneg _).trans t)) np.le
  have bnd : (V.card:ℝ) * (D.J x).card/n ≤ 2*(s*a/n) := by
    linarith only [top,mul_le_mul_of_nonneg_right ec (by positivity : 0 ≤ s*a/n),
      (by positivity : 0 < s*a/n)]
  have le := (Nat.cast_le (α:=ℝ)).mpr (card_le_card h.sub)
  have lf := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (D.action.sub x))
  have q := (div_le_div_of_nonneg_right
    (mul_le_mul le lf (by positivity) (by positivity)) np.le).trans bnd
  obtain ⟨g,hg,y,z⟩ := two_choices D.draw (by positivity) q bnd
  have rp := D.pos
  have gd := (D.action.row x).move rp (s:=18*r) (by positivity) hg (by linarith)
  have fee := cross_loss hn (by positivity) f
  refine ⟨_,_,_,?_,h.meet gd,?_,?_⟩
  · apply (card_union_le _ _).trans
    rw [pull_size,Nat.mul_succ];have := D.pins;have := card_insert_le x D.P;omega
  · have low : (1-c-2/log (n:ℝ)^2)*(s*a/n) ≤ (U.card:ℝ) * (D.F x).card/n := by
      have cp : 0 ≤ c := by
        by_contra! e
        linarith only [mul_neg_of_neg_of_pos e sp,l,t,le]
      have e := mul_le_mul l lo (by
        have z := hn.long
        have v : 2/log (n:ℝ)^2 ≤ 1 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [z]
        exact mul_nonneg (sub_nonneg.mpr v) ap.le) (Nat.cast_nonneg U.card)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ np.le
      linarith only [e,mul_nonneg (mul_nonneg cp
        (by positivity : 0 ≤ 2/log (n:ℝ)^2)) (mul_pos sp ap).le]
    linarith only [low,y,fee]
  linarith only [z,top,fee,mul_nonneg
    (by positivity : 0 ≤ 2/log (n:ℝ)^2) (by positivity : 0 ≤ s*a/n)]

end WideBase

namespace WideBase
variable (D : WideBase S r a)
include D

lemma initial : WideSegment S r 0 1 0 := by
  let x : Fin n := ⟨0,by have := D.draw.tall.size;omega⟩
  exact ⟨_,_,_,by simp,guard_start x,by simp,by simp⟩

lemma rotate (o : Spin (log (n:ℝ)) (log a) 40 k) (ik : i ≤ k) :
    WideSegment S r i (exp (place (log (n:ℝ)) (log a) i))
      (Tri.fees (log (n:ℝ)) (log a) i) := by
  induction i with
  | zero => simpa only [place_zero,exp_zero,Tri.fees,range_zero,sum_empty] using D.initial
  | succ i ih =>
    have e : i ≤ k := by omega
    have seg := ih e
    have err := Tri.modest o e
    let z := place (log (n:ℝ)) (log a) (i+1)
    have t : Tri.fees (log (n:ℝ)) (log a) (i+1) =
        Tri.fees (log (n:ℝ)) (log a) i + Tri.charge (log (n:ℝ)) z := sum_range_succ _ _
    rw [t]
    rcases o.step i with f|f
    · have u := congrArg exp f
      rw [exp_add,exp_log D.price] at u
      rw [u]
      exact D.expand seg (exp_pos _) err (by rw [← u,log_exp]) (o.between (by omega) ik).2
    have u := congrArg exp f
    rw [exp_sub,exp_add,exp_log D.price,exp_log D.draw.tall.pos] at u
    rw [u]
    exact D.meet seg (exp_pos _) err (by rw [← u,log_exp])

lemma auxiliary (w : Width n a j s) (big : 1000*(root n:ℝ) ≤ s) :
    Nonempty (WideAuxiliary S r s) := by
  by_cases thin : 2*j*log a ≤ log (n:ℝ)+1000
  · exact wholeWide w thin
  obtain ⟨k,i,o,c,q⟩ := phase w big (not_le.mp thin)
  obtain ⟨P,U,V,f,h,l,b⟩ := D.rotate o c
  have m := Tri.modest o c
  have l' : (i:ℝ) ≤ 2*log (n:ℝ) := by
    linarith only [(Nat.cast_le (α:=ℝ)).mpr c,o.length,w.tall.plus]
  refine adjustWide w.tall h f l' w.plus q ?_ ?_
  · linarith only [l,mul_le_mul_of_nonneg_right m
      (exp_pos (place (log (n:ℝ)) (log a) i)).le]
  linarith only [b,mul_le_mul_of_nonneg_right m
    (exp_pos (place (log (n:ℝ)) (log a) i)).le,exp_pos (place (log (n:ℝ)) (log a) i)]

lemma controls : SmallMoves S (8*r) (allowance n * quota n) := by
  obtain ⟨j,s,w⟩ := find_width D.draw.tall D.two D.cap
  obtain ⟨E⟩ := D.axis w
  rcases le_total s (1000*(root n:ℝ)) with small|big
  · exact E.direct_test D.draw D.pos small
  obtain ⟨A⟩ := D.auxiliary w big
  exact D.run E big A

end WideBase

/- ClippedGraph. Only the initial cardinality and support conclusion change. -/
lemma fromFull (q : Full S (10*r) k P G H d) (hr : 0 ≤ r) :
    Guarded S (20*r) P (row G) (row H) := by
  refine ⟨fun _ _ hx => row_iff.mpr (q.sub (row_iff.mp hx)),?_⟩
  intro g hg x y xy
  exact row_iff.mpr (q.acts g (ball_mono (by linarith only [hr] : 20*r ≤ 3*(10*r))
    hg.1) hg.2 (row_iff.mp xy))

lemma denseStart {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : 0 ≤ r)
    (q : Full S (10*r) k P G H d) (t : (1-2* fine n)*n*d ≤ (G.card:ℝ)) (small : k ≤ quota n)
    (gt : (n:ℝ) ≤ 2*d) :
    SmallMoves S (8*r) (allowance n * quota n) := by
  have c := rows_of_bound q.bounded
  have hi : 100*(d:ℝ) ≤ 51*n := by exact_mod_cast (show 100*d ≤ 51*n by
    have := q.half;omega)
  obtain ⟨x,b⟩ := large_row (F:=row G) (b:=(1-2* fine n)*d) h.tall
    (by rw [show total (row G) = G.card from row_sum G];linarith only [t])
  have p := (card_insert_le x P).trans (show P.card + 1 ≤ (3*quota n) by rw [q.pins];have := quota_one h.tall;omega)
  have k : (1:ℝ) ≤ root n := by exact_mod_cast (show 1 ≤ root n by
    have := root_big h.tall;omega)
  have v : 2*fine n ≤ 1/100 := by
    have w := (log_fine h.tall).trans (root_inverse h.tall)
    have e : 1/(4*(root n:ℝ)) ≤ 1/100 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have f : (15000:ℝ) ≤ root n := by exact_mod_cast root_big h.tall
        linarith only [f])
    simpa only [fine,div_eq_mul_inv] using w.trans e
  apply directWide (s:=19/10) h hr le_rfl (by linarith only [k]) p (((fromFull q hr).row x).down (by linarith only [hr]))
  · linarith only [b,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg d),gt,h.tall.pos]
  linarith only [c.out x,hi,h.tall.pos]

lemma clipWide {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : 0 ≤ r)
    (q : Full S (10*r) k P G H d) (t : (1-2* fine n)*n*d ≤ (G.card:ℝ)) (small : k ≤ quota n) :
    SmallMoves S (8*r) (allowance n * quota n) := by
  by_cases e : (n:ℝ) ≤ 2*d
  · exact denseStart h hr q t small e
  have c := rows_of_bound q.bounded
  have g := fromFull q hr
  have z : Loopless (row G) := fun _ h => q.bounded.simple _ (q.sub (row_iff.mp h))
  have f : (1-2/log (n:ℝ)^2)*n*d ≤ total (row G) := by
    rw [show total (row G) = G.card from row_sum G]
    simpa only [fine,div_eq_mul_inv] using t
  by_cases low : 2 ≤ d
  · let D : WideBase S r d :=
      ⟨ν,h,hr,by exact_mod_cast low,le_of_not_ge e,P,row G,row H,(q.pins.le.trans small),g,c,f,fun _ => z⟩
    exact D.controls
  have o : d = 1 := by have := q.pos;omega
  subst d
  have a : (1-2/log (n:ℝ)^2)*n*((1:ℝ)+1) ≤ total (loops (row G)) := by
    rw [z.total_insert]
    push_cast at f
    have p := h.tall.plus
    linarith only [f,mul_nonneg (by positivity : 0 ≤ 2/log (n:ℝ)^2)
      (Nat.cast_nonneg (α:=ℝ) n)]
  let D : WideBase S r ((1:ℕ)+1:ℝ) :=
    ⟨ν,h,hr,by norm_num,by push_cast;linarith only [h.tall.huge],P,_,_,(q.pins.le.trans small),g.with_loops,
      c.with_loops,by simpa only [Nat.cast_one] using a,by push_cast;norm_num⟩
  exact D.controls

/-- The conversion from Improved.Duet works for relative error at most 1/n. -/
lemma draw_of_relative {ν : Babai.Law (ball S r)} (hn : Tall n)
    (mix : ν.Mixes (Tuples n 2) e) (eps : e ≤ 1/(n:ℝ)) : Draw ν := by
  have np := hn.pos
  have n2 : (2:ℝ) ≤ n := by linarith only [hn.huge]
  have room : 2+2 ≤ n := by have := hn.size; omega
  refine ⟨hn,?_,?_⟩
  · intro x y
    have a := abs_le.mp (Babai.Law.mixes_iff.mp (marginal mix room (by decide : 1 ≤ 2))
      (pointTuple x) (pointTuple y))
    have same : (fun g : A n => if g • pointTuple x = pointTuple y then (1:ℝ) else 0) =
        fun g => bit (g.val x = y) := by
      funext g
      by_cases p : g.val x = y <;> simp [point_event,p]
    erw [same,tuple_card,Nat.descFactorial_one] at a
    unfold Babai.Law.prob
    simp only [div_eq_mul_inv,one_mul] at *
    have b := mul_le_mul_of_nonneg_right eps (inv_nonneg.mpr np.le)
    constructor <;> linarith only [a.1,a.2,b]
  intro x y hxy u v
  by_cases uv : u = v
  · subst v
    have zero : ν.prob (fun g => g.val x = u ∧ g.val y = u) = 0 := by
      rw [Babai.Law.prob,← ν.const 0]
      exact ν.congr fun g _ => bit_no fun p => hxy (g.val.injective (p.1.trans p.2.symm))
    rw [zero]
    positivity
  have a := (abs_le.mp (Babai.Law.mixes_iff.mp mix (pair x y hxy) (pair u v uv))).2
  have same : (fun g : A n => if g • pair x y hxy = pair u v uv then (1:ℝ) else 0) =
      fun g => bit (g.val x = u ∧ g.val y = v) := by
    funext g
    by_cases p : g.val x = u ∧ g.val y = v <;> simp only [pair_eq,bit] <;> simp [p]
  erw [same,tuple_card,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,
    Nat.cast_sub (by have := hn.size; omega),Nat.cast_one] at a
  have hm : 0 < (n:ℝ)-1 := by linarith
  have c : 0 < ((n:ℝ)-1)*n := by positivity
  refine le_trans (b := (1+1/(n:ℝ))/(((n:ℝ)-1)*n)) ?_ ?_
  · unfold Babai.Law.prob
    rw [div_eq_mul_inv]
    linarith only [a,mul_le_mul_of_nonneg_right eps (inv_nonneg.mpr c.le)]
  field_simp
  linarith only [n2]

/-- The graph obstruction for every prefix up to the quota and a pair draw. -/
theorem impossible_draw {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : (n:ℝ) ≤ r)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ))
    (far : ∀ g ∈ ball S (2*(n:ℝ)), g ≠ 1 → n < 5*(moved g).card)
    (q : Full S (10*r) k P G H d) (t : (1-2*fine n)*n*d ≤ (G.card:ℝ))
    (small : k ≤ quota n) : False := by
  have hn := h.tall
  obtain ⟨T,card,m⟩ := clipWide h (hn.pos.le.trans hr) q t small
  have u := mul_lt_mul_of_pos_right (card.trans_lt (allowance_quota hn)) hn.plus
  rw [← rpow_add_one hn.plus.ne'] at u
  have b := u.trans_le (rpow_le_rpow_of_exponent_le (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
    (by norm_num : (152:ℝ)/100+1 ≤ 257/100))
  obtain ⟨g,hg,ne,p⟩ := nontrivial_fixer (by have := hn.size;omega) hn.pos.le
    (rfl : T.card = T.card) (b.trans_le v)
  have rad : 2*(n:ℝ) ≤ 8*r := by linarith only [hr,hn.pos]
  exact (far g hg ne).not_ge (m g ⟨ball_mono rad hg,p⟩)

/-- In particular, the relative pair error n^(-10) of §6 suffices. -/
theorem impossible_relative {ν : Babai.Law (ball S r)} (hn : Tall n) (hr : (n:ℝ) ≤ r)
    (mix : ν.Mixes (Tuples n 2) (precision n 1))
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ))
    (far : ∀ g ∈ ball S (2*(n:ℝ)), g ≠ 1 → n < 5*(moved g).card)
    (q : Full S (10*r) k P G H d) (t : (1-2*fine n)*n*d ≤ (G.card:ℝ))
    (small : k ≤ quota n) : False := by
  have eps : precision n 1 ≤ 1/(n:ℝ) := by
    rw [precision,one_div]
    exact inv_anti₀ hn.pos (le_self_pow₀ hn.one.le (by decide))
  exact impossible_draw (draw_of_relative hn mix eps) hr v far q t small

/-- The one-fifth form of the many-pin obstruction in §6. -/
theorem impossible_fifth (hn : Tall n) (hr : (n:ℝ) ≤ r) (mix : Level S r 2)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ))
    (far : ∀ g ∈ ball S (2*(n:ℝ)), g ≠ 1 → n < 5*(moved g).card)
    (q : Full S (10*r) k P G H d) (t : (1-2*fine n)*n*d ≤ (G.card:ℝ))
    (small : k ≤ 600000) : False := by
  obtain ⟨ν,h⟩ := draw_of_level hn mix
  exact impossible_draw h hr v far q t (small.trans (quota_big hn))

/-- Drop-in version for the existing short-word exclusion. -/
theorem impossible (hn : Tall n) (hr : (n:ℝ) ≤ r) (mix : Level S r 2)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S)
    (q : Full S (10*r) k P G H d) (t : (1-2*fine n)*n*d ≤ (G.card:ℝ))
    (small : k ≤ 600000) : False := by
  apply impossible_fifth hn hr mix v _ q t small
  intro g hg ne
  have u := far g hg ne
  omega

end Diameter250.Faster.Independent.ManyPins
end
