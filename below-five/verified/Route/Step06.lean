import Route.Step05

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Improved, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Improved/Width.lean -/
/-!
# Choosing the first power close to the square root of the degree
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


/-- The first j for which 2j log a ≥ log n − 1000. -/
structure Width (n : ℕ) (a : ℝ) (j : ℕ) (s : ℝ) : Prop where
  tall : Tall n
  two : 2 ≤ a
  cap : 2*a ≤ n
  pos : 1 ≤ j
  reach : log (n:ℝ)-1000 ≤ 2*j*log a
  before : 2*((j:ℝ)-1)*log a < log (n:ℝ)-1000
  factor : a^j*s = n

lemma find_width (hn : Tall n) (ha : 2 ≤ a) (cap : 2*a ≤ n) :
    ∃ j s, Width n a j s := by
  have ap : 0 < a := by linarith only [ha]
  have u := log_le_log (by norm_num) ha
  have lp : 0 < 2*log a := by linarith only [u,log_two_gt_d9]
  let j := ⌈(log (n:ℝ)-1000)/(2*log a)⌉₊
  have hi : (log (n:ℝ)-1000)/(2*log a) ≤ j := Nat.le_ceil _
  have lo : (j:ℝ) < (log (n:ℝ)-1000)/(2*log a)+1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hn.long]) lp.le)
  have jp : 0 < (j:ℝ) :=
    lt_of_lt_of_le (div_pos (by linarith only [hn.long]) lp) hi
  refine ⟨j,n/a^j,hn,ha,cap,?_,?_,?_,?_⟩
  · exact_mod_cast jp
  · linarith only [(div_le_iff₀ lp).mp hi]
  · have z : (j:ℝ)-1 < (log (n:ℝ)-1000)/(2*log a) := by linarith only [lo]
    linarith only [(lt_div_iff₀ lp).mp z]
  field_simp

namespace Width
variable (w : Width n a j s)
include w

lemma base : 0 < a := lt_of_lt_of_le (by norm_num) w.two
lemma plus : 0 < s :=
  pos_of_mul_pos_right (w.tall.pos.trans_eq w.factor.symm) (pow_nonneg w.base.le j)
lemma log_scale : (j:ℝ)*log a + log s = log (n:ℝ) := by
  rw [← log_pow,← log_mul (pow_pos w.base _).ne' w.plus.ne',w.factor]

lemma lower_log : 1/2 ≤ log a := by
  linarith only [log_two_gt_d9,log_le_log (by norm_num) w.two]

lemma steps : (j:ℝ) ≤ 4*log (n:ℝ) := by
  have c : (1:ℝ) ≤ j := by exact_mod_cast w.pos
  linarith only [w.before,w.tall.long,
    mul_le_mul_of_nonneg_left w.lower_log (sub_nonneg.mpr c)]

lemma far (hj : 2 ≤ j) : 1000 ≤ log s := by
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have u : 0 ≤ log a := by linarith only [w.lower_log]
  linarith only [w.before,w.log_scale,mul_le_mul_of_nonneg_right j2 u]

lemma near (hj : 3 ≤ j) : log (n:ℝ) ≤ 4*log s := by
  have j3 : (3:ℝ) ≤ j := by exact_mod_cast hj
  have u : 0 ≤ log a := by linarith only [w.lower_log]
  linarith only [w.before,w.log_scale,mul_le_mul_of_nonneg_right j3 u]

lemma size : 2 ≤ s := by
  by_cases e : j = 1
  · have f := w.factor
    rw [e,pow_one] at f
    apply le_of_mul_le_mul_left _ w.base
    linarith only [f,w.cap]
  have z := w.far (by have := w.pos;omega)
  linarith only [z,log_le_sub_one_of_pos w.plus]

lemma narrow (room : (s^root n)^8 ≤ n) : j ≤ 2 := by
  have p := w.plus
  have c := log_le_log (by positivity) room
  rw [log_pow,log_pow] at c
  push_cast at c
  have z := log_pos (by linarith only [w.size] : 1 < s)
  have k : (1:ℝ) ≤ root n := by
    exact_mod_cast (show 1 ≤ root n by have := root_big w.tall;omega)
  by_contra! h
  linarith only [c,z,w.near (by omega),mul_le_mul_of_nonneg_right k z.le]

lemma cheap (small : s ≤ 1000*root n) : j ≤ 2 := by
  have t := w.tall.plus
  have l := log_le_log w.plus (small.trans
    (mul_le_mul_of_nonneg_left (root_hi w.tall) (by norm_num)))
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num)
    (sqrt_pos_of_pos t).ne',log_sqrt t.le] at l
  by_contra! h
  linarith only [l,w.near (by omega),w.tall.logs,w.tall.long,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000),log_two_lt_d9]

end Width

end Diameter250.Initial.Duo
end

/- Improved/Axis.lean -/
/-!
# Error estimates at the selected degree
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma log_square (hn : Tall n) : log (n:ℝ)^2 ≤ n :=
  (pow_le_pow_right₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ))
    (by decide : 2 ≤ 10)).trans (hn.spare.trans
      (Real.rpow_le_self_of_one_le hn.one.le (by norm_num)))

lemma inv_log (hn : Tall n) : 1/(n:ℝ) ≤ 1/log (n:ℝ)^2 :=
  one_div_le_one_div_of_le (sq_pos_of_pos hn.plus) (log_square hn)

lemma root_inverse (hn : Tall n) : 20/log (n:ℝ) ≤ 1/(4*root n) := by
  have k : (15000:ℝ) ≤ root n := by exact_mod_cast root_big hn
  have kp := root_pos hn
  rw [div_le_div_iff₀ hn.plus (by positivity)]
  linarith only [root_upper hn,mul_le_mul_of_nonneg_right k kp.le,k]

lemma log_fine (hn : Tall n) : 2/log (n:ℝ)^2 ≤ 20/log (n:ℝ) := by
  have p := hn.plus
  rw [div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul_of_nonneg_left (by linarith only [hn.long] :
    1 ≤ log (n:ℝ)) p.le,p]

lemma small_error (hn : Tall n) (h : e ≤ 1/(2*root n)) : e ≤ 1/100 := by
  have k : (15000:ℝ) ≤ root n := by exact_mod_cast root_big hn
  exact h.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [k]))

namespace Width
variable (w : Width n a j s)
include w

lemma power_big : log (n:ℝ) ≤ a^j := by
  apply (log_le_log_iff w.tall.plus (pow_pos w.base _)).mp
  rw [log_pow]
  linarith only [w.tall.long,w.tall.logs,w.reach]

lemma long_scale (hj : 2 ≤ j) : 10000 ≤ s := by
  have l := w.far hj
  apply (log_le_log_iff (by norm_num) w.plus).mp
  have h : (10000:ℝ) ≤ 2^14 := by norm_num
  have c := log_le_log (by norm_num) h
  rw [log_pow] at c
  push_cast at c
  linarith only [c,log_two_lt_d9,l]

lemma total_loss :
    j*(2/log (n:ℝ)^2+1/n)+1/a^j ≤ 20/log (n:ℝ) := by
  have p := w.tall.plus
  have q : 2/log (n:ℝ)^2+1/n ≤ 3/log (n:ℝ)^2 := by
    have f := inv_log w.tall
    simp only [div_eq_mul_inv] at f ⊢
    linarith only [f]
  have t := mul_le_mul w.steps q (by positivity) (by positivity)
  have u := one_div_le_one_div_of_le p w.power_big
  rw [show 4*log (n:ℝ)*(3/log (n:ℝ)^2) = 12/log (n:ℝ) by field_simp;ring] at t
  simp only [div_eq_mul_inv] at t u ⊢
  linarith only [t,u,inv_pos.mpr p]

lemma both (h : e ≤ 20/log (n:ℝ)) :
    e ≤ 1/100 ∧ (1000*(root n:ℝ) ≤ s → e ≤ 1/(2*root n)) := by
  have p := root_pos w.tall
  have u := h.trans (root_inverse w.tall)
  have t := u.trans (one_div_le_one_div_of_le
    (by positivity : (0:ℝ) < 2*root n) (by linarith only [p]))
  exact ⟨small_error w.tall t,fun _ => t⟩

lemma both_large (hj : 2 ≤ j) (h : e ≤ 20/log (n:ℝ)+4/s) :
    e ≤ 1/100 ∧ (1000*(root n:ℝ) ≤ s → e ≤ 1/(2*root n)) := by
  have p := root_pos w.tall
  have q := root_inverse w.tall
  constructor
  · have c := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
      (by norm_num) (w.long_scale hj)
    have l : 15000 ≤ (root n:ℝ) := by exact_mod_cast root_big w.tall
    have t : 1/(4*(root n:ℝ)) ≤ 1/1000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [l])
    linarith only [h,q,c,t]
  intro hs
  have t : 4/s ≤ 1/(4*root n) :=
    (div_le_div_iff₀ w.plus (by positivity)).mpr (by linarith only [hs,p])
  have a : 1/(4*(root n:ℝ))+1/(4*root n) = 1/(2*root n) := by field_simp;ring
  linarith only [a,h,t,q]

end Width

end Diameter250.Initial.Duo
end

/- Improved/BaseProduct.lean -/
/-!
# Composing the initial graph with independent relabellings
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


/-- We allow added diagonal edges when the initial bound is one. -/
structure Base (S : Finset (A n)) (r a : ℝ) where
  μ : Babai.Law (ball S r)
  draw : Draw μ
  pos : 0 ≤ r
  two : 2 ≤ a
  cap : 2*a ≤ n
  P : Finset (Fin n)
  F : Rows n
  J : Rows n
  pins : P.card ≤ 1
  action : Guarded S (20*r) P F J
  deg : Caps J a
  enough : (1-2/log (n:ℝ)^2)*n*a ≤ total F
  simple : 10 ≤ a → Loopless F

def loss (n : ℕ) (a : ℝ) (i : ℕ) :=
  i*(2/log (n:ℝ)^2+1/n)+4*a^i/n

namespace Base
variable (D : Base S r a)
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
    ∃ (P : Finset (Fin n)) (F J : Rows n), P.card ≤ j ∧ Guarded S (18*r) P F J ∧ Caps J (a^j) ∧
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
      have e : col (diagonal n) x = {x} := by ext y;simp [diagonal,eq_comm]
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
      rw [pull_size]
      exact Nat.add_le_add pc D.pins
    · rw [pow_succ]
      exact c.join (D.deg.renamed σ) (by positivity) ap.le
    apply le_trans _ t
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (D.add_loss i) _) (Nat.cast_nonneg _)) (by positivity)

end Base

end Diameter250.Initial.Duo
end

/- Improved/AxisGraph.lean -/
/-!
# A loopless graph at the selected degree
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


structure Axis (S : Finset (A n)) (r a s : ℝ) (j : ℕ) where
  w : Width n a j s
  P : Finset (Fin n)
  F : Rows n
  J : Rows n
  cost : P.card ≤ j
  valid : Guarded S (18*r) P F J
  cap : Caps J (a^j)
  simple : Loopless F
  enough : (1-1/100:ℝ)*n*a^j ≤ total F
  rich : 1000*(root n:ℝ) ≤ s → (1-1/(2*root n:ℝ))*n*a^j ≤ total F

lemma axis_exists (w : Width n a j s) (p : P.card ≤ j) (g : Guarded S (18*r) P F J)
    (c : Caps J (a^j)) (l : Loopless F)
    (u : (1-e)*n*a^j ≤ total F)
    (err : e ≤ 1/100 ∧ (1000*(root n:ℝ) ≤ s → e ≤ 1/(2*root n))) :
    Nonempty (Axis S r a s j) := by
  have lower (d : ℝ) (h : e ≤ d) : (1-d)*n*a^j ≤ total F :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left h _) (Nat.cast_nonneg n)) (pow_nonneg w.base.le _)).trans u
  exact ⟨⟨w,P,F,J,p,g,c,l,lower _ err.1,fun b => lower _ (err.2 b)⟩⟩

lemma Base.axis (D : Base S r a) (w : Width n a j s) : Nonempty (Axis S r a s j) := by
  by_cases eq : j = 1
  · subst j
    have c : 10 ≤ a := by
      have z := w.power_big
      rw [pow_one] at z
      linarith only [z,w.tall.long]
    exact axis_exists w D.pins (D.action.down (by linarith only [D.pos]))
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
  apply axis_exists w p g.without_loops
    (c.down (show cut J ≤ J from fun _ => erase_subset _ _))
    (show Loopless (cut F) from fun _ => notMem_erase _ _) _ (w.both_large j2 e)
  apply le_trans _ (cut_total F)
  have z : (1-(loss n a j + 1/a^j))*n*a^j = (1-loss n a j)*n*a^j - n := by
    field_simp
    ring
  rw [z]
  exact sub_le_sub q le_rfl

end Diameter250.Initial.Duo
end

/- Improved/DirectRows.lean -/
/-!
# Direct separation using a large row
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


lemma large_row (hn : Tall n) (h : b*n ≤ total F) :
    ∃ x, b ≤ ((F x).card:ℝ) := by
  obtain ⟨x,_,q⟩ := exists_max_image univ (fun y => ((F y).card:ℝ))
    (show (univ:Finset (Fin n)).Nonempty from
      ⟨⟨0,by have := hn.size;omega⟩,mem_univ _⟩)
  have c := h.trans (sum_real_upper _ q)
  rw [card_univ,Fintype.card_fin,mul_comm b] at c
  exact ⟨x,le_of_mul_le_mul_left c hn.pos⟩

lemma row_chance (h : Draw μ) (xy : x ≠ y) (hs : 19/10 ≤ s)
    (lo : (9/10:ℝ)*n ≤ s*U.card) (hi : s*V.card ≤ (n:ℝ)) :
    μ.prob (fun g => ¬(g.val x ∈ U ∧ g.val y ∉ V)) ≤ 1-1/(10*s) := by
  have np := h.tall.pos
  have sp : 0 < s := by linarith only [hs]
  have a := μ.split_le (T:=fun g => g.val x ∈ U)
    (P:=fun g => g.val x ∈ U ∧ g.val y ∉ V)
    (Q:=fun g => g.val x ∈ U ∧ g.val y ∈ V)
    (fun g _ hx => by
      by_cases e : g.val y ∈ V
      · exact Or.inr ⟨hx,e⟩
      exact Or.inl ⟨hx,e⟩)
  have t := ((twoMean h x U).1.trans a).trans (add_le_add le_rfl (pairMean h xy U V))
  have u : 9/10 ≤ 1-1/(n:ℝ) := by
    linarith only [(div_le_iff₀ np).mpr (show (1:ℝ) ≤ 1/10*n by linarith only [h.tall.huge])]
  have v : 1+4/(n:ℝ) ≤ 11/10 := by
    linarith only [(div_le_iff₀ np).mpr (show (4:ℝ) ≤ 1/10*n by linarith only [h.tall.huge])]
  have vv : (V.card:ℝ) ≤ 11/20*n := by
    linarith only [hi,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg V.card)]
  have d : (1+4/(n:ℝ)) * ((U.card:ℝ)*V.card) ≤ 121/200 * (n:ℝ) * U.card := by
    linarith only [mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (U.card:ℝ)*V.card),
      mul_le_mul_of_nonneg_left vv (Nat.cast_nonneg U.card)]
  have z : (U.card:ℝ)/n/4 ≤ μ.prob (fun g => g.val x ∈ U ∧ g.val y ∉ V) := by
    have c : ((U.card:ℝ)/n/4)+(1+4/(n:ℝ))/(n:ℝ)^2*(U.card*V.card) ≤
        (1-1/(n:ℝ))/n*U.card := by
      generalize 1+4/(n:ℝ) = A at d ⊢
      generalize 1-1/(n:ℝ) = B' at u ⊢
      field_simp
      linarith only [d,mul_le_mul_of_nonneg_right u
        (by positivity : 0 ≤ (n:ℝ)*U.card),mul_nonneg np.le (Nat.cast_nonneg U.card)]
    linarith only [t,c]
  rw [μ.complement]
  apply sub_le_sub_left _ _
  apply le_trans _ z
  field_simp
  linarith only [lo,np]

end Diameter250.Initial.Duo
end

/- Improved/MaskLength.lean -/
/-!
# Choosing how many rows to intersect
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


variable {R : ℝ}

lemma short_mask (hn : Tall n) (hp : 0 < p) (p2 : p ≤ 1/2)
    (h : 1 ≤ n*p^m) : (m:ℝ) ≤ 4*log (n:ℝ) := by
  have w := log_le_log zero_lt_one h
  rw [log_one,log_mul hn.pos.ne' (pow_pos hp _).ne',log_pow] at w
  have q := log_le_log hp p2
  rw [log_div one_ne_zero (by norm_num),log_one] at q
  linarith only [w,hn.plus,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]

lemma choose_length (hn : Tall n) (hp : 0 < p) (p2 : p ≤ 1/2)
    (hR : 1 ≤ R) (room : R^8 ≤ n) (low : 1 ≤ R*p) :
    ∃ m : ℕ, (m:ℝ) ≤ 4*log (n:ℝ) ∧ R^2 ≤ n*p^m ∧ n*p^m ≤ R^3 := by
  let f := fun m : ℕ => R^2 ≤ n*p^m
  have r2 : f 0 := by
    simpa [f] using (pow_le_pow_right₀ hR (by decide : 2 ≤ 8)).trans room
  let bound := ⌈4*log (n:ℝ)⌉₊
  let m := Nat.findGreatest f bound
  have start : f m := Nat.findGreatest_spec (Nat.zero_le _) r2
  have cap : ∀ i : ℕ, f i → (i:ℝ) ≤ 4*log (n:ℝ) := fun i hi =>
    short_mask hn hp p2 ((one_le_pow₀ hR).trans hi)
  have endo : ¬ f (m+1) := by
    intro hx
    have z : m+1 ≤ bound := Nat.cast_le (α:=ℝ) |>.mp ((cap _ hx).trans (Nat.le_ceil _))
    have : m+1 ≤ m := Nat.le_findGreatest z hx
    omega
  refine ⟨m,cap _ start,start,?_⟩
  have e : n*p^(m+1) < R^2 := not_le.mp endo
  have d := mul_le_mul_of_nonneg_right e.le (zero_le_one.trans hR)
  rw [pow_succ] at d
  linarith only [d,mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ n*p^m)]

lemma ratio_cost (hn : Tall n) (hm : (m:ℝ) ≤ 4*log (n:ℝ))
    (hs : 10000 ≤ s) :
    (1+1/(root n:ℝ))^m ≤ s^root n := by
  have k : (1:ℝ) ≤ root n := by exact_mod_cast (show 1 ≤ root n by have := root_big hn;omega)
  have kp := zero_lt_one.trans_le k
  have sp : 0 < s := by linarith only [hs]
  have ls : 4 ≤ log s := by
    have x := log_le_log (by norm_num : (0:ℝ)<2^8) (show 2^8 ≤ s by linarith only [hs])
    rw [log_pow] at x
    push_cast at x
    linarith only [x,log_two_gt_d9]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow]
  have a : log (1+1/(root n:ℝ)) ≤ 1/root n := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+1/(root n:ℝ))]
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg m)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ls kp.le)
  rw [← mul_div_assoc,div_le_iff₀ kp]
  linarith only [hm,root_sq n]

end Diameter250.Initial.Duo
end

/- Improved/MaskMath.lean -/
/-!
# The accumulated error in a logarithmic number of pair tests
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma mask_sqrt (hn : Tall n) (hm : (m:ℝ) ≤ 4*log (n:ℝ)) :
    (m:ℝ)^2 ≤ n := by
  have h := hn.plus
  have le : (m:ℝ)^2 ≤ log (n:ℝ)^10 := by
    have w : 16 ≤ log (n:ℝ)^8 := le_trans (by linarith only [hn.long] :
      16 ≤ log (n:ℝ)) (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2,
      mul_le_mul_of_nonneg_right w (sq_nonneg (log (n:ℝ)))]
  apply (le.trans hn.spare).trans
  exact Real.rpow_le_self_of_one_le hn.one.le (by norm_num)

lemma minus_pow (ha' : a ≤ 1) (m : ℕ) :
    1-m*a ≤ (1-a)^m := by
  simpa only [mul_neg,← sub_eq_add_neg] using
    one_add_mul_le_pow (show -2 ≤ -a by linarith only [ha']) m

lemma plus_pow (ha : 0 ≤ a) (ha' : a ≤ 1) (small : (m:ℝ)*a ≤ 1/2) :
    (1+a)^m ≤ 1+2*m*a := by
  have b : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have c := pow_le_one₀ (n:=m)
    (mul_nonneg b (show 0 ≤ 1+a by positivity)) (by nlinarith only [sq_nonneg a])
  rw [mul_pow] at c
  have p : 0 < 1-m*a := by linarith only [small]
  have t := (mul_le_mul_of_nonneg_right (minus_pow ha' m) (by positivity)).trans c
  apply le_of_mul_le_mul_left _ p
  linarith only [t,mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ (m:ℝ)*a)]

lemma pair_power (hn : Tall n) (hm : (m:ℝ) ≤ 4*log (n:ℝ)) :
    (1+4/(n:ℝ))^m ≤ 1+8*m/n ∧ 1+8*(m:ℝ)/n ≤ 2 := by
  have np := hn.pos
  have a : (m:ℝ)*8 ≤ n := by
    by_cases z : (m:ℝ) ≤ 8
    · linarith only [z,hn.huge]
    linarith only [mask_sqrt hn hm,mul_le_mul_of_nonneg_right (not_le.mp z).le
      (Nat.cast_nonneg m)]
  have u : 4/(n:ℝ) ≤ 1 := (div_le_one np).mpr (by linarith only [hn.huge])
  have v : m*(4/(n:ℝ)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ np];linarith only [a]
  exact ⟨(plus_pow (by positivity) u v).trans_eq (by ring),
    by linarith only [(div_le_one np).mpr (show 8*(m:ℝ) ≤ n by linarith only [a])]⟩

lemma single_power (hn : Tall n) (hm : (m:ℝ) ≤ 4*log (n:ℝ)) :
    1-(m:ℝ)/n ≤ (1-1/(n:ℝ))^m ∧ (1+1/(n:ℝ))^m ≤ 2 := by
  have np := hn.pos
  have u := minus_pow ((div_le_one np).mpr hn.one.le) m
  have a := pair_power hn hm
  rw [← mul_div_assoc,mul_one] at u
  exact ⟨u,(pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) np.le)) m).trans
      (a.1.trans a.2)⟩

end Diameter250.Initial.Duo
end

/- Improved/Mask.lean -/
/-!
# An intersection of independent relabellings of one row
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def mask (U : Finset (Fin n)) (v : Fin m → A n) :=
  univ.filter fun x => ∀ i, (v i).val x ∈ U

@[simp] lemma in_mask {v : Fin m → A n} :
    x ∈ mask U v ↔ ∀ i, (v i).val x ∈ U := by simp [mask]

lemma Guard.masked (h : Guard S t P U V) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {v : Fin m → A n} (hv : v ∈ pool (ball S r) m) (a : s+2*r ≤ t) :
    Guard S s (collect P v) (mask U v) (mask V v) := by
  refine ⟨fun _ hx => in_mask.mpr fun i => h.sub (in_mask.mp hx i),?_⟩
  intro g hg x hx
  apply in_mask.mpr
  intro i
  have u : pull (v i) P ⊆ collect P v :=
    subset_biUnion_of_mem (fun i => pull (v i) P) (mem_univ i)
  exact in_pull.mp ((h.move hr hs (pool_mem.mp hv i) a).act
    (hg.mono le_rfl u) (in_pull.mpr (in_mask.mp hx i)))

def density (U : Finset (Fin n)) := (U.card:ℝ)/n

lemma dense_nn (U : Finset (Fin n)) : 0 ≤ density U := by unfold density;positivity

lemma mask_one (h : Draw μ) (hm : (m:ℝ) ≤ 4*log (n:ℝ)) (U : Finset (Fin n))
    (x : Fin n) :
    (1-(m:ℝ)/n)*density U^m ≤ (μ.iid m).prob (fun v => x ∈ mask U v) ∧
    (μ.iid m).prob (fun v => x ∈ mask U v) ≤ 2*density U^m := by
  have np := h.tall.pos
  have q := single_power h.tall hm
  simp only [in_mask]
  rw [μ.iid_prob (fun _ g => g.val x ∈ U),prod_const,card_univ,Fintype.card_fin]
  have c := twoMean h x U
  have u : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one np).mpr h.tall.one.le)
  unfold density
  constructor
  · apply (mul_le_mul_of_nonneg_right q.1 (by positivity)).trans
    rw [← mul_pow,← mul_div_assoc,mul_div_right_comm]
    exact pow_le_pow_left₀ (by positivity) c.1 _
  apply (pow_le_pow_left₀ (μ.prob_nonneg _) c.2 _).trans
  rw [div_mul_eq_mul_div, mul_div_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right q.2 (by positivity)

lemma mask_two (h : Draw μ) (xy : x ≠ y) (U V : Finset (Fin n)) (m : ℕ) :
    (μ.iid m).prob (fun v => x ∈ mask U v ∧ y ∈ mask V v) ≤
      (1+4/(n:ℝ))^m*density U^m*density V^m := by
  have e : (fun v : Fin m → A n => x ∈ mask U v ∧ y ∈ mask V v) =
      fun v => ∀ i, (v i).val x ∈ U ∧ (v i).val y ∈ V := by
    funext v
    simp only [in_mask,forall_and]
  rw [e,μ.iid_prob (fun _ g => g.val x ∈ U ∧ g.val y ∈ V),prod_const,card_univ,
    Fintype.card_fin]
  refine (pow_le_pow_left₀ (μ.prob_nonneg _) (pairMean h xy U V) m).trans_eq ?_
  unfold density
  rw [← mul_pow,← mul_pow]
  congr 1
  ring

end Diameter250.Initial.Duo
end

/- Improved/MaskVariance.lean -/
/-!
# Avoiding a prescribed set with independent row masks
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma mask_moments (h : Draw μ) (hm : (m:ℝ) ≤ 4*log (n:ℝ))
    (U Y : Finset (Fin n)) :
    let z := (Y.card:ℝ) * density U^m
    let ν := μ.iid m
    let f := fun v : Fin m → A n => ((Y ∩ mask U v).card:ℝ)
    (1-(m:ℝ)/n)*z ≤ ν.mean f ∧ ν.mean f ≤ 2*z ∧
    ν.mean (fun v => f v ^ 2) ≤ ν.mean f + (1+8*(m:ℝ)/n)*z^2 := by
  have e (v : Fin m → A n) : Y ∩ mask U v = Y.filter fun x => x ∈ mask U v := by ext;simp
  have d := dense_nn U
  dsimp only
  simp_rw [e]
  constructor
  · rw [(μ.iid m).mean_count _ (fun x v => x ∈ mask U v),mul_left_comm]
    exact sum_real_lower _ fun x _ => (mask_one h hm U x).1
  constructor
  · rw [(μ.iid m).mean_count _ (fun x v => x ∈ mask U v),mul_left_comm 2]
    exact sum_real_upper _ fun x _ => (mask_one h hm U x).2
  rw [mul_pow, mul_left_comm _ ((Y.card:ℝ)^2)]
  apply (μ.iid m).second_count _ (fun x v => x ∈ mask U v) (by positivity)
  intro x _ y _ xy
  exact (mask_two h xy U U m).trans (by
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (pair_power h.tall hm).1 (sq_nonneg _))

lemma mask_variance (h : Draw μ) (hm : (m:ℝ) ≤ 4*log (n:ℝ))
    (u : (m:ℝ)*((Y.card:ℝ)*density U^m) ≤ n) :
    let z := (Y.card:ℝ) * density U^m
    (μ.iid m).mean (fun v => (((Y ∩ mask U v).card:ℝ) - z)^2) ≤ 12*z := by
  let z := (Y.card:ℝ) * density U^m
  let f := fun v : Fin m → A n => ((Y ∩ mask U v).card:ℝ)
  have np := h.tall.pos
  have d := dense_nn U
  have zn : 0 ≤ z := by unfold z;positivity
  have e (v : Fin m → A n) : (f v-z)^2 = f v^2-(2*z)*f v+z^2 := by ring
  have t : (m:ℝ)*z^2/n ≤ z := by
    rw [div_le_iff₀ np]
    change m*z ≤ (n:ℝ) at u
    linarith only [mul_le_mul_of_nonneg_left u zn]
  obtain ⟨lo,hi,two⟩ := mask_moments h hm U Y
  change (1-(m:ℝ)/n)*z ≤ (μ.iid m).mean f at lo
  change (μ.iid m).mean f ≤ 2*z at hi
  change (μ.iid m).mean (fun v => f v^2) ≤ (μ.iid m).mean f + (1+8*(m:ℝ)/n)*z^2 at two
  change (μ.iid m).mean (fun v => (f v-z)^2) ≤ 12*z
  simp_rw [e]
  rw [(μ.iid m).mean_add,(μ.iid m).mean_sub,(μ.iid m).scale,(μ.iid m).const]
  have l := mul_le_mul_of_nonneg_left lo zn
  simp only [div_eq_mul_inv] at two t l
  linarith only [l,hi,two,t]

lemma mask_miss (h : Draw μ) (hm : (m:ℝ) ≤ 4*log (n:ℝ))
    (u : (m:ℝ)*((Y.card:ℝ)*density U^m) ≤ n) (lo : 0 < (Y.card:ℝ)*density U^m) :
    (μ.iid m).prob (fun v => ¬ (Y ∩ mask U v).Nonempty) ≤ 12/((Y.card:ℝ)*density U^m) := by
  let z := (Y.card:ℝ)*density U^m
  change 0 < z at lo
  have a : z^2 * (μ.iid m).prob (fun v => ¬ (Y ∩ mask U v).Nonempty) ≤ 12*z := by
    apply le_trans _ (mask_variance h hm u)
    apply (μ.iid m).markov (fun _ _ => sq_nonneg _)
    intro v _ e
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero,zero_sub,neg_sq]
  rw [le_div_iff₀ lo]
  apply le_of_mul_le_mul_left _ lo
  linarith only [a]

end Diameter250.Initial.Duo
end

/- Improved/Screen.lean -/
/-!
# Choosing a row mask of controlled size
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


variable {R : ℝ}

structure Screen (n : ℕ) (s R : ℝ) (U V : Finset (Fin n)) (m : ℕ) : Prop where
  tall : Tall n
  wide : 10000 ≤ s
  pow : R = s^root n
  room : R^8 ≤ n
  short : (m:ℝ) ≤ 4*log (n:ℝ)
  least : R^2 ≤ n*density U^m
  most : n*density U^m ≤ R^3
  price : n*density V^m ≤ R^4

lemma trial_large (hn : Tall n) (hs : 10000 ≤ s) : 100*s ≤ s^root n := by
  have sh : 1 ≤ s := by linarith only [hs]
  exact le_trans (show 100*s ≤ s^2 by
    linarith only [mul_le_mul_of_nonneg_right hs (zero_le_one.trans sh),sh])
    (pow_le_pow_right₀ sh (by have := root_big hn;omega))

lemma screen_length (hn : Tall n) (hs : 10000 ≤ s) (room : (s^root n)^8 ≤ n)
    (lo : 1 ≤ 2*s*density U) (hi : density U ≤ 1/2)
    (ratio : density V ≤ (1+1/(root n:ℝ))*density U) :
    ∃ m, Screen n s (s^root n) U V m := by
  have sp : 0 < s := by linarith only [hs]
  have up : 0 < density U := pos_of_mul_pos_right (zero_lt_one.trans_le lo) (by positivity)
  have big := trial_large hn hs
  have low : 1 ≤ s^root n*density U := lo.trans
    (mul_le_mul_of_nonneg_right (by linarith only [big,sp]) up.le)
  obtain ⟨m,a,b,c⟩ := choose_length hn up hi (by linarith only [big,hs]) room low
  refine ⟨m,hn,hs,rfl,room,a,b,c,?_⟩
  have l := pow_le_pow_left₀ (dense_nn V) ratio m
  rw [mul_pow] at l
  apply (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  exact (mul_le_mul (ratio_cost hn a hs) c (by positivity) (by positivity)).trans_eq (by ring)

namespace Screen
variable (h : Screen n s R U V m)
include h
lemma big : 100*s ≤ R := (trial_large h.tall h.wide).trans_eq h.pow.symm
lemma one : 1 ≤ R := by linarith only [h.big,h.wide]
lemma positive : 0 < R := zero_lt_one.trans_le h.one
lemma max_hits (Y : Finset (Fin n)) : (m:ℝ)*((Y.card:ℝ)*density U^m) ≤ n := by
  have v := dense_nn U
  have d : (Y.card:ℝ)*density U^m ≤ R^3 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (show Y.card ≤ n by simpa using Finset.card_le_univ Y)) (by positivity)).trans h.most
  have s := (pow_le_pow_right₀ h.one (by decide : 3*2 ≤ 8)).trans h.room
  rw [pow_mul] at s
  have b := pow_le_pow_left₀ (by positivity) d 2
  have a := mask_sqrt h.tall h.short
  linarith only [a,b,s,sq_nonneg ((m:ℝ)-(Y.card:ℝ)*density U^m)]

lemma min_hits (hy : (n:ℝ) ≤ 4*s*Y.card) :
    12*R ≤ (Y.card:ℝ)*density U^m := by
  have p : 4*s > 0 := by linarith only [h.wide]
  apply le_of_mul_le_mul_left _ p
  have t := dense_nn U
  linarith only [h.least,mul_le_mul_of_nonneg_right hy
    (pow_nonneg t m),mul_le_mul_of_nonneg_right h.big h.positive.le,
    mul_pos p h.positive]

lemma miss (d : Draw μ) (hy : (n:ℝ) ≤ 4*s*Y.card) :
    (μ.iid m).prob (fun v => ¬ (Y ∩ mask U v).Nonempty) ≤ 1/R := by
  have c := h.min_hits hy
  have p := h.positive
  have z := lt_of_lt_of_le (by positivity) c
  exact (mask_miss d h.short (h.max_hits Y) z).trans
    ((div_le_div_iff₀ z p).mpr (by rw [one_mul];exact c))
end Screen

end Diameter250.Initial.Duo
end

/- Improved/ScreenLoss.lean -/
/-!
# A surviving alternative is unlikely inside the row mask
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


variable {R : ℝ}

def lucky (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) (R : ℝ)
    (U V : Finset (Fin n)) (v : Fin m → A n) :=
  ∀ x ∈ trusted S r P (n/R^8), x ∈ mask U v →
    ∀ y ∈ alternatives S r P x, y ∉ mask V v

namespace Screen
variable (h : Screen n s R U V m)
include h

lemma pair_charge :
    (n:ℝ) * ((n/R^8) * (2*density U^m*density V^m)) ≤ 2/R := by
  have p := h.positive
  have d := dense_nn V
  have t := mul_le_mul h.most h.price
    (by positivity) (by positivity)
  rw [show (n:ℝ) * ((n/R^8)*(2*density U^m*density V^m)) =
      2*((n*density U^m)*(n*density V^m))/R^8 by ring]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq (by field_simp)

lemma unlikely (d : Draw μ) (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :
    (μ.iid m).prob (fun v => ¬ lucky S r P R U V v) ≤ 2/R := by
  let W := trusted S r P (n/R^8)
  let bad := fun x (v : Fin m → A n) =>
    ∃ y ∈ alternatives S r P x, x ∈ mask U v ∧ y ∈ mask V v
  let a := 2*density U^m*density V^m
  have p := h.positive
  have d1 := dense_nn U
  have d2 := dense_nn V
  have nn : 0 ≤ a := by unfold a;positivity
  have w : (W.card:ℝ) ≤ n := Nat.cast_le.mpr
    (show W.card ≤ n by simpa using Finset.card_le_univ W)
  apply le_trans _ h.pair_charge
  apply le_trans _ (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ n/R^8*a))
  apply (μ.iid m).union_bound W bad
  · intro v _ f
    unfold lucky at f
    push Not at f
    obtain ⟨x,hx,hit,y,hy,pass⟩ := f
    exact ⟨x,hx,y,hy,hit,pass⟩
  intro x hx
  apply le_trans _ (mul_le_mul_of_nonneg_right (in_trust.mp hx) nn)
  apply (μ.iid m).union_bound _ (fun y v => x ∈ mask U v ∧ y ∈ mask V v) (fun _ _ q => q)
  intro y hy
  apply (mask_two d (in_alt.mp hy).1.symm U V m).trans
  have c := pair_power h.tall h.short
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (c.1.trans c.2) (by positivity)) (by positivity)

lemma quick : 1/R + 2/R ≤ (1/2:ℝ)^root n := by
  have p := h.positive
  have k := h.wide
  have a : (3:ℝ) ≤ 3^root n :=
    le_self_pow₀ (by norm_num) (by have := root_big h.tall;omega)
  have c : 3*2^root n ≤ R := by
    apply (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 2^root n)).trans
    rw [← mul_pow,h.pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [k]) _
  rw [← add_div,div_pow,one_pow,div_le_div_iff₀ p (by positivity)]
  norm_num
  exact c

lemma success (d : Draw μ) (hy : (n:ℝ) ≤ 4*s*Y.card)
    (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :
    (μ.iid m).prob (fun v =>
      ¬ ((Y ∩ mask U v).Nonempty ∧ lucky S r P R U V v)) ≤ (1/2:ℝ)^root n := by
  apply le_trans _ h.quick
  apply le_trans _ (add_le_add (h.miss d hy) (h.unlikely d S r P))
  exact (μ.iid m).split_le fun _ _ q => not_and_or.mp q

end Screen

end Diameter250.Initial.Duo
end
