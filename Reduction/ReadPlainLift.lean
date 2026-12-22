import Reduction.ReadPlain
import Reduction.ReadOrder

/-! Section 5. Lift directly from the restricted marking to a ball of
permutations. An ambient word need only agree on the embedded orbit. -/

noncomputable section
open Real Finset Equiv Equiv.Perm Vtlean.NonVN
namespace Babai.Alt.Reading.Plain
open Classical

variable {n m b : ℕ} {r s A₀ B R : ℝ} {S : Finset (Perms n)}
  {T : Finset (Perms m)} {e : Tuples n m}

/-- A generator leaving a small set while fixing the pins. -/
def Crosses (T : Finset (Perm (Fin m))) (b : ℕ) : Prop :=
  ∀ P : Finset (Fin m), P.card < b → ∀ Q ⊆ univ \ P, Q.Nonempty →
    2*Q.card ≤ m → ∃ p ∈ T, (∀ i ∈ P, p i = i) ∧ ∃ x ∈ Q, p x ∉ Q

private theorem cross_move (cross : Crosses T b)
    {P : Finset (Fin m)} (pc : P.card < b) {x y : Fin m} (hx : x ∉ P) (hy : y ∉ P) :
    ∃ p ∈ Subgroup.closure (T : Set (Perm (Fin m))), (∀ i ∈ P, p i = i) ∧ p x = y := by
  let H := Subgroup.closure (T : Set (Perm (Fin m)))
  let O (x : Fin m) := univ.filter fun z => ∃ p ∈ H, (∀ i ∈ P, p i = i) ∧ p x = z
  have big (z : Fin m) (hz : z ∉ P) : m < 2*(O z).card := by
    have live : O z ⊆ univ \ P := by
      intro i hi
      obtain ⟨p,_,fix,rfl⟩ := (mem_filter.mp hi).2
      refine mem_sdiff.mpr ⟨mem_univ _,fun he => hz ?_⟩
      exact p.injective (fix _ he) ▸ he
    by_contra! sm
    have ne : (O z).Nonempty :=
      ⟨z,mem_filter.mpr ⟨mem_univ _,1,H.one_mem,fun _ _ => rfl,rfl⟩⟩
    obtain ⟨a,ha,fa,i,hi,off⟩ := cross P pc _ live ne sm
    obtain ⟨p,hp,fp,rfl⟩ := (mem_filter.mp hi).2
    exact off (mem_filter.mpr ⟨mem_univ _,a*p,H.mul_mem (Subgroup.subset_closure ha) hp,
      fun i h => (congrArg a (fp i h)).trans (fa i h),rfl⟩)
  have bx := big x hx
  have by' := big y hy
  have c := card_le_univ (O x ∪ O y)
  rw [Fintype.card_fin] at c
  have u := card_union_add_card_inter (O x) (O y)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (O x ∩ O y).card by omega)
  obtain ⟨h,h'⟩ := mem_inter.mp hz
  obtain ⟨g,hg,fg,xg⟩ := (mem_filter.mp h).2
  obtain ⟨v,hv,fv,yv⟩ := (mem_filter.mp h').2
  exact ⟨v⁻¹*g,H.mul_mem (H.inv_mem hv) hg,
    fun i hi => v.symm_apply_eq.mpr ((fg i hi).trans (fv i hi).symm),
    v.symm_apply_eq.mpr (xg.trans yv.symm)⟩

theorem transitive_of_cross (T : Finset (Perm (Fin m)))
    (cross : ∀ P : Finset (Fin m), P.card < b → ∀ Q ⊆ univ \ P, Q.Nonempty →
      2*Q.card ≤ m → ∃ p ∈ T, (∀ i ∈ P, p i = i) ∧ ∃ x ∈ Q, p x ∉ Q) :
    ∀ x y : Fin b ↪ Fin m, ∃ p ∈ Subgroup.closure (T : Set (Perm (Fin m))),
      ∀ i, p (x i) = y i := by
  intro x y
  let H := Subgroup.closure (T : Set (Perm (Fin m)))
  suffices ∀ D : Finset (Fin b), ∃ p ∈ H, ∀ i ∈ D, p (x i) = y i by
    obtain ⟨p,hp,good⟩ := this univ
    exact ⟨p,hp,fun i => good i (mem_univ _)⟩
  intro D
  induction D using Finset.induction_on with
  | empty => exact ⟨1,H.one_mem,by simp⟩
  | @insert i D hi ih =>
    obtain ⟨p,hp,h⟩ := ih
    have pc : (D.map y).card < b := by
      have c := card_le_univ (insert i D)
      rw [Fintype.card_fin, card_insert_of_notMem hi] at c
      rw [card_map]
      exact c
    have hx : p (x i) ∉ D.map y := by
      intro h'
      obtain ⟨j,hj,w⟩ := mem_map.mp h'
      exact hi (x.injective (p.injective ((h _ hj).trans w)) ▸ hj)
    obtain ⟨u,hu,fix,hit⟩ := cross_move (b:=b) (T:=T) cross pc hx
      (show y i ∉ D.map y by rwa [mem_map'])
    refine ⟨u*p,H.mul_mem hu hp,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact hit
    exact (congrArg u (h j h')).trans (fix _ (mem_map_of_mem _ h'))

/-- The prime-power prescription for the original degree fits in the
opening law of the smaller orbit. -/
theorem orbit_capacity (hn : 1 ≤ n) (hL : 100 ≤ log (n:ℝ))
    (low : 44 / 100 * log (n:ℝ) ≤ log (m:ℝ)) :
    ⌈25 * log (n:ℝ)^2 / log (log (n:ℝ))⌉₊ ≤ start m := by
  unfold start
  apply Nat.ceil_mono
  have hll : 1 ≤ log (log (n:ℝ)) := log_three.trans
    (Real.log_le_log (by norm_num) (by linarith only [hL]))
  have p := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n)
  have h : 5 * log (n:ℝ) ≤ log (m:ℝ)^2 := by
    have q := pow_le_pow_left₀ (show 0 ≤ 44 / 100 * log (n:ℝ) by linarith) low 2
    linarith only [q,hL,mul_le_mul_of_nonneg_right hL p]
  calc
    _ ≤ 25 * log (n:ℝ)^2 := div_le_self (by positivity) hll
    _ = (5 * log (n:ℝ))^2 := by ring
    _ ≤ (log (m:ℝ)^2)^2 := pow_le_pow_left₀ (by linarith only [hL]) h 2
    _ = _ := by ring

/-- The induction hypothesis on arbitrary permutation markings, at radius one.
The b-transitivity hypothesis uses precisely the generated group. -/
def OrbitResult (m b : ℕ) (A₀ B : ℝ) : Prop :=
  ∀ T : Finset (Perm (Fin m)), b ≤ m →
    (∀ x y : Tuples m b, ∃ p ∈ Subgroup.closure (T : Set (Perm (Fin m))),
      ∀ i, p (x i) = y i) →
    A₀ * log (m:ℝ)^2 ≤ volume T 1 →
    start m + 2 ≤ m ∧
    ∃ μ : Law (ball T ((m:ℝ)^B)), μ.Mixes (Tuples m (start m)) (precision m (start m))

/-- The pre- and post-processing costs around the one call on the orbit. -/
theorem lift_budget {a d c : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hc : 0 ≤ c) (small : c ≤ n)
    (high : log (m:ℝ) ≤ 51 / 100 * log (n:ℝ))
    (price : r ≤ (n:ℝ)^a * R) (hb : 0 ≤ B)
    (room : a+d+1+51/100*B ≤ B) :
    (n:ℝ)^d * ((m:ℝ)^B * (c*r)) ≤ (n:ℝ)^B * R := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have q : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have shrink : (m:ℝ)^B ≤ (n:ℝ)^(51/100*B) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_rpow q,Real.log_rpow p]
    linarith only [mul_le_mul_of_nonneg_left high hb]
  calc
    _ ≤ (n:ℝ)^d * ((n:ℝ)^(51/100*B) * ((n:ℝ) * ((n:ℝ)^a * R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul shrink
        (mul_le_mul small price hr (by positivity)) (mul_nonneg hc hr) (by positivity))
        (by positivity)
    _ = (n:ℝ)^(a+d+1+51/100*B) * R := by
      rw [Real.rpow_add p,Real.rpow_add p,Real.rpow_add p,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) room) hR

/-- The cost of one restricted generator is charged in the ambient marking. -/
def LiftsAt (S : Finset (Perms n)) (r : ℝ) (e : Tuples n m)
    (T : Finset (Perms m)) : Prop :=
  ∀ t ∈ T, ∃ w ∈ ball S (4*r), ∀ i, w (e i) = e (t i)

/-- Lifting a word and its inverse letters does not require a choice of a
homomorphic section. The agreement on the orbit composes letter by letter. -/
theorem lift_mixed_word (short : LiftsAt S r e T) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {t : Perms m} (ht : t ∈ ball T s) :
    ∃ w ∈ ball S (s*(4*r)), ∀ i, w (e i) = e (t i) := by
  obtain ⟨l,hl,c,rfl⟩ := (mem_ball_iff hs).mp ht
  suffices ∃ w ∈ ball S (l.length*(4*r)), ∀ i, w (e i) = e (l.prod i) by
    obtain ⟨w,hw,f⟩ := this
    exact ⟨w,ball_mono (mul_le_mul_of_nonneg_right c (by positivity)) hw,f⟩
  clear c ht
  induction l with
  | nil => exact ⟨1,one_ball _ _,fun _ => rfl⟩
  | cons a l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨w,hw,f⟩ := ih hl.2
    have letter : ∃ v ∈ ball S (4*r), ∀ i, v (e i) = e (a i) := by
      rcases hl.1 with h|h
      · exact short _ h
      obtain ⟨u,hu,b⟩ := short _ h
      refine ⟨u⁻¹,mem_ball_inv hu,fun i => ?_⟩
      apply u.symm_apply_eq.mpr
      rw [b]
      exact (congrArg e (a.symm_apply_apply i)).symm
    obtain ⟨v,hv,b⟩ := letter
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,List.prod_cons]
    exact ⟨v*w,mem_ball_mul (by positivity) (by positivity) hv hw,
      fun i => (congrArg v (f i)).trans (b _)⟩

/-- Every exponent killing the ambient lift also kills the restriction. -/
theorem lift_mixed_order (short : LiftsAt S r e T) (hr : 0 ≤ r) (hs : 0 ≤ s)
    {t : Perms m} (ht : t ∈ ball T s) :
    ∃ w ∈ ball S (s*(4*r)), orderOf t ∣ orderOf w := by
  obtain ⟨w,hw,f⟩ := lift_mixed_word short hr hs ht
  have pow (j : ℕ) (i : Fin m) : (w^j) (e i) = e ((t^j) i) := by
    induction j generalizing i with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ j ih => rw [pow_succ',pow_succ',Perm.mul_apply,ih,f,Perm.mul_apply]
  refine ⟨w,hw,orderOf_dvd_of_pow_eq_one ?_⟩
  apply Equiv.ext
  intro i
  apply e.injective
  rw [← pow,pow_orderOf_eq_one]
  rfl

/-- The smaller orbit supplies the cycle prescription for the original n.
There is just one recursive call, with the same volume coefficient A₀. -/
theorem lift_orbit (hn : 1 ≤ n) (hL : 100 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (hb : 1 ≤ b) (space : b ≤ m)
    (low : 44 / 100 * log (n:ℝ) ≤ log (m:ℝ))
    (high : log (m:ℝ) ≤ 51 / 100 * log (n:ℝ))
    (size : A₀ * log (m:ℝ)^2 ≤ volume T 1)
    (short : LiftsAt S r e T) (cross : Crosses T b)
    (ih : ∀ l < n, OrbitResult l b A₀ B) :
    ∃ w ∈ ball S ((m:ℝ)^B * (4*r)), n^2 < orderOf w := by
  have hm := hb.trans space
  have lt : m < n := by
    have p : 0 < (m:ℝ) := by positivity
    have q : 0 < (n:ℝ) := by positivity
    exact Nat.cast_lt (α:=ℝ) |>.mp ((Real.log_lt_log_iff p q).mp (by linarith only [high,hL]))
  have lev : Level T ((m:ℝ)^B) (start m) :=
    ih m lt T space (transitive_of_cross T cross) size
  obtain ⟨t,ht,order⟩ := order_from_transport (S:=T) (r:=(m:ℝ)^B) hn hL
    (orbit_capacity hn hL low) (by have := lev.1; omega)
    (fun _ hj le => (lev.restrict le).transport hj)
  obtain ⟨w,hw,dvd⟩ := lift_mixed_order short hr (by positivity) ht
  exact ⟨w,hw,order.trans_le (Nat.le_of_dvd (orderOf_pos _) dvd)⟩

#print axioms lift_orbit

end Babai.Alt.Reading.Plain
end
