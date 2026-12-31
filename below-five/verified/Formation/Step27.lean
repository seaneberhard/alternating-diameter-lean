import Formation.Step26
import Reduction.Sections

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/OrbitBlocks.lean -/
/-!
Building the two prescriptions in the cycle exchange (paper.tex lines 494–511,
519–523) from an invariant free set and representatives of disjoint m-cycles.
-/

namespace Six.OrbitBlocks

open Equiv Six.OrbitInject Six.OrbitAppend

variable {α : Type} [Fintype α] {p : Perm α} {m s b t h : ℕ}

/-- The number of cycles, including singletons. -/
noncomputable def cycles (p : Perm α) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid p))

/-- One representative from every cycle, including fixed letters. -/
private theorem reps (p : Perm α) :
    ∃ r : Fin (cycles p) → α, ∀ a, ∃ i, p.SameCycle (r i) a := by
  classical
  let Q := Quotient (Perm.SameCycle.setoid p)
  let : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (cycles p) := Fintype.equivFinOfCardEq (by
    unfold cycles
    exact Nat.card_eq_fintype_card.symm)
  refine ⟨fun i => (e.symm i).out, fun a => ?_⟩
  let q : Q := Quotient.mk (Perm.SameCycle.setoid p) a
  refine ⟨e q, ?_⟩
  change p.SameCycle (e.symm (e q)).out a
  rw [e.symm_apply_apply]
  exact Quotient.exact (Quotient.out_eq q)

omit [Fintype α] in
private def selected (a : Fin s → α)
    (ha : ∀ i, Function.minimalPeriod p (a i) = m)
    (hd : ∀ i j, p.SameCycle (a i) (a j) → i = j) : Fin s × Fin m ↪ α where
  toFun ij := (p ^ ij.2.val) (a ij.1)
  inj' := by
    rintro ⟨i, k⟩ ⟨j, l⟩ he
    change (p ^ k.val) (a i) = (p ^ l.val) (a j) at he
    have hij : i = j := by
      apply hd
      rw [← Perm.sameCycle_pow_left (n := k.val), he, Perm.sameCycle_pow_left]
    subst j
    have hk : k.val < Function.minimalPeriod p (a i) := by rw [ha]; exact k.isLt
    have hl : l.val < Function.minimalPeriod p (a i) := by rw [ha]; exact l.isLt
    have hkl := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk hl).mp he
    rw [Fin.ext hkl]

private theorem mem_selected [NeZero m] (a : Fin s → α)
    (ha : ∀ i, Function.minimalPeriod p (a i) = m)
    (hd : ∀ i j, p.SameCycle (a i) (a j) → i = j) (x : α) :
    x ∈ Finset.univ.map (selected a ha hd) ↔ ∃ i, p.SameCycle (a i) x := by
  constructor
  · intro hx
    obtain ⟨⟨i, k⟩, _, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨i, Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl _ _)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨k, rfl⟩ := hi.exists_nat_pow_eq
    refine Finset.mem_map.mpr ⟨(i, ⟨k % m, Nat.mod_lt k (NeZero.pos _)⟩), Finset.mem_univ _, ?_⟩
    change (p ^ (k % m)) (a i) = (p ^ k) (a i)
    rw [← ha i]
    exact Function.iterate_mod_minimalPeriod_eq

private theorem free_reps (D : Finset α) (hp : ∀ x, p x ∈ D ↔ x ∈ D) :
    ∃ r : Fin (cycles (p.subtypePerm hp)) → α, ∃ len : Fin (cycles (p.subtypePerm hp)) → ℕ,
      (∀ i, 0 < len i ∧ len i ≤ D.card) ∧
      (∀ i, (p ^ len i) (r i) = r i) ∧
      ∀ x ∈ D, ∃ i, ∃ k : ℕ, (p ^ k) (r i) = x := by
  let q : Perm D := p.subtypePerm hp
  obtain ⟨r, hr⟩ := reps q
  refine ⟨fun i => (r i).val, fun i => Function.minimalPeriod q (r i), ?_, ?_, ?_⟩
  · intro i
    have hx : r i ∈ Function.periodicPts q := by
      rw [Function.injective_iff_periodicPts_eq_univ.mp q.injective]
      trivial
    exact ⟨Function.minimalPeriod_pos_of_mem_periodicPts hx,
      Function.minimalPeriod_le_card.trans (Fintype.card_coe D).le⟩
  · intro i
    have he : Function.Semiconj (fun d : D => d.val) q p := fun _ => rfl
    have hf : (q ^ Function.minimalPeriod q (r i)) (r i) = r i :=
      Function.isPeriodicPt_minimalPeriod q (r i)
    exact (he.iterate_right _ (r i)).symm.trans (congrArg Subtype.val hf)
  · intro x hx
    obtain ⟨i, hi⟩ := hr ⟨x, hx⟩
    exact ⟨i, (Perm.sameCycle_subtypePerm.mp hi).exists_nat_pow_eq⟩

/-- The underlying domain has t + sm letters, and the free block has
(b+s)m letters. Both smaller domains and their permutations are constructed
here. The selected m-cycles are allowed to meet the free block. -/
theorem exists_exchange [NeZero m] (hα : Fintype.card α = t + s * m)
    (D : Finset α) (hp : ∀ x, p x ∈ D ↔ x ∈ D)
    (hD : D.card = h) (hh : h = (b + s) * m)
    (a : Fin s → α) (ha : ∀ i, Function.minimalPeriod p (a i) = m)
    (hd : ∀ i j, p.SameCycle (a i) (a j) → i = j) :
    Nonempty (Exchange p m s b (cycles (p.subtypePerm hp)) t h) := by
  classical
  let B := Finset.univ.map (selected a ha hd)
  have hB : B.card = s * m := by simp [B]
  have hBc : ∀ x, p x ∈ Bᶜ ↔ x ∈ Bᶜ := by
    intro x
    simp only [Finset.mem_compl, B, mem_selected, Perm.sameCycle_apply_right]
  have hDc : ∀ x, p x ∈ Dᶜ ↔ x ∈ Dᶜ := by simp only [Finset.mem_compl, hp, implies_true]
  obtain ⟨r, len, hlen, hret, hcover⟩ := free_reps D hp
  refine ⟨{
    rare := ⟨↥(Bᶜ), inferInstance, p.subtypePerm hBc⟩
    dense := ⟨↥(Dᶜ), inferInstance, p.subtypePerm hDc⟩
    rareSize := ?_
    denseSize := ?_
    keep := ⟨Subtype.val, Subtype.val_injective⟩
    keepEq := fun _ => rfl
    small := a
    smallCover := ?_
    smallPeriod := ha
    retain := ⟨Subtype.val, Subtype.val_injective⟩
    retainEq := fun _ => rfl
    free := r
    freeCover := ?_
    len := len
    lenBounds := by rw [← hD]; exact hlen
    freeReturn := hret
  }⟩
  · change Fintype.card ↥(Bᶜ) = t
    rw [Fintype.card_coe, Finset.card_compl, hα, hB, Nat.add_sub_cancel]
  · change Fintype.card ↥(Dᶜ) + b * m = t
    have hle := D.card_le_univ
    rw [Fintype.card_coe, Finset.card_compl]
    rw [Nat.add_mul] at hh
    omega
  · intro x
    by_cases hx : x ∈ B
    · obtain ⟨i, hi⟩ := (mem_selected a ha hd x).mp hx
      exact .inr ⟨i, hi.exists_nat_pow_eq⟩
    · exact .inl ⟨⟨x, Finset.mem_compl.mpr hx⟩, rfl⟩
  · intro x
    by_cases hx : x ∈ D
    · exact .inr (hcover x hx)
    · exact .inl ⟨⟨x, Finset.mem_compl.mpr hx⟩, rfl⟩

/-- Each cycle gives at most d cycles in a positive dth power. Use the
residue of a position modulo d to specify its new cycle. -/
theorem cycles_pow_le (p : Perm α) (d : ℕ) (hd : 0 < d) :
    cycles (p ^ d) ≤ d * cycles p := by
  obtain ⟨r, hr⟩ := reps p
  let S := Perm.SameCycle.setoid (p ^ d)
  let f : Fin d × Fin (cycles p) → Quotient S :=
    fun ij => Quotient.mk S ((p ^ ij.1.val) (r ij.2))
  have hf : Function.Surjective f := by
    intro z
    refine Quotient.inductionOn z ?_
    intro x
    obtain ⟨i, hi⟩ := hr x
    obtain ⟨k, rfl⟩ := hi.exists_nat_pow_eq
    refine ⟨(⟨k % d, Nat.mod_lt k hd⟩, i), ?_⟩
    apply Quotient.sound
    change (p ^ d).SameCycle ((p ^ (k % d)) (r i)) ((p ^ k) (r i))
    have he : (p ^ k) (r i) = ((p ^ d) ^ (k / d)) ((p ^ (k % d)) (r i)) := by
      rw [← Perm.mul_apply, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [he, Perm.sameCycle_pow_right]
  exact (Nat.card_le_card_of_surjective f hf).trans_eq
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin])

/-- In particular, squaring the permutation on the free block doubles
the number of cycles at most (line 513). -/
theorem cycles_square_le (p : Perm α) : cycles (p ^ 2) ≤ 2 * cycles p :=
  cycles_pow_le p 2 (by decide)

omit [Fintype α] in
theorem square_period {x : α} (hx : Function.minimalPeriod p x = 2 * m) :
    Function.minimalPeriod (p ^ 2 : Perm α) x = m := by
  rw [Perm.coe_pow, Function.minimalPeriod_iterate_eq_div_gcd (by decide), hx,
    Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide)]

/-- Choose a point in each of s distinct blocks where the distinguished
cycle has length 2m. Squaring supplies the selected m-cycles, while the
other prescription keeps exactly the complement of the free block. -/
theorem square_exchange [NeZero m] (hα : Fintype.card α = t + s * m)
    (D : Finset α) (hp : ∀ x, p x ∈ D ↔ x ∈ D)
    (hD : D.card = h) (hh : h = (b + s) * m)
    (a : Fin s → α) (ha : ∀ i, Function.minimalPeriod p (a i) = 2 * m)
    (hd : ∀ i j, p.SameCycle (a i) (a j) → i = j) :
    Nonempty (Exchange (p ^ 2) m s b (cycles ((p.subtypePerm hp) ^ 2)) t h) := by
  have hp₂ : ∀ x, (p ^ 2) x ∈ D ↔ x ∈ D := by
    intro x
    rw [sq, Perm.mul_apply, hp, hp]
  have he : (p.subtypePerm hp) ^ 2 = (p ^ 2).subtypePerm hp₂ := by
    ext x
    rfl
  rw [he]
  exact exists_exchange hα D hp₂ hD hh a (fun i => square_period (ha i))
    (fun i j hij => hd i j hij.of_pow)

end Six.OrbitBlocks
end

section
/- Six/Orbit622.lean -/
/-!
# The opening for exponent 6.22

Paper.tex lines 2475–2479 and 3211–3226. The conclusion gives both the
law V₀ needed for the displacement argument and the large-order word.
The second fixed-letter test can use V₀. The two trace estimates concern
the enlarged level before the spectral truncation.
-/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250
open Six.OrbitWitness Six.OrbitClimb

namespace Six.Orbit622

variable {n : ℕ} {S : Finset (A n)}

/-- The high-volume input has the shape of NextBase.High.main. -/
def High (S : Finset (A n)) : Prop :=
  ∀ {d : ℝ}, 1 ≤ d → d ≤ 21/10 →
    (n:ℝ)^(1/100000:ℝ) ≤ volume S ((n:ℝ)^d) →
    Level S ((n:ℝ)^d) 2 → Level S ((n:ℝ)^(d+5/100000)) (start n)

/-- Precisely the two growth bounds on the starting balls. -/
structure Supply (S : Finset (A n)) : Prop where
  tiny : Later.Rich S ((n:ℝ)^(1/1000:ℝ))
  reserve : (OrbitRoutes.reserve n:ℝ)*log (n:ℝ) < volume S (n:ℝ)

theorem split {u : ℝ} (hn : Tall n) (amp : Initial.Ample n)
    (supply : Supply S) (sep : OrbitJump.SmallFixed S) (high : High S)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (lo : 100101/100000 ≤ u) (hi : u ≤ 104125/100000)
    (pairs : Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    Level S ((n:ℝ)^(1066/1000:ℝ)) (start n) ∨
    Level S ((n:ℝ)^(u+100/1000000)) (ramp n) := by
  rcases le_or_gt ((n:ℝ)^(1/100000:ℝ)) (volume S ((n:ℝ)^(u+221/10000))) with big | low
  · have pair := OrbitConversion.pair_law hn (by linarith only [hi]) small pairs
    have out := high (d:=u+221/10000) (by linarith only [lo]) (by linarith only [hi]) big pair
    exact Or.inl (out.radius (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hi])))
  exact Or.inr (OrbitRoutes.low hn amp sep supply.tiny supply.reserve lo
    (by linarith only [hi]) low pairs)

def OpeningLaw (S : Finset (A n)) : Prop :=
  Level S ((n:ℝ)^(11185/10000:ℝ)) (start n)

theorem opening_with (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (supply : Supply S) (high : High S)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (sep₁ : OrbitJump.SmallFixed S)
    (sep₂ : OpeningLaw S → ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card:ℝ) ≤ (n:ℝ)^(5054/10000:ℝ))
    (first : ExchangeBound S ((n:ℝ)^(104135/100000:ℝ)) 0.00373 0.1098)
    (second : OpeningLaw S → ExchangeBound S ((n:ℝ)^(101215/100000:ℝ)) 0.00383 0.107) :
    OpeningLaw S ∧ ∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u := by
  have hn0 : 0 < n := by have := hn.size; omega
  have large : 10^12 ≤ log (n:ℝ) := by linarith only [hn.long]
  have p := OrbitTransport.first_opening_622 hn0 large gen supply.tiny sep₁
  rcases split hn amp supply sep₁ high small (by norm_num) le_rfl p with done | law
  · exact ⟨done.radius (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)), from_level hn.toRoom done⟩
  rw [show (104125/100000:ℝ)+100/1000000=104135/100000 by norm_num] at law
  have base := OrbitConversion.full_law hn small (OrbitClimb.first hn law first)
  refine ⟨base,?_⟩
  rcases (OrbitOpening.opening_622 hn0 large gen supply.tiny sep₁ (sep₂ base)).2 law with done | p'
  · exact done
  rcases split hn amp supply sep₁ high small (by norm_num) (by norm_num) p' with done | law'
  · exact from_level hn.toRoom done
  rw [show (101205/100000:ℝ)+100/1000000=101215/100000 by norm_num] at law'
  exact from_second hn law' (second base)

theorem opening (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (supply : Supply S) (high : High S)
    (small : volume S ((n:ℝ)^(185/100:ℝ)) < (n:ℝ)^(22/1000:ℝ))
    (sep₁ : OrbitJump.SmallFixed S)
    (sep₂ : OpeningLaw S → ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card:ℝ) ≤ (n:ℝ)^(5054/10000:ℝ))
    (first : ExchangeBound S ((n:ℝ)^(104135/100000:ℝ)) 0.00373 0.1098)
    (second : ExchangeBound S ((n:ℝ)^(101215/100000:ℝ)) 0.00383 0.107) :
    OpeningLaw S ∧ ∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u :=
  opening_with hn amp gen supply high small sep₁ sep₂ first (fun _ => second)

end Six.Orbit622
end
end

section
/- Six/TraceMoveBall.lean -/
/-! Passing from displacement of generators to displacement on a word ball,
as in paper.tex lines 1397–1405 and 2093–2098. -/

namespace Six.TraceMoveBall

open Babai.Alt Vtlean.NonVN TraceFinal

variable {n k : ℕ} {S : Finset (A n)} {r s : ℝ} {g : A n}

theorem mem_ball_one (hg : g ∈ S) : g ∈ ball S 1 :=
  subset_ball le_rfl hg

theorem D_le_of_mem_ball (z : OnAlt.Vector n k) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hS : ∀ u ∈ S, D z u ≤ s) (hg : g ∈ ball S r) : D z g ≤ r * s := by
  obtain ⟨w, hw, hlen, rfl⟩ := (mem_ball_iff hr).mp hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlen hs)
  clear hlen hg
  induction w with
  | nil => simp [D]
  | cons u w ih =>
    rw [List.forall_mem_cons] at hw
    have hu : D z u ≤ s := by
      rcases hw.1 with h | h
      · exact hS _ h
      · rw [← D_inv]
        exact hS _ h
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (D_mul _ _ _).trans (add_le_add hu (ih hw.2))

end Six.TraceMoveBall
end

section
/- Six/TraceMoveSupport.lean -/
/-!
# A covering result without a generation hypothesis

For the movement test in paper.tex lines 2094–2098 and 3228, the selected
short words need not be known to generate. We reuse the support reduction
proofs from Thirteen.Support and apply Babai.Alt.product_of_cycles directly.
-/

noncomputable section
open Real Vtlean.NonVN Babai.Alt Equiv Equiv.Perm Diameter250 Diameter250.XIII

namespace Six.TraceMoveSupport

variable {n : ℕ} {S : Finset (A n)} {r s : ℝ} {w v : A n}

private lemma transport_cycle (law : Level S r 3) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : w ∈ ball S s) (hc : (moved w).card = 3)
    (hv : (moved v).card = 3) : v ∈ ball S (s+2*r) := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := cycle_form hc
  obtain ⟨x,y,z,hxy,hxz,hyz,he'⟩ := cycle_form hv
  obtain ⟨u,hu,e⟩ := law.transport (by decide) (triple a b c hab hac hbc)
    (triple x y z hxy hxz hyz)
  obtain ⟨ha,hb,hc'⟩ := triple_eq.mp e
  have h : v = u*w*u⁻¹ := by
    apply Subtype.ext
    change v.val = u.val*w.val*u.val⁻¹
    rw [he,he',←mul_assoc,mul_swap_eq_swap_mul u.val,ha,hb,
      mul_assoc (swap x y),mul_swap_eq_swap_mul u.val,hb,hc']
    group
  rw [h]
  exact conjugate_length hs hr hw hu

theorem cover_of_cycle (law : Level S r 3)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : w ∈ ball S s) (hc : (moved w).card = 3)
    (v : A n) : v ∈ ball S (n*(s+2*r)) := by
  have h := product_of_cycles (by positivity : 0 ≤ s+2*r)
    (fun _ h => transport_cycle law hr hs hw hc h) v
  exact ball_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (support_bound v))
    (by positivity)) h

private lemma initial_support (hn : 10000 ≤ n) (hr : 0 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (few : 4*(moved w).card ≤ n) (j : ℕ) :
    ∃ u ∈ ball S (8^j*r), u ≠ 1 ∧ 4*(moved u).card ≤ n ∧
      ((moved u).card ≤ 100 ∨ 100^j*(moved u).card ≤ 81^j*(moved w).card) := by
  induction j with
  | zero => exact ⟨w,by simpa using hw,ne,few,.inr (by simp)⟩
  | succ j ih =>
    obtain ⟨u,hu,hu',small,count⟩ := ih
    have base : r ≤ 8^j*r := le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num))
    have price : 4*(8^j*r+r) ≤ 8^(j+1)*r := by
      rw [pow_succ]
      linarith only [base]
    by_cases done : (moved u).card ≤ 100
    · exact ⟨u,ball_mono (by linarith only [base,hr,price]) hu,hu',small,.inl done⟩
    obtain ⟨v,hv,hv',hc⟩ := Local.tiny_word hn (by omega) small law (by positivity) hr hu
    refine ⟨v,ball_mono price hv,hv',by omega,.inr ?_⟩
    calc
      _ = 100^j*(100*(moved v).card) := by rw [pow_succ,mul_assoc]
      _ ≤ 100^j*(81*(moved u).card) := Nat.mul_le_mul_left _ hc.le
      _ = 81*(100^j*(moved u).card) := by ac_rfl
      _ ≤ 81*(81^j*(moved w).card) := Nat.mul_le_mul_left _ (count.resolve_left done)
      _ = _ := by rw [pow_succ]; ac_rfl

private lemma bounded_cycle (hn : 10000 ≤ n) (law : Level S r 3)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : w ∈ ball S s) (ne : w ≠ 1)
    (few : 16*(moved w).card ≤ n) (hL : 1 ≤ log (n:ℝ)^2) :
    ∃ v ∈ ball S (100^16 * log (n:ℝ)^2 * (s+2*r)), (moved v).card = 3 := by
  by_cases done : (moved w).card ≤ 100
  · obtain ⟨v,hv,hc⟩ := cycle_of_small hn law hr hs hw ne (by omega)
    refine ⟨v,ball_mono ?_ hv,hc⟩
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have m : ((moved w).card:ℝ) ≤ 100 := by exact_mod_cast done
    exact (pow_le_pow_left₀ (by positivity) m 16).trans
      (le_mul_of_one_le_right (by positivity) hL)
  obtain ⟨v,hv,hc⟩ := square_cycle hn law hr hs hw ne few
  refine ⟨v,ball_mono ?_ hv,card_support_eq_three_iff.mpr hc⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (sq_nonneg (log (n:ℝ)))) (by positivity)

/-- The support reduction gives an explicit ball containing every permutation
in the alternating group. -/
theorem cover (hn : 10000 ≤ n) (hr : 0 ≤ r) (law : Level S r 3)
    (hw : w ∈ ball S r) (ne : w ≠ 1) (few : 4*(moved w).card ≤ n)
    (g : A n) : g ∈ ball S (10^39 * (n:ℝ) * r * log (n:ℝ)^2) := by
  have three : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hL : 1 ≤ log (n:ℝ)^2 :=
    one_le_pow₀ (Babai.Alt.log_three.trans (Real.log_le_log (by norm_num) three))
  obtain ⟨u,hu,hu',_,count⟩ := initial_support hn hr law hw ne few 7
  have small : 16*(moved u).card ≤ n := by
    rcases count with a|a
    · omega
    norm_num at a
    omega
  obtain ⟨v,hv,hc⟩ := bounded_cycle hn law hr (by positivity) hu hu' small hL
  refine ball_mono ?_ (cover_of_cycle law hr (by positivity) hv hc g)
  rw [show (10:ℝ)^39*n*r*log (n:ℝ)^2 = n*(10^39*r*log (n:ℝ)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  linarith only [hr,le_mul_of_one_le_right hr hL]

end Six.TraceMoveSupport
end
end

section
/- Six/TraceMoveMix.lean -/
/-!
Paper.tex, lines 2094–2098 and 3228. The law on selected short words
retains relative accuracy on triples. Its thirtieth power supplies the
precision required by the support argument.
-/

namespace Six.TraceMoveMix

open Babai Babai.Alt Vtlean.NonVN

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {B C T : Finset G} {ε δ : ℝ}

/-- Relative errors multiply under independent products. Shifting the first
average by a constant makes it a nonnegative test for the second law. -/
theorem product_mixes {μ : Babai.Law B} {ν : Babai.Law C}
    (hm : μ.Mixes X ε) (hn : ν.Mixes X δ)
    (len : ∀ g ∈ B, ∀ h ∈ C, g * h ∈ T) :
    (μ.product ν len).Mixes X (δ * ε) := by
  intro f hf x
  have : Nonempty X := ⟨x⟩
  let c := ε * Babai.unif f - Babai.unif f
  have hpos (y : X) : 0 ≤ μ.act f y + c := by
    change 0 ≤ μ.mean (fun g => f (g • y)) + (ε * Babai.unif f - Babai.unif f)
    linarith only [(abs_le.mp (hm f hf y)).1]
  have hu : Babai.unif (fun y => μ.act f y + c) = ε * Babai.unif f := by
    have he := unif_const (X := X) c
    unfold Babai.unif at he ⊢
    rw [Finset.sum_add_distrib, μ.act_sum, mul_add, he]
    unfold c Babai.unif
    ring
  have h := hn _ hpos x
  rw [hu, ν.mean_add (fun g => μ.act f (g • x)) (fun _ => c), ν.const] at h
  change |(μ.product ν len).act f x - Babai.unif f| ≤ _
  rw [Babai.Law.product_act, mul_assoc]
  have he : ν.mean (fun g => μ.act f (g • x)) + c - ε * Babai.unif f =
      ν.act (μ.act f) x - Babai.unif f := by
    unfold c Babai.Law.act
    ring
  rwa [he] at h



/-- A positive number of independent steps with support in the alphabet. -/
theorem iterate_mixes (μ : Babai.Law B) (hm : μ.Mixes X ε) (m : ℕ) :
    ∃ ν : Babai.Law (ball B ((m + 1 : ℕ) : ℝ)), ν.Mixes X (ε ^ (m + 1)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, Nat.cast_one, pow_one]
    exact ⟨_, hm.enlarge (subset_ball le_rfl)⟩
  | succ m ih =>
    obtain ⟨ν, hν⟩ := ih
    rw [pow_succ']
    refine ⟨_, product_mixes hν hm ?_⟩
    intro g hg h hh
    rw [Nat.cast_succ]
    exact mem_ball_mul (by positivity) (by norm_num) hg (subset_ball le_rfl hh)

theorem level_triples {n : ℕ} (hn : 5 ≤ n) {S : Finset (A n)} (μ : Babai.Law S)
    (hm : μ.Mixes (Tuples n 3) (1 / (n : ℝ))) : Level S 30 3 := by
  have h := iterate_mixes μ hm 29
  norm_num [one_div, inv_pow] at h
  exact ⟨hn, h⟩

end Six.TraceMoveMix
end

section
/- Six/TraceMoveTrim.lean -/
/-!
# Trimming a law on triples

Paper.tex lines 1706–1712, 2094 and 3228. Redirect the exceptional mass to
the identity. This preserves the law's total mass without a normalising factor.
The second moment controls the change in each matrix entry separately.
-/

noncomputable section
namespace Six.TraceMoveTrim

open Babai.Alt TraceFinal

variable {n k : ℕ}

def redirect (V : Law (A n)) (f : A n → A n) (S : Finset (A n)) (hf : ∀ g, f g ∈ S) :
    Babai.Law S where
  mean := {
    toFun := fun φ => V.ex fun g => φ (f g)
    map_add' := fun φ ψ => V.ex_add (fun g => φ (f g)) (fun g => ψ (f g))
    map_smul' := fun c φ => V.ex_const_mul c (fun g => φ (f g)) }
  cap _ _ h := V.ex_le_const (fun g => h _ (hf g))

private theorem error_bound {m : ℝ} (hn : 6 ≤ n) (hm : 0 < m) (hc : m ≤ (n : ℝ) ^ 3) :
    4 / (n : ℝ) ^ 5 + (1 / (n : ℝ) ^ 2) * m⁻¹ ≤ (1 / (n : ℝ)) * m⁻¹ := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  apply (mul_le_mul_iff_left₀ hm).mp
  rw [add_mul, mul_assoc _ m⁻¹ m, mul_assoc _ m⁻¹ m, inv_mul_cancel₀ hm.ne', mul_one, mul_one]
  calc
    _ ≤ 4 / (n : ℝ) ^ 5 * (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hc (by positivity)) _
    _ ≤ _ := by field_simp; linarith

/-- Replacement by the identity changes each event probability by at most 4/n^5. -/
theorem change_le (hn : 6 ≤ n) (V : Law (A n)) (z : OnAlt.Vector n k)
    (hE : OnAlt.Energy z V ≤ 4) (φ : A n → ℝ) (hφ : ∀ g, φ g ∈ Set.Icc (0 : ℝ) 1) :
    |V.ex (fun g => φ (if D z g ≤ (n : ℝ) ^ (2.58 : ℝ) then g else 1)) - V.ex φ|
      ≤ 4 / (n : ℝ) ^ 5 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hpow : (n : ℝ) ^ 5 ≤ ((n : ℝ) ^ (2.58 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hE' : V.ex (fun g => D z g ^ 2) ≤ 4 := by
    rw [V.ex_eq_sum_mass]
    rwa [OnAlt.Energy, energy_eq] at hE
  rw [← V.ex_sub]
  refine (V.abs_ex_le _).trans ?_
  calc
    _ ≤ V.ex (fun g => D z g ^ 2 / (n : ℝ) ^ 5) := by
      apply V.ex_mono
      intro g
      split
      · rw [sub_self, abs_zero]
        positivity
      · rename_i h
        have hbig := hpow.trans (pow_le_pow_left₀ (by positivity) (not_le.mp h).le 2)
        apply le_trans _ ((one_le_div (by positivity)).mpr hbig)
        have hg := hφ g
        have he := hφ 1
        rw [abs_le]
        constructor <;> linarith [hg.1, hg.2, he.1, he.2]
    _ ≤ _ := by rw [V.ex_div_const]; exact div_le_div_of_nonneg_right hE' (by positivity)

theorem trim (hn : 6 ≤ n) (V : Law (A n)) (z : OnAlt.Vector n k) (hE : OnAlt.Energy z V ≤ 4)
    (hflat : ∀ x y : Tuples n 3, |V.ex (fun g => if g • x = y then (1 : ℝ) else 0) -
      (Fintype.card (Tuples n 3) : ℝ)⁻¹| ≤
      (1 / (n : ℝ) ^ 2) * (Fintype.card (Tuples n 3) : ℝ)⁻¹)
    (S : Finset (A n)) (hS : ∀ g, D z g ≤ (n : ℝ) ^ (2.58 : ℝ) → g ∈ S) :
    ∃ μ : Babai.Law S, μ.Mixes (Tuples n 3) (1 / (n : ℝ)) := by
  let f : A n → A n := fun g => if D z g ≤ (n : ℝ) ^ (2.58 : ℝ) then g else 1
  have hf (g : A n) : f g ∈ S := by
    unfold f
    split
    · exact hS _ ‹_›
    · apply hS
      rw [show D z 1 = 0 by simp [D]]
      positivity
  refine ⟨redirect V f S hf, Babai.Law.mixes_iff.mpr ?_⟩
  intro x y
  let φ : A n → ℝ := fun g => if g • x = y then 1 else 0
  have hφ (g : A n) : φ g ∈ Set.Icc (0 : ℝ) 1 := by
    unfold φ
    split <;> simp
  let m := (Fintype.card (Tuples n 3) : ℝ)
  have hm : 0 < m := by
    let _ : Nonempty (Tuples n 3) := ⟨x⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hc : m ≤ (n : ℝ) ^ 3 := by
    unfold m
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n 3
  change |V.ex (fun g => φ (f g)) - m⁻¹| ≤ _
  exact (abs_sub_le _ (V.ex φ) _).trans
    ((add_le_add (change_le hn V z hE φ hφ) (hflat x y)).trans (error_bound hn hm hc))

end Six.TraceMoveTrim
end
end

section
/- Six/TraceMove.lean -/
/-!
# A displacement test for movement

Paper.tex lines 1706–1712 and 2093–2098, using the thresholds in line 3228.
Small-displacement elements need not be assumed to generate the alternating
group. A short nonidentity element of small support would itself give a
three-cycle, and the law on triples transports it to all three-cycles.
-/

noncomputable section

namespace Six.TraceMove

open Babai.Alt Diameter250 Vtlean.NonVN Filter TraceFinal OnAlt Real

variable {n k : ℕ}

/-- Relative accuracy on ordered triples, measured before truncating the law. -/
def Flat (V : Law (A n)) : Prop :=
  ∀ x y : Tuples n 3,
    |V.ex (fun g => if g • x = y then (1 : ℝ) else 0) - (Fintype.card (Tuples n 3) : ℝ)⁻¹| ≤
      (1 / (n : ℝ)^2) * (Fintype.card (Tuples n 3) : ℝ)⁻¹

/-- Interpret a supported tuple law directly as a law on the alternating group. -/
def onGroup {B : Finset (A n)} (μ : Babai.Law B) : Law (A n) where
  ex := μ.mean
  isAverage := by
    refine ⟨↥B, inferInstance, fun g => μ.weight g.val, fun g => g.val,
      fun g => μ.weight_nonneg g.val, ?_, fun f => ?_⟩
    · rw [Finset.sum_coe_sort]
      exact μ.sum_weight
    · rw [μ.weighted]
      exact (Finset.sum_coe_sort B (fun g => μ.weight g * f g)).symm

theorem flat_of_mixes (hn : 1 ≤ n) {B : Finset (A n)} {μ : Babai.Law B}
    (hm : μ.Mixes (Tuples n 3) (precision n 3)) : Flat (onGroup μ) := by
  have h : precision n 3 ≤ 1 / (n : ℝ)^2 := by
    rw [precision, one_div]
    exact inv_anti₀ (by have : (0 : ℝ) < n := by positivity
                        positivity)
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (by norm_num))
  exact Babai.Law.mixes_iff.mp (hm.weaken h)

theorem cost (hn : Room n) :
    10^39 * (n : ℝ) * 30 * Real.log (n : ℝ)^2 * (n : ℝ) ^ (2.58 : ℝ) ≤
      (n : ℝ) ^ (3.59 : ℝ) := by
  have hL : 1 ≤ Real.log n := by linarith only [hn.long]
  have hc : (10 : ℝ)^39 * 30 ≤ Real.log (n : ℝ)^8 :=
    (show (10 : ℝ)^39 * 30 ≤ Real.log n by linarith only [hn.long]).trans
      (le_self_pow₀ hL (by norm_num))
  calc
    _ = ((10 : ℝ)^39 * 30) * (Real.log n ^ 2 * (n : ℝ) ^ (3.58 : ℝ)) := by
      rw [show (3.58 : ℝ) = 2.58 + 1 by norm_num, Real.rpow_add_one hn.pos.ne']
      ring
    _ ≤ Real.log (n : ℝ)^8 * (Real.log n ^ 2 * (n : ℝ) ^ (3.58 : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add]
      exact hn.power (by norm_num)

theorem movement_of_level (hn : Room n) (z : Vector n k)
    (hlarge : ∃ g : A n, (n : ℝ) ^ (3.59 : ℝ) < D z g)
    {S : Finset (A n)} (hS : ∀ g ∈ S, D z g ≤ (n : ℝ) ^ (2.58 : ℝ))
    (law : Level S 30 3) (g : A n) (hg : g ≠ 1) (hs : g ∈ S) :
    n < 4 * g.val.support.card := by
  obtain ⟨u, hu⟩ := hlarge
  by_contra! few
  have hmem : g ∈ ball S 30 := subset_ball (by norm_num) hs
  have hcover := TraceMoveSupport.cover hn.size (by norm_num) law hmem hg few u
  exact hu.not_ge ((TraceMoveBall.D_le_of_mem_ball z (by positivity) (by positivity)
    hS hcover).trans (cost hn))

/-- The thirty-step amplification and the short-support argument act on
the same alphabet of elements of bounded displacement. -/
theorem movement_of_room (hn : Room n) (z : Vector n k) (V : Law (A n))
    (hlarge : ∃ g : A n, (n : ℝ) ^ (3.59 : ℝ) < D z g) (hE : Energy z V ≤ 4)
    (hflat : Flat V) (g : A n) (hg : g ≠ 1) (hs : D z g ≤ (n : ℝ) ^ (2.58 : ℝ)) :
    n < 4 * g.val.support.card := by
  have hn' := hn.size
  let S := Finset.univ.filter fun u : A n => D z u ≤ (n : ℝ) ^ (2.58 : ℝ)
  have mem (u : A n) : u ∈ S ↔ D z u ≤ (n : ℝ) ^ (2.58 : ℝ) := by simp [S]
  obtain ⟨μ, hm⟩ := TraceMoveTrim.trim (by omega) V z hE hflat S (fun u => (mem u).mpr)
  have law := TraceMoveMix.level_triples (by omega) μ hm
  exact movement_of_level hn z hlarge (fun u => (mem u).mp) law g hg ((mem g).mpr hs)

theorem movement_strong : ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (z : Vector n k) (V : Law (A n)),
    (∃ g : A n, (n : ℝ) ^ (3.59 : ℝ) < D z g) → Energy z V ≤ 4 → Flat V →
    ∀ g : A n, g ≠ 1 → D z g ≤ (n : ℝ) ^ (2.58 : ℝ) → n < 4 * g.val.support.card := by
  filter_upwards [eventually_room] with n hn
  exact fun {_} => movement_of_room hn

theorem movement : ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} (z : Vector n k) (V : Law (A n)),
    (∃ g : A n, (n : ℝ) ^ (3.59 : ℝ) < D z g) → Energy z V ≤ 4 → Flat V →
    ∀ g : A n, g ≠ 1 → D z g ≤ (n : ℝ) ^ (2.58 : ℝ) → n / 5 ≤ g.val.support.card := by
  filter_upwards [movement_strong] with n strong
  intro k z V hlarge hE hflat g hg hs
  have := strong z V hlarge hE hflat g hg hs
  omega

end Six.TraceMove

#print axioms Six.TraceMove.movement
end
end

section
/- Six/RouteExitTuple.lean -/
/-! The accurate tuple laws used in paper.tex, lines 2380 and 2469, supply
the collision bound in the return test. Compare Sharper/RandomPrefix.lean,
lines 63–69, and Reduction/Laws.lean, lines 173–176 and 213–216. -/

noncomputable section
namespace Six.RouteExitTuple
open GroupDiameter Babai.Alt Six.OnAlt

/-- Present a finite distribution by its linear mean on the support.
This is definitionally the presentation in RandomPrefix. -/
def asMean {I : Type*} (π : Law I) : Babai.Law π.support where
  mean :=
    { toFun := π.ex
      map_add' := fun f g => π.ex_add f g
      map_smul' := fun c f => π.ex_const_mul c f }
  cap _ _ h := π.ex_le_const_support h

def Precise {n : ℕ} (V : Law (A n)) (k : ℕ) : Prop :=
  (asMean V).Mixes (Tuples n k) (precision n k)

variable {n t : ℕ} {V : Law (A n)}

/-- A relative error bound gives a collision bound linear in the error.
In each row of the transition matrix we use the maximum entry to bound
one factor and sum the other factor exactly. -/
theorem collisions_le {ε : ℝ} (ht : t ≤ n)
    (h : (asMean V).Mixes (Tuples n t) ε) :
    collisions t (extend V) ≤ 1 + ε := by
  classical
  let N : ℝ := Fintype.card (Tuple n t)
  have : Nonempty (Tuple n t) := ⟨Fin.castLEEmb ht⟩
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let p (x y : Tuple n t) := (extend V).pr fun g => g • x = y
  have hmax (x y : Tuple n t) : p x y ≤ (1 + ε) * N⁻¹ := by
    have hxy := (abs_le.mp (Babai.Law.mixes_iff.mp h x y)).2
    unfold p extend
    rw [Law.pr_map, Law.pr_eq]
    change (asMean V).mean (fun g => if g • x = y then 1 else 0) ≤ _
    rw [add_mul, one_mul, add_comm]
    exact sub_le_iff_le_add.mp hxy
  have hsum (x : Tuple n t) : ∑ y, p x y = 1 :=
    ((extend V).map (fun g => g • x)).sum_pr
  calc
    collisions t (extend V) ≤ ∑ _x : Tuple n t, (1 + ε) * N⁻¹ := by
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        ∑ y, p x y ^ 2 ≤ ∑ y, (1 + ε) * N⁻¹ * p x y := by
          apply Finset.sum_le_sum
          intro y _
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmax x y) ((extend V).pr_nonneg _)
        _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N * ((1 + ε) * N⁻¹) = _
      rw [mul_left_comm, mul_inv_cancel₀ hN, mul_one]

theorem mixes (hn : 2 ≤ n) (ht : t ≤ n) (ht2 : 2 ≤ t) (h : Precise V t) :
    GroupDiameter.Mixes (extend V) t := by
  refine ⟨ht, (collisions_le ht h).trans ?_⟩
  linarith only [precision_lt (show 1 ≤ t by omega) hn]

end Six.RouteExitTuple
end
end

section
/- Six/OpeningData.lean -/
/-! Realize both outputs of the ordinary opening in the common walk. -/
noncomputable section
open Real Filter Equiv Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal TraceMove RouteExitTuple

variable {n k : ℕ} {S : Finset (A n)}

structure StartLaw (S : Finset (A n)) (V : Law (A n)) : Prop where
  short : ∀ g, V.mass g ≠ 0 → g ∈ ball S ((n:ℝ)^(11185/10000:ℝ))
  precise : Precise V (start n)
  triple : Flat V

lemma start_law (hn : Room n) (opening : Orbit622.OpeningLaw S) :
    ∃ V : Law (A n), StartLaw S V := by
  obtain ⟨hk,μ,hμ⟩ := opening
  refine ⟨onGroup μ,?_,hμ,?_⟩
  · intro g h
    by_contra bad
    apply h
    change μ.weight g = 0
    exact μ.weight_off bad
  · have hj : 3 ≤ start n := by have := hn.start_low; omega
    have : Nonempty (Tuples n (start n)) := ⟨Fin.castLEEmb (by omega)⟩
    have tr : MulAction.IsPretransitive (A n) (Fin 3 ↪ Fin n) :=
      transitive (n:=n) (k:=3) (by omega)
    let f := MulActionHom.embMap (A n) (Fin n) (Fin.castLEEmb hj)
    have small := @Babai.Law.Mixes.quotient (A n) (Tuples n 3) (Tuples n (start n))
      _ _ _ _ _ _ _ _ _ _ tr hμ f f.map_smul
    exact flat_of_mixes (by omega) (small.weaken (precision_le (by omega) hj))

structure SeedData (S : Finset (A n)) (V : Law (A n)) (u : A n) (z : Vector n k) : Prop where
  law : StartLaw S V
  short : u ∈ ball S ((n:ℝ)^(1.066:ℝ))
  order : n^3 < orderOf u
  energy : Energy z V ≤ 4
  powers : ∀ j : ℕ, D z (u ^ j) ≤ 6 * (1 + (j:ℝ) / cutoff n)
  far : ∃ g, (n:ℝ)^(3.59:ℝ) < D z g
  moves : ∀ g : A n, g ≠ 1 → D z g ≤ (n:ℝ)^(2.58:ℝ) → n < 4*g.val.support.card

def StartResult (S : Finset (A n)) : Prop :=
  Orbit622.OpeningLaw S ∧ ∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u

lemma from_seed (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (op : StartResult S)
    (finish : ∀ {j}, 0 < j → j ≤ Fintype.card (A n) →
      ∀ V u (z : Vector n j), SeedData S V u z → ∃ Q, Dynamics z Q) : Construction n S := by
  obtain ⟨law,u,hu,ho⟩ := op
  obtain ⟨V,hV⟩ := start_law hn law
  rw [show (1066/1000:ℝ) = 1.066 by norm_num] at hu
  apply lazy_construction hn gen V hu
  · intro g h
    exact ball_mono (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (hV.short g h)
  intro j hj top z hz hp big
  exact finish hj top V u z ⟨hV,hu,ho,hz,hp,big,movement_of_room hn z V big hz hV.triple⟩

end Six.OnAlt
#print axioms Six.OnAlt.from_seed
end
end
