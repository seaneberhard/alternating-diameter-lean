import Six.OrbitClimb
import Reduction.Compression

/-! The prescription at the end of the second walk. The two short
realisation arguments are from Sharper/ReachPromotion.lean, lines 13–41,
and Sharper/OrderPromotion.lean, lines 12–23 at af8021f, with imports
restricted to the lemmas needed here. See paper.tex lines 548–553 and 3222.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Diameter250

namespace Six.OrbitWitness

variable {n k M : ℕ} {S : Finset (A n)} {r : ℝ}

/-- Prescribe a permutation on at most k letters by using the first entries
of a k-tuple. The two spare letters allow either parity on those entries. -/
theorem realise {X : Type} [Fintype X] (hk : k+2 ≤ n)
    (reach : Reaches (ball S r) (Tuples n k)) (hc : Fintype.card X ≤ k)
    (f : Equiv.Perm X) :
    ∃ w ∈ ball S r, ∃ e : X ↪ Fin n, ∀ x, w.val (e x) = e (f x) := by
  let d := Fintype.equivFin X
  let p : Tuples n k := Fin.castLEEmb (by omega)
  let j := d.toEmbedding.trans (Fin.castLEEmb hc)
  let e := j.trans p
  let x := d.symm.toEmbedding.trans e
  let y := d.symm.toEmbedding.trans (f.toEmbedding.trans e)
  have tr : MulAction.IsPretransitive (A n) (Tuples n (Fintype.card X)) := transitive (by omega)
  obtain ⟨a,ha⟩ := @MulAction.exists_smul_eq (A n) (Tuples n (Fintype.card X)) _ tr x y
  obtain ⟨w,hw,he⟩ := reach p a
  refine ⟨w,hw,e,fun z => ?_⟩
  have eq := congrArg (fun t : Tuples n (Fintype.card X) => t (d z)) ha
  change a.val (e (d.symm (d z))) = e (f (d.symm (d z))) at eq
  rw [d.symm_apply_apply] at eq
  exact (show w.val (e z) = a.val (e z) from
    congrArg (fun t : Tuples n k => t (j z)) he).trans eq

theorem high_order (hk : k+2 ≤ n) (reach : Reaches (ball S r) (Tuples n k))
    (hM : 0 < M) (hc : (2*M)^2 ≤ k) :
    ∃ w ∈ ball S r, ∀ a : ℕ, 0 < a → w^a = 1 → 2^M ≤ a := by
  obtain ⟨w,hw,e,hx⟩ := realise hk reach ((rows_card _).trans hc) (rotate (2*M))
  refine ⟨w,hw,fun a ha he => (binom_lower M).trans (Nat.le_of_dvd ha ?_)⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact choose_multiple (by omega) (fun _ => multiple_all hx he) (by omega)

def Witness (S : Finset (A n)) (r : ℝ) : Prop :=
  ∃ u ∈ ball S r, n^3 < orderOf u

lemma from_reach (room : Room n) (reach : Reaches (ball S r) (Tuples n (start n))) :
    Witness S r := by
  have hn : 0 < n := by have := room.size; omega
  obtain ⟨M,hM,hm,ht⟩ := order_parameter (K:=3) hn
    (by push_cast; linarith only [room.long]) (by norm_num)
  have cap : n^3 < 2^M := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by decide)) ht
  obtain ⟨u,hu,ho⟩ := high_order (room.toLarge.room le_rfl) reach hM hm
  exact ⟨u,hu,cap.trans_le (ho _ (orderOf_pos u) (pow_orderOf_eq_one u))⟩

theorem from_level (room : Room n) (law : Level S r (start n)) :
    Witness S r :=
  from_reach room (fun x g => law.transport (by have := room.start_low; omega) x (g • x))

theorem mono {s : ℝ} (h : Witness S r) (hrs : r ≤ s) : Witness S s := by
  obtain ⟨v,hv,ho⟩ := h
  exact ⟨v,ball_mono hrs hv,ho⟩

theorem from_second (hn : Tall n)
    (law : Level S ((n:ℝ)^(101215/100000:ℝ)) (OrbitClimb.ramp n))
    (exch : OrbitClimb.ExchangeBound S ((n:ℝ)^(101215/100000:ℝ)) 0.00383 0.107) :
    Witness S ((n:ℝ)^(1066/1000:ℝ)) :=
  from_reach hn.toRoom (OrbitClimb.second hn law exch)

end Six.OrbitWitness
