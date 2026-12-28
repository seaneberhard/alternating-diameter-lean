import Six.OrbitAverage

/-! A uniform small block contains a cycle of any prescribed length
with probability at least the reciprocal of its size. The proof counts
rooted cycles, allowing the root to be chosen after the draw.
This suffices for paper.tex lines 494–501. -/
noncomputable section
open Equiv Finset GroupDiameter
namespace Six.OrbitCycle

variable {k N : ℕ}

def Hit (k : ℕ) (g : Perm (Fin N)) : Prop := ∃ x, Function.minimalPeriod g x = k

theorem unique_row (p : Perm (Fin k)) (hk : k ≤ N) :
    twistedTrace (unif (Perm (Fin N))) p = 1 := by
  classical
  let T := Fin k ↪ Fin N
  have : Nonempty T := ⟨Fin.castLEEmb hk⟩
  let act (x : T) (σ : Perm (Fin N)) : T := x.trans σ.toEmbedding
  have hact (x : T) : law (act x) = unif T := by
    apply law_eq_unif_of_symm
    intro a b
    obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair b a b.injective a.injective
    refine ⟨Equiv.mulLeft τ, fun σ => ⟨fun e => ?_, fun e => ?_⟩⟩
    · refine Function.Embedding.ext fun i => ?_
      apply τ.injective
      exact (congrArg (fun f : T => f i) e).trans (hτ i).symm
    · refine Function.Embedding.ext fun i => ?_
      exact (congrArg τ (congrArg (fun f : T => f i) e)).trans (hτ i)
  have card (σ : Perm (Fin N)) : ((rearranged σ p).card:ℝ) =
      ∑ x : T, if act x σ = p.toEmbedding.trans x then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
    congr 2
  have pr (x : T) : ((unif (Perm (Fin N))).ex fun σ =>
      if act x σ = p.toEmbedding.trans x then (1:ℝ) else 0) = 1 / Fintype.card T := by
    rw [ex_unif_comp (hact x) (fun y => if y = p.toEmbedding.trans x then 1 else 0)]
    simp [ex_unif]
  simp only [twistedTrace,card,Law.ex_sum,pr,sum_const,card_univ,nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem orbit [NeZero k] {g : Perm (Fin N)} {x : Fin k ↪ Fin N}
    (h : x ∈ rearranged g (finRotate k)) (j : ℕ) (hj : j < k) :
    (g^j) (x 0) = x ⟨j,hj⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',Perm.mul_apply,ih (by omega),mem_rearranged.mp h]
    congr 1
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
    exact finRotate_of_lt (show j < l by omega)

theorem hit [NeZero k] (g : Perm (Fin N)) :
    (rearranged g (finRotate k)).Nonempty → Hit k g := by
  intro h
  obtain ⟨x,hx⟩ := h
  refine ⟨x 0,?_⟩
  have hp : x 0 ∈ Function.periodicPts g := by
    rw [Function.injective_iff_periodicPts_eq_univ.mp g.injective]
    trivial
  let m := Function.minimalPeriod g (x 0)
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hp
  have hfix : (g^m) (x 0) = x 0 := Function.isPeriodicPt_minimalPeriod _ _
  have hk0 := NeZero.pos k
  have bound : k ≤ m := by
    by_contra! hh
    have e := x.injective ((orbit hx m hh).symm.trans hfix)
    exact hm.ne' (congrArg Fin.val e)
  refine Nat.le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hk0 ?_) bound
  change (g^k) (x 0) = x 0
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  rw [pow_succ',Perm.mul_apply,orbit hx l (by omega),mem_rearranged.mp hx]
  exact congrArg x finRotate_last




theorem chance (hk : 0 < k) (hkn : k ≤ N) :
    1 / (N:ℝ) ≤ (unif (Perm (Fin N))).pr (Hit k) := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  have bound (g : Perm (Fin N)) : ((rearranged g (finRotate k)).card:ℝ) ≤
      (if Hit k g then 1 else 0)*(N:ℝ) := by
    by_cases hg : Hit k g
    · rw [ite_eq_left hg,one_mul]
      have inj : Function.Injective (fun x : ↥(rearranged g (finRotate k)) => x.val 0) := by
        intro a b e
        refine Subtype.ext (Function.Embedding.ext fun j => ?_)
        exact (orbit a.property j.val j.isLt).symm.trans
          ((congrArg (g^j.val) e).trans (orbit b.property j.val j.isLt))
      apply Nat.cast_le.mpr
      simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective _ inj
    · have he := not_imp_not.mpr (hit (k:=k) g) hg
      rw [ite_eq_right hg,not_nonempty_iff_eq_empty.mp he]
      simp
  rw [div_le_iff₀ (Nat.cast_pos.mpr (hk.trans_le hkn)),Law.pr_eq,← Law.ex_mul_const]
  conv_lhs => rw [← unique_row (finRotate k) hkn]
  exact (unif _).ex_mono bound

end Six.OrbitCycle
