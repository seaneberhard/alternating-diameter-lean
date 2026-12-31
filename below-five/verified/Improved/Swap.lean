import Improved.Append

/-!
# Replacing the free block by cycles

Let h = k m and j = s m. A shuffle on t+j coordinates contains both a free
h-coordinate permutation with c cycles, and s specified m-cycles. Put
z = n^(c/k). If there are at most mt+z embeddings of an m-cycle, dropping
the s cycles costs at most ((mt+1)z)^s. Otherwise, drop the free block at
cost n^c, then add k-s cycles, gaining at least z^(k-s). No integral
rounding of the number of cycles of the free permutation is needed.
-/
noncomputable section
open Equiv Equiv.Perm GroupDiameter Finset
open Real (rpow_le_rpow_of_exponent_le rpow_pos_of_pos log exp)
namespace Diameter250.Shuffle
variable {α β γ ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
variable {n t j h s m b ℓ : ℕ} {ν : Law (Perm (Fin n))}
variable {k : ℕ}

/-- An invariant embedded copy of the indicated permutation. -/
def Contains (χ : Perm ι) (ρ : Perm α) : Prop :=
  ∃ e : α ↪ ι, ∀ a, χ (e a) = e (ρ a)

lemma swap_count {χ : Perm ι} {ρ : Perm α} {π : Perm (Fin h)}
    (cyc : Transitive ρ) (card : Fintype.card α = m)
    (short : Contains χ (copies s ρ)) (free : Contains χ π)
    (len : Fintype.card ι = t+j) (size : s*m = j) (width : k*m = h) (sk : s ≤ k)
    {z : ℝ} (one : 1 ≤ z) (pow : z^k = (n:ℝ)^π.numCycles) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (τ : Perm β)
      (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (ψ : Perm γ),
      Fintype.card β = t ∧ Fintype.card γ = t ∧
      ∀ σ : Perm (Fin n), (#(rearranged σ χ):ℝ) ≤
        ((m*(t:ℝ)+1)*z)^s * (#(rearranged σ τ) + (#(rearranged σ ψ):ℝ)) := by
  obtain ⟨e,he⟩ := short
  obtain ⟨f,hf⟩ := free
  obtain ⟨β,fc,de,τ,small,del⟩ := remove (n:=n) χ (copies s ρ) e he
  obtain ⟨δ,fδ,dδ,κ,rest,price⟩ := remove (n:=n) χ π f hf
  rw [Fintype.card_prod,Fintype.card_fin,card,size,len] at small
  rw [Fintype.card_fin,len] at rest
  have dim : Fintype.card δ + (k-s)*Fintype.card α = t := by
    rw [card,Nat.sub_mul,width,size]
    have := Nat.mul_le_mul_right m sk
    omega
  have zp : 0 < z := by linarith
  obtain ⟨γ,fγ,dγ,ψ,hψ,more⟩ := many_more (n:=n) cyc κ dim.le zp.le
  refine ⟨β,fc,de,τ,γ,fγ,dγ,ψ,by omega,hψ.trans dim,?_⟩
  intro σ
  by_cases few : (#(rearranged σ ρ):ℝ) ≤ m*(t:ℝ)+z
  · have b : (#(rearranged σ χ):ℝ) ≤ (#(rearranged σ ρ):ℝ)^s * #(rearranged σ τ) :=
      by exact_mod_cast (del σ).trans (Nat.mul_le_mul_right _ (copies_count σ ρ))
    have c : (#(rearranged σ ρ):ℝ) ≤ (m*(t:ℝ)+1)*z :=
      by linarith only [few,mul_le_mul_of_nonneg_left one (show 0 ≤ m*(t:ℝ) by positivity)]
    apply b.trans
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have b : (#(rearranged σ χ):ℝ) ≤ (n:ℝ)^π.numCycles * #(rearranged σ κ) :=
    by exact_mod_cast (price σ).trans (Nat.mul_le_mul_right _ (cycle_count σ π))
  have lo := more σ (by rw [card]; exact (lt_of_not_ge few).le)
  have c : z ≤ (m*(t:ℝ)+1)*z := le_mul_of_one_le_left zp.le (by simp; positivity)
  rw [← pow,← Nat.add_sub_of_le sk, pow_add,mul_assoc] at b
  apply b.trans
  exact mul_le_mul (pow_le_pow_left₀ zp.le c _)
    (lo.trans (le_add_of_nonneg_left (by positivity))) (by positivity) (by positivity)

lemma swap_trace (pd : PositiveDefinite ν) (mix : fixedTuples t ν ≤ 2)
    (np : 1 ≤ (n:ℝ)) (tn : t ≤ n) {χ : Perm ι} {ρ : Perm α} {π : Perm (Fin h)}
    (cyc : Transitive ρ) (card : Fintype.card α = m)
    (short : Contains χ (copies s ρ)) (free : Contains χ π)
    (len : Fintype.card ι = t+j) (size : s*m = j) (width : k*m = h)
    (hp : 0 < h) (sk : s ≤ k) :
    twistedTrace ν χ ^ 2 ≤
      16 * (m*(t:ℝ)+1)^(2*s) * ((n:ℝ)^(2*j/(h:ℝ)))^π.numCycles := by
  have np' : 0 < (n:ℝ) := by linarith
  have h' : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  have w : (k:ℝ)*m = h := by exact_mod_cast width
  have v : (s:ℝ)*m = j := by exact_mod_cast size
  let z := (n:ℝ)^((π.numCycles:ℝ)*m/h)
  have zp : 1 ≤ z := Real.one_le_rpow np (by positivity)
  have pow : z^k = (n:ℝ)^π.numCycles := by
    unfold z
    rw [← Real.rpow_mul_natCast np'.le,← Real.rpow_natCast]
    congr 1
    field_simp
    linarith only [congrArg (fun x => (π.numCycles:ℝ)*x) w]
  obtain ⟨β,fc,de,τ,γ,fγ,dγ,ψ,hτ,hψ,cap⟩ :=
    swap_count cyc card short free len size width sk zp pow
  have coarse : twistedTrace ν χ ≤ ((m*(t:ℝ)+1)*z)^s * (twistedTrace ν τ + twistedTrace ν ψ) := by
    unfold twistedTrace
    rw [← Law.ex_add,← Law.ex_const_mul]
    exact ν.ex_mono cap
  have p := (twistedTrace_le pd τ).trans ((pd.fixedTuples_mono hτ.le tn).trans mix)
  have q := (twistedTrace_le pd ψ).trans ((pd.fixedTuples_mono hψ.le tn).trans mix)
  apply (pow_le_pow_left₀ (twistedTrace_nonneg χ)
    (coarse.trans (mul_le_mul_of_nonneg_left (by linarith only [p,q] :
      twistedTrace ν τ + twistedTrace ν ψ ≤ 4) (by positivity))) 2).trans
  have id : z^(2*s) = ((n:ℝ)^(2*j/(h:ℝ)))^π.numCycles := by
    unfold z
    rw [← Real.rpow_mul_natCast np'.le,← Real.rpow_mul_natCast np'.le]
    congr 1
    push_cast
    rw [← v]
    ring
  rw [← id, Nat.mul_comm 2 s, pow_mul, pow_mul,mul_pow _ _ s]
  exact le_of_eq (by ring)

end Diameter250.Shuffle
