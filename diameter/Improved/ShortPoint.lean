import Improved.SmallLists

/-!
# Few alternatives for most points by averaging over the relabellings
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def alternatives (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (x : Fin n) :=
  (imagesAt S r T x).erase x

def trusted (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (c : ℝ) :=
  univ.filter fun x => ((alternatives S r T x).card:ℝ) ≤ c

@[simp] lemma in_alt : y ∈ alternatives S r T x ↔ y ≠ x ∧ y ∈ imagesAt S r T x :=
  mem_erase

@[simp] lemma in_trust : x ∈ trusted S r T c ↔ ((alternatives S r T x).card:ℝ) ≤ c := by
  simp [trusted]

lemma Allowed.in_alt (hg : Allowed S r T g) (move : g.val x ≠ x) :
    g.val x ∈ alternatives S r T x := mem_erase.mpr ⟨move,hg.image x⟩

lemma trusted_mono (hc : a ≤ b) : trusted S r T a ⊆ trusted S r T b :=
  fun _ h => in_trust.mpr ((in_trust.mp h).trans hc)

variable {Ω : Type} {E : Finset Ω}

lemma few_bad (ν : Babai.Law E) (p : Ω → Prop) (J : Ω → Finset (Fin n))
    (hc : 0 < c) (rare : ν.prob (fun v => ¬ p v) ≤ 1/10000)
    (pair : ∀ y, ν.prob (fun v => p v ∧ y ∈ J v) ≤ c/n/10000) :
    ν.prob (fun v => ¬ ((J v).card:ℝ) ≤ c) ≤ 1/1000 := by
  have q : ν.mean (fun v => ((univ.filter fun y => p v ∧ y ∈ J v).card:ℝ)) ≤
      n*(c/n/10000) := by
    rw [ν.mean_count univ (fun y v => p v ∧ y ∈ J v)]
    simpa only [card_univ,Fintype.card_fin] using sum_real_upper univ
      (f:=fun y => ν.prob (fun v => p v ∧ y ∈ J v)) (fun y _ => pair y)
  have u := ν.markov (P:=fun v => p v ∧ ¬ ((J v).card:ℝ) ≤ c) (r:=c)
    (fun v _ => Nat.cast_nonneg (α:=ℝ) (univ.filter fun y => p v ∧ y ∈ J v).card)
    (fun v _ h => by simpa [h.1] using (not_le.mp h.2).le)
  have z : (n:ℝ)*(c/n/10000) ≤ c*(1/10000) := by
    by_cases hn : (n:ℝ) = 0
    · rw [hn,zero_mul];positivity
    exact le_of_eq (by field_simp)
  have b := le_of_mul_le_mul_left (u.trans (q.trans z)) hc
  refine (ν.split_le (P:=fun v => ¬ p v) (Q:=fun v => p v ∧ ¬ ((J v).card:ℝ) ≤ c)
    (fun v _ a => or_iff_not_imp_left.mpr (fun k => ⟨not_not.mp k,a⟩))).trans ?_
  linarith only [b,rare]

lemma most_points (ν : Babai.Law E) (J : Ω → Finset (Fin n))
    (e : ∀ x, ν.prob (fun v => x ∉ J v) ≤ 1/1000) :
    ∃ v ∈ E, (99/100:ℝ)*n ≤ (J v).card := by
  obtain ⟨v,hv,b⟩ := exists_max_image _ (fun v => ((J v).card:ℝ)) ν.nonempty
  refine ⟨v,hv,le_trans ?_ (ν.cap _ _ b)⟩
  have q : ν.mean (fun w => ((J w).card:ℝ)) = ∑ x, ν.prob (fun w => x ∈ J w) := by
    simpa only [filter_mem_eq_inter,univ_inter] using
      ν.mean_count univ (fun x w => x ∈ J w)
  rw [q]
  rw [mul_comm]
  have u : ((univ:Finset (Fin n)).card:ℝ) = n := by simp
  rw [← u]
  apply sum_real_lower
  intro x _
  have h := e x
  rw [ν.complement (fun v => x ∈ J v)] at h
  linarith only [h]

end Diameter250.Initial.Duo
