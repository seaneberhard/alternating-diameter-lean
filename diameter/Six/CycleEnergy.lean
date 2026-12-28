import Six.CycleTheorem

/-!
# A potential for new permutations

Paper.tex, lines 226–239. If x carries z to a different old orbit,
at least one of z and xz has doubled its orbit size.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Six.CycleEnergy
variable {n : ℕ} {H K : Subgroup (A n)} {x y : A n}

def orbit (H : Subgroup (A n)) (z : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun a => ∃ g ∈ H, g.val z = a)

@[simp] theorem mem_orbit (H : Subgroup (A n)) (z t : Fin n) :
    t ∈ orbit H z ↔ ∃ g ∈ H, g.val z = t := by
  classical
  simp [orbit]

def entropy (H : Subgroup (A n)) (z : Fin n) := log ((orbit H z).card:ℝ)
def energy (H : Subgroup (A n)) := ∑ z, entropy H z

lemma pos (H : Subgroup (A n)) (z : Fin n) : 1 ≤ ((orbit H z).card:ℝ) :=
  Nat.one_le_cast.mpr (card_pos.mpr ⟨z,(mem_orbit _ _ _).mpr ⟨1,H.one_mem,rfl⟩⟩)

lemma bounds (H : Subgroup (A n)) : 0 ≤ energy H ∧ energy H ≤ n*log (n:ℝ) := by
  refine ⟨sum_nonneg (fun z _ => log_nonneg (pos H z)),?_⟩
  have up (z : Fin n) (_ : z ∈ univ) : entropy H z ≤ log (n:ℝ) :=
    log_le_log (zero_lt_one.trans_le (pos H z))
      (by exact_mod_cast (show (orbit H z).card ≤ n by simpa using card_le_univ (orbit H z)))
  simpa [energy] using sum_le_sum up

lemma inc (le : H ≤ K) (z : Fin n) : orbit H z ⊆ orbit K z := by
  intro t ht
  obtain ⟨g,hg,e⟩ := (mem_orbit _ _ _).mp ht
  exact (mem_orbit _ _ _).mpr ⟨g,le hg,e⟩

lemma transport (hx : x ∈ K) (z : Fin n) : orbit K (x.val z) = orbit K z := by
  ext t
  rw [mem_orbit,mem_orbit]
  constructor
  · rintro ⟨g,hg,rfl⟩; exact ⟨g*x,K.mul_mem hg hx,rfl⟩
  rintro ⟨g,hg,rfl⟩
  exact ⟨g*x⁻¹,K.mul_mem hg (K.inv_mem hx),by simp⟩

lemma gain (le : H ≤ K) (hx : x ∈ K) (z : Fin n) (out : x.val z ∉ orbit H z) :
    1 ≤ 2*(entropy K z - entropy H z) +
      2*(entropy K (x.val z) - entropy H (x.val z)) := by
  have dis : Disjoint (orbit H z) (orbit H (x.val z)) := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨g,hg,he⟩ := (mem_orbit _ _ _).mp ht
    obtain ⟨k,hk,hk'⟩ := (mem_orbit _ _ _).mp hu
    apply out
    exact (mem_orbit _ _ _).mpr ⟨k⁻¹*g,H.mul_mem (H.inv_mem hk) hg,
      k.val.symm_apply_eq.mpr (he.trans hk'.symm)⟩
  have sub := union_subset (inc le z) ((inc le (x.val z)).trans (transport hx z).subset)
  have size := card_le_card sub
  rw [card_union_of_disjoint dis] at size
  have step {a b : Fin n} (h : 2*(orbit H a).card ≤ (orbit K a).card) :
      1 ≤ 2*(entropy K a - entropy H a) + 2*(entropy K b - entropy H b) := by
    have e := log_le_log (mul_pos (by norm_num : (0:ℝ)<2) (zero_lt_one.trans_le (pos H a)))
      (show 2*((orbit H a).card:ℝ) ≤ (orbit K a).card by exact_mod_cast h)
    rw [log_mul (by norm_num) (zero_lt_one.trans_le (pos H a)).ne'] at e
    have l := log_le_log (zero_lt_one.trans_le (pos H b)) (Nat.cast_le.mpr (card_le_card (inc le b)))
    unfold entropy
    linarith only [e,l,half_le_log_two]
  rcases le_total (orbit H z).card (orbit H (x.val z)).card with h|h
  · exact step (by omega)
  rw [add_comm]
  exact step (by rw [transport hx]; omega)

def changes (H : Subgroup (A n)) (x : A n) :=
  univ.filter (fun z => x.val z ∉ orbit H z)

lemma charge (le : H ≤ K) (hx : x ∈ K) :
    ((changes H x).card:ℝ) ≤ 4*(energy K-energy H) := by
  let g (z : Fin n) := 2*(entropy K z - entropy H z)
  have nn (z) : 0 ≤ g z := mul_nonneg (by norm_num)
    (sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le (pos H z))
      (Nat.cast_le.mpr (card_le_card (inc le z)))))
  have h := sum_le_sum (s:=changes H x) (fun z hz => gain le hx z (mem_filter.mp hz).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => add_nonneg (nn i) (nn (x.val i)))).trans_eq ?_)
  change ∑ z, (g z + g (x.val z)) = _
  rw [sum_add_distrib,Equiv.sum_comp x.val g]
  unfold g energy
  rw [←mul_sum,sum_sub_distrib]
  ring

end Six.CycleEnergy
end
