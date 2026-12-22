import Reduction.Windows

/-! Section 5. Copies of an arbitrary prescribed action on a tuple.
The same commuting set in radius 2r counts every pattern, with a loss
of exactly the discrepancy between the volume and the tuple count. -/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Reading
open Boot

variable {n k : ℕ} {S : Finset (A n)} {r R Δ η : ℝ} {a w : A n}
  {M : Finset (Tuples n k)} {pat : Fin k → Fin k}

/-- The additive one in the volume discrepancy really is enough. -/
theorem logDescSharp (hk : 1 ≤ k) (room : 2*k*k ≤ n) :
    k*log (n : ℝ)-1 ≤ log (n.descFactorial k : ℝ) := by
  have h2 : 2*k ≤ n := (Nat.le_mul_of_pos_right _ hk).trans room
  have a0 : 0 < (n:ℝ) - k := sub_pos.mpr (by exact_mod_cast (by omega : k < n))
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have cmp : (n:ℝ) - k ≤ ((n+1-k:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n+1), Nat.cast_add, Nat.cast_one]
    linarith
  have pow : ((n:ℝ)-k)^k ≤ (n.descFactorial k:ℝ) :=
    (pow_le_pow_left₀ a0.le cmp k).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial n k)
  have low := Real.log_le_log (pow_pos a0 k) pow
  rw [Real.log_pow] at low
  have loss := Real.log_le_sub_one_of_pos (div_pos n0 a0)
  rw [Real.log_div n0.ne' a0.ne'] at loss
  have frac : (n:ℝ) / (n-k:ℝ) - 1 = k / (n-k:ℝ) := by
    rw [sub_eq_iff_eq_add, div_eq_iff a0.ne', add_mul, div_mul_cancel₀ _ a0.ne']
    ring
  rw [frac] at loss
  have room' : (2:ℝ)*k*k ≤ n := by exact_mod_cast room
  have h2' : (2:ℝ)*k ≤ n := by exact_mod_cast h2
  have cost : (k:ℝ) * ((n:ℝ).log - ((n:ℝ)-k).log) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg k)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ a0]
    linarith only [room', h2']
  linarith only [cost, low]

/-- Convert a bound from counting all tuple transports to the exact loss
in the volume estimate. -/
private lemma cardGap (l : Level S r k)
    (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    {u v : ℕ} (h : u * n.descFactorial k ≤ (ball S (8*r)).card * v) :
    (u:ℝ) ≤ v * exp Δ := by
  have fits := l.1
  have hd : 0 < (n.descFactorial k:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have b := Real.exp_le_exp.mpr small
  unfold volume at b
  rw [Real.exp_log (Vtlean.NonVN.card_pos _ _), Real.exp_add, Real.exp_log hd] at b
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ ((ball S (8*r)).card:ℝ) * v := by exact_mod_cast h
    _ ≤ _ := (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg v)).trans_eq (by ring)

/-- Every family with a common restriction to a k-tuple is small. -/
theorem commonCopyBound {Y : Finset (A n)} (hr : 0 ≤ r) (l : Level S r k)
    (hk : 1 ≤ k) (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    (x : Tuples n k) (sub : Y ⊆ ball S (3*r)) (ne : Y.Nonempty)
    (eq : ∀ g ∈ Y, ∀ v ∈ Y, ∀ i, g.val (x i) = v.val (x i)) :
    (Y.card : ℝ) ≤ exp Δ := by
  let T := univ.map x
  have ht : T.card = k := by simp [T]
  have agree (g) (hg : g ∈ Y) (v) (hv : v ∈ Y) (z) (hz : z ∈ T) : g.val z = v.val z := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    exact eq g hg v hv i
  have m := common_mul hr (by positivity) l (hk.trans ht.symm.le) ht.le sub ne agree
  rw [ht] at m
  have u := m.trans (card_le_card (ball_mono (by linarith : r + 3*r ≤ 8*r)))
  simpa using cardGap l small (v := 1) (u := Y.card) (by rw [mul_one]; exact u)

/-- The two bounds use the same commuters for every nonempty pattern.
No group action on the collection of copies is assumed. -/
theorem copyBounds (hr : 0 ≤ r) (l : Level S r k) (hk : 1 ≤ k)
    (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    (ha : a ∈ ball S r) (mne : M.Nonempty)
    (mc : ∀ x, x ∈ M ↔ ∀ i, a.val (x i) = x (pat i)) :
    (M.card : ℝ)*exp (-Δ) ≤ (commuters S (2*r) a).card ∧
      ((commuters S (2*r) a).card : ℝ) ≤ M.card*exp Δ := by
  obtain ⟨x,hx⟩ := mne
  let Y := commuters S (2*r) a
  constructor
  · choose f hf ef using l.transport hk x
    let c (z : Tuples n k) := (f z)⁻¹ * a * f z
    have agree (z) (hz : z ∈ M) (i : Fin k) : (c z).val (x i) = x (pat i) := by
      have e (j : Fin k) : (f z).val (x j) = z j :=
        congrArg (fun t : Tuples n k => t j) (ef z)
      change (f z).val.symm (a.val ((f z).val (x i))) = x (pat i)
      rw [e, (mc z).mp hz, ← e (pat i), Equiv.symm_apply_apply]
    have sub : M.image c ⊆ ball S (3*r) := by
      intro v hv
      obtain ⟨z,_,rfl⟩ := mem_image.mp hv
      exact conjugate_sub hr ha (mem_image.mpr ⟨f z,hf z,rfl⟩)
    have cnt := commonCopyBound hr l hk small x sub ((show M.Nonempty from ⟨x,hx⟩).image c) (by
      intro v hv g hg i
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact (agree y hy i).trans (agree z hz i).symm)
    obtain ⟨V,_,⟨z,hz⟩,same,size⟩ := bulk (show M.Nonempty from ⟨x,hx⟩) c
    have cost : V.card ≤ Y.card := by
      apply card_le_card_of_injOn (fun y => f y * (f z)⁻¹)
      · intro y hy
        apply mem_commuters.mpr
        rw [two_mul]
        exact ⟨mem_ball_mul hr hr (hf y) (mem_ball_inv (hf z)),
          commute_of_same_conjugate (same y hy z hz)⟩
      intro y _ t _ h
      have e : f y = f t := mul_right_cancel h
      exact (ef y).symm.trans ((congrArg (fun g : A n => g • x) e).trans (ef t))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos Δ)]
    calc
      _ ≤ (Y.card:ℝ) * (M.image c).card := by
        exact_mod_cast size.trans (Nat.mul_le_mul_right _ cost)
      _ ≤ _ := mul_le_mul_of_nonneg_left cnt (Nat.cast_nonneg Y.card)
  · let f (g : A n) := g • x
    obtain ⟨V,sub,ne,same,size⟩ := bulk (commuters_ne S (2*r) a) f
    have maps : Y.image f ⊆ M := by
      intro v hv
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
      apply (mc _).mpr
      intro i
      have e := congrArg (fun z : A n => z.val (x i)) (mem_commuters.mp hg).2
      change g.val (a.val (x i)) = a.val (g.val (x i)) at e
      exact e.symm.trans (congrArg g.val ((mc x).mp hx i))
    have sub' : V ⊆ ball S (3*r) :=
      fun _ hv => ball_mono (by linarith : 2*r ≤ 3*r) (mem_commuters.mp (sub hv)).1
    have cnt := commonCopyBound hr l hk small x sub' ne (by
      intro g hg v hv i
      exact congrArg (fun z : Tuples n k => z i) (same g hg v hv))
    calc
      _ ≤ (V.card:ℝ) * M.card := by
        exact_mod_cast size.trans (Nat.mul_le_mul_left _ (card_le_card maps))
      _ ≤ _ := (mul_le_mul_of_nonneg_right cnt (Nat.cast_nonneg M.card)).trans_eq (mul_comm _ _)

/-- The identity pattern has one copy for each ordered selection of
k distinct fixed letters. -/
theorem fixedCopyBounds (hr : 0 ≤ r) (l : Level S r k) (hk : 1 ≤ k)
    (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    (ha : a ∈ ball S r) (fits : k ≤ (fixed a).card) :
    ((fixed a).card.descFactorial k : ℝ)*exp (-Δ) ≤ (commuters S (2*r) a).card ∧
      ((commuters S (2*r) a).card : ℝ) ≤ (fixed a).card.descFactorial k * exp Δ := by
  let D := univ.map (inLabels k (fixed a))
  have hc : D.card = (fixed a).card.descFactorial k := by
    simp only [D,card_map,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
  have ne : D.Nonempty := Finset.card_pos.mp (hc.symm ▸ Nat.descFactorial_pos.mpr fits)
  rw [← hc]
  refine copyBounds (pat := id) hr l hk small ha ne ?_
  intro x
  constructor
  · intro hx
    obtain ⟨z,_,rfl⟩ := mem_map.mp hx
    exact fun i => mem_fixed.mp (z i).property
  intro h
  let y : Fin k ↪ ↥(fixed a) :=
    ⟨fun i => ⟨x i, mem_fixed.mpr (h i)⟩, fun _ _ e => x.injective (congrArg Subtype.val e)⟩
  exact mem_map.mpr ⟨y,mem_univ _,Function.Embedding.ext (fun _ => rfl)⟩

/-- A single letter determines the restriction of a commuter to a cycle.
Disjoint windows of four letters give the precise ceiling in §5. -/
theorem fourCycleBound (hr : 0 ≤ r) (l : Level S r k) (hk : 1 ≤ k)
    (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    (large : 4*k < (moved (a^6)).card) :
    ((commuters S (2*r) a).card : ℝ) ≤ (n:ℝ)^((k+3)/4) * exp Δ := by
  let Y := commuters S (2*r) a
  have comm (v) (hv : v ∈ Y) := (mem_commuters.mp hv).2
  obtain ⟨T,ht,sz⟩ := build_windows (i := (k+3)/4) (U := ∅) comm four_window large
    (by simp) (by simp; omega)
  have z : rank T Y ≤ n^((k+3)/4) := by
    have h := rank_le (∅ : Finset (Fin n)) Y
    rw [card_empty, pow_zero] at h
    exact sz.trans ((Nat.mul_le_mul_right _ h).trans_eq (one_mul _))
  have h := rank_mul hr (s := 2*r) (by positivity) l (hk.trans ht.symm.le) ht.le
    (Y := Y) (fun _ hv => (mem_commuters.mp hv).1) (commuters_ne _ _ _)
  rw [ht] at h
  have c := card_le_card (ball_mono (S := S) (by linarith : r+2*r ≤ 8*r))
  have b := cardGap l small (h.trans (Nat.mul_le_mul c z))
  rw [Nat.cast_pow] at b
  exact b

/-- With the high-order word already paid for, a volume failure forces
a nontrivial small support. The same radius enlargement works at every
later level, and the gain is uniform in the original word radius. -/
theorem highOrderGain (hr : 0 ≤ r) (hR : 6*(n:ℝ)*r ≤ R) (l : Level S R k)
    (hk : 16 ≤ k) (hl : 30 ≤ log (n:ℝ)) (room : 4*k*k ≤ n)
    (hw : w ∈ ball S r) (ho : n^2 < orderOf w) (hη : η ≤ 1/100) :
    (∃ z ∈ ball S R, z ≠ 1 ∧ 4*(moved z).card ≤ n) ∨
      k*log (n:ℝ)+η*k*log (n:ℝ) ≤ volume S (8*R) := by
  have hkn : 16*k ≤ n := by
    have p := Nat.mul_le_mul_left (4*k) hk
    omega
  have hn : 0 < n := by omega
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  obtain ⟨j,hj,bj,size⟩ := max_power w hn
  let g := w^j
  have pay (i : ℕ) (hi : i ≤ 6*n) : w^i ∈ ball S R :=
    ball_mono ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ 6*n) hr).trans hR)
      (mem_ball_pow hr hw)
  have hg : g ∈ ball S R := pay j (by omega)
  have hg6 : g^6 ∈ ball S R := by
    unfold g
    rw [← pow_mul]
    exact pay _ (by omega)
  have ne : g^6 ≠ 1 := by
    unfold g
    rw [← pow_mul]
    have h : j*6 ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul bj (by omega)
    exact pow_ne_one_of_lt_orderOf (by omega) (h.trans_lt ho)
  rcases le_or_gt (4*(moved (g^6)).card) n with little|many
  · exact .inl ⟨_,hg6,ne,little⟩
  right
  by_contra! low
  let E := η*k*log (n:ℝ)+1
  have small : volume S (8*R) ≤ log (n.descFactorial k:ℝ) + E := by
    unfold E
    have aux : 2*k*k ≤ n := (Nat.mul_le_mul_right k (by omega : 2*k ≤ 4*k)).trans room
    linarith only [low,logDescSharp (by omega : 1 ≤ k) aux]
  change log (n:ℝ) ≤ 2*log ((fixed g).card:ℝ) at size
  have fp : 0 < (fixed g).card := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.cast_zero,Real.log_zero] at size
    linarith only [hl,size])
  have bound : n ≤ (fixed g).card^2 := by
    have u : (n:ℝ) ≤ ((fixed g).card:ℝ)^2 := by
      rw [← log_le_log_iff n0 (by positivity),Real.log_pow,Nat.cast_ofNat]
      exact size
    exact_mod_cast u
  have fits : 2*k ≤ (fixed g).card := by
    by_contra! h
    have u := Nat.mul_lt_mul_of_lt_of_lt h h
    rw [sq] at bound
    nlinarith only [u,bound,room]
  have bot := (fixedCopyBounds hR0 l (by omega) small hg (by omega)).1
  have top := fourCycleBound hR0 l (by omega) small
    (by omega : 4*k < (moved (g^6)).card)
  have dp : 0 < ((fixed g).card.descFactorial k:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have comp := log_le_log (mul_pos dp (exp_pos (-E))) (bot.trans top)
  rw [log_mul dp.ne' (exp_pos _).ne',log_exp,
    log_mul (pow_pos n0 _).ne' (exp_pos _).ne',log_exp,log_pow] at comp
  have t : 16 * (((k+3)/4:ℕ):ℝ) ≤ 5 * k := by
    exact_mod_cast (by omega : 16*((k+3)/4) ≤ 5*k)
  have kp : (16:ℝ) ≤ k := by exact_mod_cast hk
  have kn : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have lp : 0 ≤ log (n:ℝ) := by linarith only [hl]
  have hcost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη kn) lp
  unfold E at comp
  linarith only [comp,log_desc (by omega : 0 < k) fits,
    mul_le_mul_of_nonneg_left size kn,mul_le_mul_of_nonneg_right t lp,
    hcost,mul_le_mul_of_nonneg_left hl kn,kp]

end Babai.Alt.Reading
end

