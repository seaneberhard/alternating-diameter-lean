import Formation.Step39

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/AmplifyPower.lean -/
/-!
The middle law for amplification, paper.tex 1248–1259 and 1517–1521.
Reversing the two symmetric factors gives the adjoint on the tuple space.
Consequently the same bound holds on centred vectors in both directions.
-/
namespace Six.AmplifyPower

open GroupDiameter Babai.Alt RouteExitKernel RouteExitKernel.RandomPrefix

section Action

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {μ C : Law G} {a : ℝ}

theorem reversible (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) : PowerBase.Symm μ := by
  intro f
  rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => μ.mass g * f g)]
  simp only [Equiv.inv_apply, hμ]

omit [Fintype G] [Fintype X] in
theorem act_mul (μ C : Law G) (f : X → ℝ) :
    (asMean (μ*C)).act f = (asMean C).act ((asMean μ).act f) := by
  funext x
  change (μ*C).ex (fun g => f (g • x)) = C.ex (fun g => μ.ex (fun b => f (b • g • x)))
  change μ.ex (fun b => C.ex (fun g => f ((b*g) • x))) = _
  simp only [mul_smul]
  exact μ.ex_comm C (fun b g => f (b • g • x))

theorem adjoint (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (f g : X → ℝ) :
    Babai.pairing f ((asMean (μ*C)).act g) =
      Babai.pairing ((asMean (C*μ)).act f) g := by
  rw [act_mul, act_mul,
    BuildWalk.self_adjoint (w := asMean C) (fun _ => rfl) (reversible hC),
    BuildWalk.self_adjoint (w := asMean μ) (fun _ => rfl) (reversible hμ)]

theorem reverse_damps (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (ha : 0 ≤ a) (hd : (asMean (μ*C)).Damps X a) :
    (asMean (C*μ)).Damps X a := by
  intro f hf
  let g := (asMean (C*μ)).act f
  have hg : Babai.centered g := (asMean (C*μ)).act_centered hf
  have cs := Babai.pairing_sq f ((asMean (μ*C)).act g)
  rw [adjoint hμ hC] at cs
  change Babai.pairing g g ^ 2 ≤ _ at cs
  rw [Babai.pairing_self] at cs
  have bound := cs.trans (mul_le_mul_of_nonneg_left (hd _ hg) (Babai.energy_nonneg f))
  change Babai.energy g ≤ a * Babai.energy f
  rcases (Babai.energy_nonneg g).eq_or_lt with h|h
  · exact h.ge.trans (mul_nonneg ha (Babai.energy_nonneg f))
  · apply le_of_mul_le_mul_right _ h
    linarith only [bound]

/-- Each copy of the middle law contributes two factors to the squared
contraction estimate. The exponent zero gives the identity. -/
theorem middle (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (ha : 0 ≤ a) (hd : (asMean (μ*C)).Damps X a) (h : ℕ) :
    (asMean (((μ*C)*(C*μ))^h)).Damps X (a^(2*h)) := by
  have step : (asMean ((μ*C)*(C*μ))).Damps X (a^2) := by
    intro f hf
    rw [act_mul, sq, mul_assoc]
    exact ((reverse_damps hμ hC ha hd) _ ((asMean (μ*C)).act_centered hf)).trans
      (mul_le_mul_of_nonneg_left (hd _ hf) ha)
  rw [← RouteExit.steps_eq_pow, pow_mul]
  exact PowerRepeat.repeat_damps (sq_nonneg _) step h

end Action

variable {n t k : ℕ} {μ C : Law (A n)} {a γ : ℝ}

theorem damps (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (ha : 0 ≤ a) (hd : (asMean (μ*C)).Damps (Tuples n t) a) (h : ℕ) :
    (asMean (((μ*C)*(C*μ))^h)).Damps (Tuples n t) (a^(2*h)) :=
  middle hμ hC ha hd h

theorem damps_rate (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (hd : (asMean (μ*C)).Damps (Tuples n t) (rate n k γ)) (h : ℕ) :
    (asMean (((μ*C)*(C*μ))^h)).Damps (Tuples n t) ((rate n k γ)^(2*h)) :=
  damps hμ hC (by unfold rate; positivity) hd h

end Six.AmplifyPower
end

section
/- Six/AmplifyAccuracy.lean -/
/-! Restoring tuple accuracy after promotion. See paper.tex, lines 1246–1259
and 1517–1537. The two copies of the old walk bound the row and column
norms at the new tuple length. Only the middle walk needs to damp there. -/

noncomputable section
namespace Six.AmplifyAccuracy
open Real Finset GroupDiameter Babai.Alt RouteExitKernel.RandomPrefix
open Babai (pairing energy centered energy_nonneg pairing_sq)

section Sandwich
variable {G X : Type*} [Group G] [MulAction G X]

variable [Fintype X]

private theorem energy_le_cap {f : X → ℝ} {B : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ B) (hs : ∑ x, f x = 1) :
    energy f ≤ B := by
  calc
    energy f ≤ ∑ x, B * f x := sum_le_sum fun x _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hb x) (hf x)
    _ = B := by rw [← mul_sum, hs, mul_one]

private theorem centered_column [Nonempty X] {f : X → ℝ} (hs : ∑ x, f x = 1) :
    let q := (Fintype.card X : ℝ)⁻¹
    centered (fun x => f x - q) ∧ energy (fun x => f x - q) ≤ energy f := by
  let q := (Fintype.card X : ℝ)⁻¹
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : (Fintype.card X : ℝ) * q = 1 := mul_inv_cancel₀ hp.ne'
  constructor
  · change ∑ x, (f x - q) = 0
    rw [sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul, he, sub_self]
  · change ∑ x, (f x - q)^2 ≤ ∑ x, f x ^ 2
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hs,
      sum_const, card_univ, nsmul_eq_mul]
    have hq : 0 ≤ q := inv_nonneg.mpr hp.le
    linarith only [hq, congrArg (· * q) he]

/-- The end kernels may be nonsymmetric. Their entries are bounded by B,
so Cauchy–Schwarz costs only B in absolute entry error. -/
theorem sandwich {μ ν : Law G} {a B : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hcap : ∀ x y : X, μ.pr (fun g => g • x = y) ≤ B)
    (hd : (asMean ν).Damps X (a^2)) :
    (asMean (μ * ν * μ)).Mixes X ((Fintype.card X : ℝ) * B * a) := by
  classical
  apply Babai.Law.mixes_iff.mpr
  intro x y
  have : Nonempty X := ⟨x⟩
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let q := (Fintype.card X : ℝ)⁻¹
  let p (u v : X) := (asMean μ).mean (fun g => if g • u = v then 1 else 0)
  have pe (u v : X) : p u v = μ.pr (fun g => g • u = v) := (μ.pr_eq _).symm
  have pos (u v : X) : 0 ≤ p u v := (pe u v).symm ▸ μ.pr_nonneg _
  have cap (u v : X) : p u v ≤ B := (pe u v).symm ▸ hcap u v
  have rowsum : ∑ v, p x v = 1 := by
    simp_rw [pe]
    exact (μ.map (fun g => g • x)).sum_pr
  have colsum : ∑ u, p u y = 1 := by
    change ∑ u, (asMean μ).act (fun v => if v = y then 1 else 0) u = 1
    rw [Babai.Law.act_sum]
    simp
  have hr := energy_le_cap (pos x) (cap x) rowsum
  have hc := energy_le_cap (fun u => pos u y) (fun u => cap u y) colsum
  let f := fun u => p u y - q
  obtain ⟨hf, hE⟩ := centered_column colsum
  have hmid : energy ((asMean ν).act f) ≤ a^2 * B :=
    (hd f hf).trans (mul_le_mul_of_nonneg_left (hE.trans hc) (sq_nonneg _))
  have hpair : |pairing (p x) ((asMean ν).act f)| ≤ B * a := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    exact (pairing_sq _ _).trans ((mul_le_mul hr hmid (energy_nonneg _) hB).trans_eq
      (by ring))
  let point := fun v => (if v = y then (1:ℝ) else 0) - q
  have first : (asMean μ).act point = f := by
    funext u
    unfold Babai.Law.act point
    rw [Babai.Law.mean_sub, Babai.Law.const]
  have end_eq : (asMean (μ * ν * μ)).act point x =
      (asMean (μ * ν * μ)).mean (fun g => if g • x = y then 1 else 0) - q := by
    unfold Babai.Law.act point
    rw [Babai.Law.mean_sub, Babai.Law.const]
  rw [← end_eq, AmplifyPower.act_mul, AmplifyPower.act_mul, first, Babai.Law.act_matrix]
  exact hpair.trans_eq (by field_simp)

end Sandwich

variable {n k t : ℕ} {μ C : Law (A n)} {γ : ℝ}

/-- Keep just the first k prescriptions of the t prescribed images. -/
theorem entry (hk : k ≤ t) (ht : t + 2 ≤ n)
    (mix : (asMean μ).Mixes (Tuples n k) ((n:ℝ)^(-0.105*(k:ℝ))))
    (x y : Tuples n t) :
    μ.pr (fun g => g • x = y) ≤ 2 / (n.descFactorial k : ℝ) := by
  classical
  have hn : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have he : (n:ℝ)^(-0.105*(k:ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hn
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  let P := MulActionHom.embMap (A n) (Fin n) (Fin.castLEEmb hk)
  have hle : μ.pr (fun g => g • x = y) ≤ μ.pr (fun g => g • P x = P y) := by
    apply μ.pr_mono
    intro g hg
    rw [← P.map_smul, hg]
  refine hle.trans ?_
  have hu := (abs_le.mp (Babai.Law.mixes_iff.mp (mix.weaken he) (P x) (P y))).2
  rw [Law.pr_eq]
  change (asMean μ).mean (fun g => if g • P x = P y then 1 else 0) ≤ _
  rw [tuple_card, one_mul] at hu
  rw [div_eq_mul_inv, two_mul]
  exact sub_le_iff_le_add.mp hu

/-- The factorial ratio counts the choices of the t-k remaining images. -/
theorem price {u : ℕ} (hk : k ≤ t) (ht : t + 2 ≤ n) (γ : ℝ) (h : ℕ) :
    (Fintype.card (Tuples n t) : ℝ) * (2 / (n.descFactorial k : ℝ)) *
      ((n:ℝ)^(-γ*(u:ℝ)))^h ≤ 2 * (n:ℝ)^((t:ℝ)-k-γ*u*h) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk' : 0 < (n.descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hfac : ((n-k).descFactorial (t-k) : ℝ) ≤ (n:ℝ)^(t-k) := by
    exact_mod_cast (Nat.descFactorial_le_pow (n-k) (t-k)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  rw [tuple_card, ← Nat.descFactorial_mul_descFactorial hk, Nat.cast_mul]
  rw [show (t:ℝ)-k-γ*u*h = ((t-k : ℕ) : ℝ) + (-γ*(u:ℝ))*(h:ℝ) by
    rw [Nat.cast_sub hk]; ring, Real.rpow_add hn, Real.rpow_natCast,
    Real.rpow_mul_natCast hn.le (-γ*(u:ℝ)) h, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  convert mul_le_mul_of_nonneg_left hfac (by norm_num : (0:ℝ) ≤ 2) using 1
  field_simp

/-- The amplified law in the symmetric construction. The exponent counts
the h pairs of forward and reversed steps. -/
theorem bound {u : ℕ} (hk : k ≤ t) (ht : t + 2 ≤ n)
    (hμ : ∀ b, μ.mass b⁻¹ = μ.mass b) (hC : ∀ b, C.mass b⁻¹ = C.mass b)
    (mix : (asMean μ).Mixes (Tuples n k) ((n:ℝ)^(-0.105*(k:ℝ))))
    (hd : (asMean (μ*C)).Damps (Tuples n t) (rate n u γ)) (h : ℕ) :
    (asMean (μ * (((μ*C)*(C*μ))^h) * μ)).Mixes (Tuples n t)
      (2 * (n:ℝ)^((t:ℝ)-k-γ*u*h)) := by
  have hm := AmplifyPower.damps_rate hμ hC hd h
  have hr : rate n u γ = (n:ℝ)^(-γ*(u:ℝ)) := by
    rw [rate, neg_mul, Real.rpow_neg (by positivity)]
  rw [hr, Nat.mul_comm 2 h, pow_mul] at hm
  exact (sandwich (by positivity) (by positivity) (entry hk ht mix) hm).weaken
    (price (u:=u) hk ht γ h)

end Six.AmplifyAccuracy
end
end

/-!
# Graded mixing from the squared column norm
-/

noncomputable section
namespace Six.Column
open Real Finset GroupDiameter Babai.Alt Diameter250
open RouteExitKernel RouteExitKernel.RandomPrefix
open Babai (pairing energy centered energy_nonneg pairing_sq)
open scoped Classical
section Profile
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X] [DecidableEq X]
  {μ : Law G} {a : ℝ}

def basic (x : X) : X → ℝ := fun y => (if y = x then 1 else 0) - (Fintype.card X : ℝ)⁻¹

theorem zero (x : X) : centered (basic x) := by
  have : Nonempty X := ⟨x⟩
  have pos : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold centered basic
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ pos.ne']
  simp

theorem evaluation (x : X) (f : X → ℝ) (hf : centered f) :
    pairing (basic x) f = f x := by
  unfold pairing basic
  simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,← mul_sum]
  rw [show ∑ y, f y = 0 from hf]
  simp

def entry (μ : Law G) (x y : X) := (asMean μ).mean (fun g => if g • x = y then 1 else 0)

omit [Fintype G] in
theorem action (μ : Law G) (x y : X) :
    (asMean μ).act (basic y) x = entry μ x y - (Fintype.card X:ℝ)⁻¹ := by
  unfold Babai.Law.act basic entry
  rw [Babai.Law.mean_sub,Babai.Law.const]

theorem paired (sym : ∀ g, μ.mass g⁻¹ = μ.mass g) (x y : X) :
    pairing ((asMean μ).act (basic x)) ((asMean μ).act (basic y)) =
      entry (μ^2) x y - (Fintype.card X:ℝ)⁻¹ := by
  rw [← action,← evaluation x _ ((asMean (μ^2)).act_centered (zero y)),sq,
    AmplifyPower.act_mul,BuildWalk.self_adjoint (w := asMean μ) (fun _ => rfl)
      (AmplifyPower.reversible sym) (basic x) ((asMean μ).act (basic y))]

theorem id_energy (sym : ∀ g, μ.mass g⁻¹ = μ.mass g) (x : X) :
    energy ((asMean μ).act (basic x)) = entry (μ^2) x x - (Fintype.card X:ℝ)⁻¹ := by
  rw [← paired sym,Babai.pairing_self]

theorem exact_cap (sym : ∀ g, μ.mass g⁻¹ = μ.mass g) (x : X)
    (mx : (asMean (μ^2)).Mixes X a) :
    energy ((asMean μ).act (basic x)) ≤ a * (Fintype.card X:ℝ)⁻¹ := by
  rw [id_energy sym]
  exact (abs_le.mp (Babai.Law.mixes_iff.mp mx x x)).2

theorem square_mix (sym : ∀ g, μ.mass g⁻¹ = μ.mass g) (ha : 0 ≤ a)
    (cap : ∀ x : X, energy ((asMean μ).act (basic x)) ≤ a * (Fintype.card X:ℝ)⁻¹) :
    (asMean (μ^2)).Mixes X a := by
  apply Babai.Law.mixes_iff.mpr
  intro x y
  have h := pairing_sq ((asMean μ).act (basic x)) ((asMean μ).act (basic y))
  rw [paired sym] at h
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [sq (a * _)]
  exact h.trans (mul_le_mul (cap x) (cap y) (energy_nonneg _) (by positivity))

omit [DecidableEq X] in
theorem damp (sym : ∀ g, μ.mass g⁻¹ = μ.mass g) (ha : 0 ≤ a)
    (mx : (asMean (μ^2)).Mixes X a) :
    (asMean μ).Damps X a := by
  intro f hf
  have h := pairing_sq f ((asMean (μ^2)).act f)
  have b := h.trans (mul_le_mul_of_nonneg_left (mx.damps _ hf) (energy_nonneg f))
  rw [sq μ,AmplifyPower.act_mul,
    BuildWalk.self_adjoint (w := asMean μ) (fun _ => rfl) (AmplifyPower.reversible sym),
    Babai.pairing_self] at b
  apply le_of_sq_le_sq _ (mul_nonneg ha (energy_nonneg _))
  exact b.trans_eq (by ring)

theorem point (sym : ∀ g, μ.mass g⁻¹ = μ.mass g) {b : ℝ} (hb : 0 ≤ b)
    (mx : (asMean (μ^2)).Mixes X a)
    (pay : (Fintype.card X:ℝ) * a ≤ b^2) :
    (asMean μ).Mixes X b := by
  apply Babai.Law.mixes_iff.mpr
  intro x y
  have : Nonempty X := ⟨x⟩
  have pos : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have bd : ((asMean μ).act (basic y) x)^2 ≤ energy ((asMean μ).act (basic y)) :=
    single_le_sum (f:=fun z => ((asMean μ).act (basic y) z)^2)
      (fun _ _ => sq_nonneg _) (mem_univ x)
  rw [action] at bd
  apply abs_le_of_sq_le_sq _ (by positivity)
  refine (bd.trans (exact_cap sym _ mx)).trans ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right pay (sq_nonneg _))
  field_simp
  exact le_rfl

end Profile

variable {n k t l : ℕ} {μ C : Law (A n)} {γ : ℝ}

theorem small (hn : Room n) (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (mx : Relative.Graded (asMean (μ^2)) k) (half : 2*l ≤ k) :
    (asMean μ).Mixes (Tuples n l) ((n:ℝ)^(-0.05*(k:ℝ))) := by
  refine point (b:=(n:ℝ)^(-0.05*(k:ℝ))) sym (by positivity) (mx l (by omega)) ?_
  rw [tuple_card,← rpow_mul_natCast hn.pos.le]
  have size : (n.descFactorial l:ℝ) ≤ (n:ℝ)^l := by exact_mod_cast Nat.descFactorial_le_pow n l
  unfold Relative.grade
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
  rw [← Real.rpow_natCast,← rpow_add hn.pos]
  apply rpow_le_rpow_of_exponent_le hn.one.le
  push_cast
  have h : 2*(l:ℝ) ≤ k := by exact_mod_cast half
  linarith only [h,Nat.cast_nonneg (α:=ℝ) k]



theorem first (hn : Room n) (room : k+2 ≤ n)
    (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (mix : (asMean μ).Mixes (Tuples n k) ((n:ℝ)^(-(k:ℝ)))) :
    Relative.Graded (asMean (μ^2)) k := by
  intro l sub
  have p : 0 < (Fintype.card (Tuples n l):ℝ) := by
    rw [tuple_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  refine square_mix (a:=Relative.grade n k l) sym (by unfold Relative.grade; positivity) fun x => ?_
  have initial : energy (basic x) ≤ 1 := by
    rw [← Babai.pairing_self, evaluation x _ (zero x)]
    simp only [basic,↓reduceIte]
    exact sub_le_self _ (by positivity)
  refine ((marginal mix room sub).damps _ (zero x)).trans ?_
  apply le_trans (mul_le_of_le_one_right (sq_nonneg _) initial)
  rw [← div_eq_mul_inv,le_div_iff₀ p,tuple_card]
  have size : (n.descFactorial l:ℝ) ≤ (n:ℝ)^l := by exact_mod_cast Nat.descFactorial_le_pow n l
  refine (mul_le_mul_of_nonneg_left size (sq_nonneg _)).trans ?_
  unfold Relative.grade
  rw [← Real.rpow_natCast (n:ℝ) l,← rpow_mul_natCast hn.pos.le,← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) k])

theorem input (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (m : Relative.Graded (asMean (μ^2)) k) : Relative.Input (asMean μ) k := by
  refine ⟨_,asMean (μ^2),fun F => ?_,m⟩
  unfold Relative.form
  simp_rw [← MomentCheapRow.mean_full]
  change μ.ex (fun w => μ.ex (fun v => F (v*w⁻¹))) = (μ^2).ex F
  rw [Law.ex_comm μ μ,sq,GroupDiameter.ex_mul]
  exact μ.ex_congr fun v => AmplifyPower.reversible sym (fun w => F (v*w))

theorem mass (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (mx : Relative.Graded (asMean (μ^2)) k) (hn : Room n) (x : Tuples n k) :
    energy (fun y => entry μ y x) ≤ 2/(n.descFactorial k:ℝ) := by
  have sq : energy (fun y => entry μ y x) = entry (μ^2) x x := by
    let u := fun y : Tuples n k => if y = x then (1:ℝ) else 0
    have h := BuildWalk.self_adjoint (w := asMean μ) (fun _ => rfl)
      (AmplifyPower.reversible sym) u ((asMean μ).act u)
    rw [Babai.pairing_self,← AmplifyPower.act_mul] at h
    have e : pairing u ((asMean (μ*μ)).act u) = entry (μ^2) x x := by
      unfold pairing
      simp only [u,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
      rw [_root_.sq]
      rfl
    exact h.symm.trans e
  rw [sq]
  have a : MomentCheapRow.eps n k ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hn.one.le
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have z := (abs_le.mp (Babai.Law.mixes_iff.mp (mx.top.weaken a) x x)).2
  rw [tuple_card,one_mul] at z
  rw [div_eq_mul_inv,two_mul]
  exact sub_le_iff_le_add.mp z



/-- Count all the attainable images at once. The column norm is enough.
Young's inequality lets us sum over the columns before the inputs. -/
theorem count (hn : Room n) (ht : k ≤ n)
    {B : Finset (A n)} (mass0 : 0.001 ≤ ∑ g ∈ B, μ.mass g)
    (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (mix : Relative.Graded (asMean (μ^2)) k)
    (T : Finset (Tuples n k)) {M : ℝ}
    (few : ∀ x : Tuples n k, (((B.image fun g => g • x) ∩ T).card:ℝ) ≤ M) :
    (T.card:ℝ) ≤ 2000000 * M := by
  let N : ℝ := n.descFactorial k
  have pos : 0 < N := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr ht)
  let hits (x : Tuples n k) := (B.image fun g => g • x) ∩ T
  let e (x y : Tuples n k) (g : A n) : ℝ := if g • x = y then 1 else 0
  have mx (x y : Tuples n k) : ∑ g ∈ B, μ.mass g * e x y g ≤ entry μ x y := by
    refine le_trans (sum_le_univ_sum_of_nonneg (fun g => mul_nonneg (μ.mass_nonneg _)
      (by unfold e; split <;> norm_num))) ?_
    rw [← Law.ex_eq_sum_mass]
    exact le_refl _
  have lower (y : Tuples n k) :
      0.001 ≤ ∑ x : Tuples n k, ∑ g ∈ B, μ.mass g * e x y g := by
    rw [sum_comm]
    apply mass0.trans
    refine sum_le_sum fun g _ => ?_
    refine le_trans ?_ (single_le_sum (f:=fun x => μ.mass g * e x y g)
      (fun x _ => mul_nonneg (μ.mass_nonneg _) (by unfold e; split <;> norm_num))
      (mem_univ (g⁻¹ • y)))
    have heq : g • g⁻¹ • y = y := smul_inv_smul g y
    simp [e,heq]
  have each (x y : Tuples n k) (hy : y ∈ T) :
      (∑ g ∈ B, μ.mass g * e x y g) ≤
        (if y ∈ hits x then 1000/N else 0) + (N/4000) * entry μ x y ^ 2 := by
    by_cases ok : y ∈ hits x
    · rw [ite_eq_left ok]
      apply (mx x y).trans
      apply (mul_le_mul_iff_right₀ pos).mp
      rw [mul_add, mul_div_cancel₀ _ pos.ne']
      linarith only [sq_nonneg (N*entry μ x y - 2000)]
    rw [ite_eq_right ok,zero_add]
    refine le_trans (le_of_eq (sum_eq_zero ?_)) (by positivity)
    intro g hg
    have ne : g • x ≠ y := fun h => ok (mem_inter.mpr ⟨mem_image.mpr ⟨g,hg,h⟩,hy⟩)
    simp [e,ne]
  have control (y : Tuples n k) (hy : y ∈ T) :
      0.0005 ≤ ∑ x : Tuples n k, (if y ∈ hits x then 1000/N else 0) := by
    have z := (lower y).trans (sum_le_sum (fun x _ => each x y hy))
    rw [sum_add_distrib,← mul_sum] at z
    have hi : ∑ x, entry μ x y ^ 2 ≤ 2/N := mass sym mix hn y
    have lo := mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ N/4000 by positivity)
    have eq : N/4000 * (2/N) = 0.0005 := by field_simp;ring
    linarith only [z,lo,eq]
  have h := sum_le_sum control
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  have hi (x : Tuples n k) :
      ∑ y ∈ T, (if y ∈ hits x then 1000/N else 0) ≤ M * (1000/N) := by
    rw [← sum_filter,show T.filter (fun y => y ∈ hits x) = hits x by
      ext y; simp [hits, and_comm],sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (few x) (by positivity)
  have bound := h.trans (sum_le_sum (fun x (_ : x ∈ univ) => hi x))
  rw [sum_const,card_univ,tuple_card,nsmul_eq_mul] at bound
  change _ ≤ N * (M * (1000/N)) at bound
  rw [mul_left_comm,mul_div_cancel₀ _ pos.ne'] at bound
  linarith only [bound]


theorem population (hn : Room n) (ht : k ≤ n)
    {B : Finset (A n)} (mass0 : 0.001 ≤ ∑ g ∈ B, μ.mass g)
    (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (mix : Relative.Graded (asMean (μ^2)) k) :
    (n.descFactorial k:ℝ) ≤ 2000000 * (B.card:ℝ) := by
  have h := count hn ht mass0 sym mix univ (M:=(B.card:ℝ)) (by
    intro x
    rw [inter_univ]
    exact Nat.cast_le.mpr card_image_le)
  rwa [card_univ,tuple_card] at h



def pump (μ C : Law (A n)) (h : ℕ) := μ * (((μ*C)*(C*μ))^h) * μ

theorem sandwich {a : ℝ} (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (hC : ∀ g, C.mass g⁻¹ = C.mass g) (ha : 0 ≤ a)
    (hd : (asMean (μ*C)).Damps (Tuples n l) a) (h : ℕ) (x : Tuples n l) :
    energy ((asMean (pump μ C h)).act (basic x)) ≤
      a^(2*h) * energy ((asMean μ).act (basic x)) := by
  unfold pump
  rw [AmplifyPower.act_mul, AmplifyPower.act_mul]
  exact ((asMean μ).act_energy _).trans
    (AmplifyPower.middle hμ hC ha hd h _ ((asMean μ).act_centered (zero _)))

theorem sublevel (hn : Room n) {u : ℕ} (ht : t+2 ≤ n)
    (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (hC : ∀ g, C.mass g⁻¹ = C.mass g) (hl : l ≤ t)
    (mix : Relative.Graded (asMean (μ^2)) k)
    (hd : (asMean (μ*C)).Damps (Tuples n l) ((n:ℝ)^(-γ*(u:ℝ)))) (h : ℕ)
    (x : Tuples n l) :
    (Fintype.card (Tuples n l):ℝ) * energy ((asMean (pump μ C h)).act (basic x)) ≤
      2 * (n:ℝ)^((l:ℝ)-k-γ*u*(2*h:ℕ)) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (sandwich hμ hC (by positivity) hd h x) (by positivity)) ?_
  rw [mul_left_comm]
  rcases le_total k l with high|low
  · rw [mul_left_comm,mul_comm _ (energy _), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by positivity))
      (AmplifyAccuracy.price (u:=u) high (by omega) γ (2*h))
    rw [id_energy hμ]
    refine (sub_le_self _ (by positivity)).trans ?_
    have e := AmplifyAccuracy.entry high (by omega) mix.top x x
    rw [Law.pr_eq] at e
    exact e
  have pos : 0 < (Fintype.card (Tuples n l):ℝ) := by
    rw [tuple_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have pre : (Fintype.card (Tuples n l):ℝ) * energy ((asMean μ).act (basic x))
      ≤ Relative.grade n k l := by
    refine le_trans (mul_le_mul_of_nonneg_left (exact_cap hμ x (mix l low)) pos.le) ?_
    rw [mul_left_comm,mul_inv_cancel₀ pos.ne',mul_one]
  apply (mul_le_mul_of_nonneg_left pre (by positivity)).trans
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤2))
  unfold Relative.grade
  rw [← rpow_mul_natCast hn.pos.le,← rpow_add hn.pos]
  apply rpow_le_rpow_of_exponent_le hn.one.le
  linarith only [Nat.cast_nonneg (α:=ℝ) k]

theorem amplify (hn : Room n) {u : ℕ} (ht : t+2 ≤ n)
    (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (hC : ∀ g, C.mass g⁻¹ = C.mass g)
    (mix : Relative.Graded (asMean (μ^2)) k)
    (hd : ∀ l ≤ t, (asMean (μ*C)).Damps (Tuples n l) ((n:ℝ)^(-γ*(u:ℝ)))) (h : ℕ)
    (sym : ∀ g, (pump μ C h).mass g⁻¹ = (pump μ C h).mass g)
    (paid : ∀ l ≤ t, 2 * (n:ℝ)^((l:ℝ)-k-γ*u*(2*h:ℕ)) ≤ Relative.grade n t l) :
    Relative.Graded (asMean ((pump μ C h)^2)) t := by
  intro l hl
  refine square_mix (a:=Relative.grade n t l) sym (by unfold Relative.grade; positivity) fun x => ?_
  have pos : 0 < (Fintype.card (Tuples n l):ℝ) := by
    rw [tuple_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  rw [← div_eq_mul_inv,le_div_iff₀ pos,mul_comm]
  exact (sublevel hn ht hμ hC hl mix (hd l hl) h x).trans (paid l hl)

#print axioms amplify

end Six.Column
end


section
/- Six/PromotionStart.lean -/
noncomputable section
open Real Filter Equiv Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal TraceMove RouteExitTuple

variable {n k : ℕ} {S : Finset (A n)}

structure TrainingLaw (S : Finset (A n)) (V : Law (A n)) : Prop where
  short : ∀ g, V.mass g ≠ 0 → g ∈ ball S ((n:ℝ)^(11185/10000:ℝ))
  precise : Precise V (start n)

structure TrainingSeed (S : Finset (A n)) (V : Law (A n)) (u : A n) (z : Vector n k) : Prop where
  law : TrainingLaw S V
  short : u ∈ ball S ((n:ℝ)^(1.066:ℝ))
  order : n^3 < orderOf u
  energy : Energy z V ≤ 4
  powers : ∀ j : ℕ, D z (u ^ j) ≤ 6 * (1 + (j:ℝ) / cutoff n)

def PowerCap (u : A n) := ∀ i : ℕ, 0 < i → i ≤ 10000*n →
  ((fixed (u^i)).card:ℝ) ≤ (n:ℝ)^(0.5265:ℝ)

end Six.OnAlt
end

/-! The first promotion state of paper.tex, lines 1442–1449. Symmetrising
the opening law preserves its relative tuple accuracy, its radius in ordinary
length and its mean squared displacement on the chosen vector. -/
noncomputable section
namespace Six.PromotionStart
open GroupDiameter
open Real Babai.Alt Diameter250 OnAlt TraceFinal RouteExitKernel

theorem moving_mass {G : Type*} [Group G] (V : Law G) (b : G) :
    (BuildWalk.moving V).mass b = (V.mass b + V.mass b⁻¹) / 2 := by
  rw [BuildWalk.moving, BuildWalk.half_mass]
  have h := Law.mass_map_of_injective V (f := fun u => u⁻¹) inv_injective b⁻¹
  rw [inv_inv] at h
  rw [h]

/-- The inverse walk exchanges the two tuple indices, so averaging it
with the original walk preserves the pointwise relative error. -/
theorem moving_mixes {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    {V : Law G} {ε : ℝ} (h : (RandomPrefix.asMean V).Mixes X ε) :
    (RandomPrefix.asMean (BuildWalk.moving V)).Mixes X ε := by
  classical
  apply Babai.Law.mixes_iff.mpr
  intro x y
  let p (u v : X) := V.ex fun g => if g • u = v then 1 else 0
  let q := (Fintype.card X : ℝ)⁻¹
  have bounds (u v : X) : -(ε*q) ≤ p u v - q ∧ p u v - q ≤ ε*q :=
    abs_le.mp (Babai.Law.mixes_iff.mp h u v)
  change |(BuildWalk.moving V).ex (fun g => if g • x = y then 1 else 0) - q| ≤ ε*q
  rw [BuildWalk.moving_ex]
  have he : (fun g : G => if g⁻¹ • x = y then (1:ℝ) else 0) =
      (fun g : G => if g • y = x then (1:ℝ) else 0) := by
    funext g
    simp only [inv_smul_eq_iff, eq_comm (a := x)]
  rw [he]
  change |(p x y + p y x) / 2 - q| ≤ ε*q
  exact abs_le.mpr ⟨by linarith only [(bounds x y).1, (bounds y x).1],
    by linarith only [(bounds x y).2, (bounds y x).2]⟩

variable {n k : ℕ} {S : Finset (A n)} {V : Law (A n)} {g : A n}
  {z : OnAlt.Vector n k}

theorem moving_energy (z : OnAlt.Vector n k) (V : Law (A n)) :
    Energy z (BuildWalk.moving V) = Energy z V := by
  rw [RouteExitEnergy.energy_expectation, RouteExitEnergy.energy_expectation,
    BuildWalk.moving_ex]
  simp only [D_inv]
  ring

theorem start_error (hn : Room n) (t : ℕ) :
    precision n t ≤ (n:ℝ)^(-0.105*(t:ℝ)) := by
  rw [precision, ← Real.rpow_natCast (n:ℝ), ← Real.rpow_neg hn.pos.le]
  apply rpow_le_rpow_of_exponent_le hn.one.le
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) t]

theorem law (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (h : TrainingSeed S V g z) :
    let ord := ordinary hn gen
    let r := exp (√(log (n:ℝ)))
    let t := start n
    ∃ μ : Law (A n), (∀ b, μ.mass b⁻¹ = μ.mass b) ∧
      (∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * r^2) ∧
      Energy z μ ≤ (0.999*r)^2 ∧
      Relative.Graded (RandomPrefix.asMean (μ^2)) t := by
  let r := exp (√(log (n:ℝ)))
  have hr : 3 ≤ r := by
    have hs : 2 ≤ √(log (n:ℝ)) := Real.le_sqrt_of_sq_le (by linarith only [hn.long])
    exact le_trans (by linarith only [hs]) (Real.add_one_le_exp _)
  have hshort (b : A n) (hb : V.mass b ≠ 0) :
      OnAlt.length S b ≤ (n:ℝ)^(1.626:ℝ) * r^2 := by
    refine ((length_iff gen (by positivity)).mpr (h.law.short b hb)).trans ?_
    refine (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num :
      (11185/10000:ℝ) ≤ 1.626)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hr]))
  refine ⟨BuildWalk.moving V, ?_, ?_, ?_, ?_⟩
  · intro b
    rw [moving_mass, moving_mass, inv_inv, add_comm]
  · intro b hb
    change OnAlt.length S b ≤ (n:ℝ)^(1.626:ℝ) * r^2
    by_cases h0 : V.mass b = 0
    · rw [← length_inv gen b]
      apply hshort
      intro hinv
      exact hb (by rw [moving_mass, h0, hinv]; norm_num)
    exact hshort b h0
  · rw [moving_energy]
    change Energy z V ≤ (0.999*r)^2
    exact h.energy.trans ((by norm_num : (4:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hr]) 2))
  · have room : start n + 2 ≤ n := by
      obtain ⟨_,_,a,b,c,_⟩ := SeedScale.bounds (x := 0.0158) hn le_rfl (by norm_num)
        0 (by simp) le_rfl
      omega
    have sym : ∀ b, (BuildWalk.moving V).mass b⁻¹ = (BuildWalk.moving V).mass b := by
      intro b
      rw [moving_mass,moving_mass,inv_inv,add_comm]
    refine Column.first hn room sym ?_
    have m := moving_mixes (V := V) (X := Tuples n (start n)) (ε := precision n (start n))
      h.law.precise
    rw [precision, ← Real.rpow_natCast (n:ℝ), ← Real.rpow_neg hn.pos.le] at m
    exact m.weaken (Real.rpow_le_rpow_of_exponent_le hn.one.le (by push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) (start n)]))

end Six.PromotionStart
end
end

section
/- Six/PromotionVolume.lean -/
/-! The volume test at the start of the promotion. In paper.tex line 1449
the displacement leaves mass at least .001 in the ball. Relative mixing of
one ordered tuple makes each atom at most twice the inverse tuple count. -/

noncomputable section
namespace Six.PromotionVolume

open Real GroupDiameter Babai.Alt Diameter250 RouteExitKernel OnAlt WalkState
  Vtlean.NonVN

variable {n j t : ℕ} {ord : Ordinary (A n)} {z : OnAlt.Vector n j} {r : ℝ}

/-- Markov's inequality with the simultaneous ordinary length restriction. -/
theorem ball_mass (hr : 1 ≤ r) (μ : Law (A n))
    (short : ∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * r^2)
    (cost : Energy z μ ≤ (0.999 * r)^2) :
    0.001 ≤ μ.pr (· ∈ WalkStabiliser.ball (metric z ord) r) := by
  classical
  let B := WalkStabiliser.ball (metric z ord) r
  have h0 := zero_le_one.trans hr
  have h : r^2 ≤ μ.ex (fun g => TraceFinal.D z g ^ 2 + r^2 * (if g ∈ B then 1 else 0)) := by
    apply μ.const_le_ex_support
    intro g hg
    by_cases hm : g ∈ B
    · rw [ite_eq_left hm, mul_one]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [ite_eq_right hm, mul_zero, add_zero]
    have hD : r < TraceFinal.D z g := by
      by_contra! hD
      apply hm
      apply (WalkStabiliser.mem_ball (metric z ord)).mpr
      change max (TraceFinal.D z g) (√(ord.L g / ord.R)) ≤ r
      refine max_le hD (Real.sqrt_le_iff.mpr ⟨h0, ?_⟩)
      rw [div_le_iff₀ ord.pos, mul_comm]
      exact short g (Law.mem_support.mp hg)
    exact pow_le_pow_left₀ h0 hD.le 2
  rw [Law.ex_add, Law.ex_const_mul, ← RouteExitEnergy.energy_expectation, ← Law.pr_eq] at h
  change 0.001 ≤ μ.pr (· ∈ B)
  apply (mul_le_mul_iff_right₀ (pow_pos (lt_of_lt_of_le zero_lt_one hr) 2)).mp
  linarith only [h, cost, sq_nonneg r]

/-- The image of a single fixed t-tuple bounds each point mass. -/
theorem tuple_mass_bound (hn : Room n) (ht : t ≤ n) (μ : Law (A n))
    (mix : (RandomPrefix.asMean μ).Mixes (Tuples n t) ((n:ℝ)^(-0.105*(t:ℝ))))
    (g : A n) :
    μ.mass g ≤ 2 / (n.descFactorial t : ℝ) := by
  classical
  let x : Tuples n t := Fin.castLEEmb ht
  have he : (n:ℝ)^(-0.105*(t:ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hn.one.le
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hu := (abs_le.mp (Babai.Law.mixes_iff.mp (mix.weaken he) x (g • x))).2
  refine (μ.mass_le_pr (E := fun h => h • x = g • x) rfl).trans ?_
  rw [Law.pr_eq]
  change (RandomPrefix.asMean μ).mean (fun h => if h • x = g • x then 1 else 0) ≤ _
  rw [tuple_card, one_mul] at hu
  rw [div_eq_mul_inv, two_mul]
  exact sub_le_iff_le_add.mp hu

/-- Even when t is close to n we may keep the first half of the factors.
This estimate avoids a spare-letter assumption in the statement. -/
theorem many_tuples (h : 10000 ≤ t) (ht : t ≤ n) :
    2000000 * exp (t:ℝ) ≤ (n.descFactorial t : ℝ) := by
  let k := t / 2
  have hk : k ≤ t := Nat.div_le_self _ _
  have hn : 2^6 ≤ n + 1 - k := by dsimp [k]; omega
  have hfac : ((2:ℕ)^6)^k ≤ n.descFactorial t := by
    refine ((Nat.pow_le_pow_left hn k).trans (Nat.pow_sub_le_descFactorial n k)).trans ?_
    have hf : 1 ≤ (n - k).descFactorial (t - k) :=
      Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right ht k)
    rw [← Nat.descFactorial_mul_descFactorial hk]
    exact le_mul_of_one_le_left (Nat.zero_le _) hf
  refine le_trans ?_ (show ((2:ℝ)^6)^k ≤ (n.descFactorial t:ℝ) by exact_mod_cast hfac)
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num)
      (exp_pos _).ne', log_exp, log_pow, log_pow, Nat.cast_ofNat]
  have hk' : (t:ℝ) + 4000 ≤ 3 * (k:ℝ) := by
    exact_mod_cast (show t + 4000 ≤ 3 * k by dsimp [k]; omega)
  have lp : Real.log 2000000 ≤ 2*Real.log 2000 := by
    have w := log_le_log (by norm_num : (0:ℝ)<2000000) (by norm_num : (2000000:ℝ) ≤ 2000^2)
    rw [log_pow,Nat.cast_ofNat] at w
    exact w
  linarith only [hk',lp, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000),
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) k)]

theorem bound (hn : Room n) (hr : 1 ≤ r) (low : start n ≤ t) (ht : t ≤ n)
    (μ : Law (A n)) (short : ∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * r^2)
    (cost : Energy z μ ≤ (0.999*r)^2)
    (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (mix : Relative.Graded (RandomPrefix.asMean (μ^2)) t) :
    (t:ℝ) ≤ log ((WalkStabiliser.ball (metric z ord) r).card : ℝ) := by
  let B := WalkStabiliser.ball (metric z ord) r
  have hmass : 0.001 ≤ ∑ g ∈ B, μ.mass g :=
    (ball_mass hr μ short cost).trans_eq (μ.pr_mem B)
  have card := Column.population hn ht hmass sym mix
  have hs : exp (t:ℝ) ≤ (B.card:ℝ) := by
    linarith only [card,many_tuples (hn.start_low.trans low) ht]
  exact (Real.le_log_iff_exp_le ((exp_pos _).trans_le hs)).mpr hs

end Six.PromotionVolume
end
end

section
/- Six/PromotionStop.lean -/
/-! The first promotion state, and the two actual starts of the last walk. -/
noncomputable section
open Real GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
variable {n j : ℕ} {S : Finset (A n)} {z : OnAlt.Vector n j}
  {V : Law (A n)} {g : A n} {ord : WalkState.Ordinary (A n)}

theorem levels (hn : Room n) (q : State) (h : Good z ord q) : q.k ≤ q.U := by
  obtain ⟨t,lo,hi,hk,μ,sym,short,cost,mix⟩ := h.law
  rw [hk,h.vol]
  exact PromotionVolume.bound hn h.size lo hi μ short cost sym mix

theorem first (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : TrainingSeed S V g z) : ∃ p, Start (log n) p ∧ Good z (ordinary hn gen) p := by
  let r := exp (√(log (n:ℝ)))
  let ord := ordinary hn gen
  have hr : 1 ≤ r := one_le_exp_iff.mpr (sqrt_nonneg _)
  have ts : 1 ≤ (start n:ℝ) := by exact_mod_cast (show 1 ≤ start n by have := hn.start_low; omega)
  have ht : start n ≤ n := by
    obtain ⟨_,_,a,b,c,_⟩ := SeedScale.bounds (x := 0.0158) hn le_rfl (by norm_num)
      0 (by simp) le_rfl
    omega
  obtain ⟨μ,sym,short,cost,mix⟩ := PromotionStart.law hn gen seed
  have hU : 1 ≤ E z ord r := ts.trans (PromotionVolume.bound hn hr le_rfl ht μ short cost sym mix)
  let p : State := ⟨r,E z ord r,start n,exp_pos _,zero_lt_one.trans_le hU,zero_lt_one.trans_le ts⟩
  exact ⟨p,⟨rfl,hU,ts⟩,hr,rfl,start n,le_rfl,ht,rfl,μ,sym,short,cost,mix⟩

end Six.Training
#print axioms Six.Training.first

end
end
