import Improved.FilterPeriods

/-!
# Counting the short roots of one permutation

For a prime p, mark the points of period prime to p under each
root. Two distinct roots with the same pth power agree on the
overlap of their marks. Separation gives a packing bound. Apply this
successively along a factorisation to count arbitrary roots.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n a p j : ℕ} {w u v : A n} {Y : Finset (A n)}
    {S : Finset (A n)} {r s : ℝ}
open Classical

lemma few_roots (hn : Room n) (hr : 0 ≤ r) (sep : Tight S (2*r))
    (hp : p.Prime) (sub : Y ⊆ ball S r)
    (mark : ∀ v ∈ Y, Balanced v) (power : ∀ v ∈ Y, v^p = w) :
    Y.card ≤ n^2 := by
  let P (v : A n) (x : Fin n) := ¬ p ∣ period v x
  have np := hn.pos
  let c := (n:ℝ)^(95/100:ℝ)
  have hi : 1 ≤ c := one_le_rpow hn.one.le (by norm_num)
  have dense (v) (hv : v ∈ Y) : 2*c ≤ ∑ x, bit (P v x) := by
    rw [bit_sum]
    exact mark v hv p hp
  have pay : (n:ℝ)*(n:ℝ)^(804/1000:ℝ) ≤ c^2 := by
    unfold c
    rw [← rpow_mul_natCast np.le,mul_comm,←rpow_add_one np.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have h := pack (P:=P) (T:=Y) (a:=(n:ℝ)^(804/1000:ℝ)) (c:=c)
    (by positivity) hi pay (by
      intro a ha b hb ne
      rw [bit_sum]
      have sh : b⁻¹*a ∈ ball S (2*r) := by
        rw [two_mul]
        exact mem_ball_mul hr hr (mem_ball_inv (sub hb)) (sub ha)
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
        (sep _ sh (fun e => ne (inv_mul_eq_one.mp e).symm)).le
      intro x hx
      obtain ⟨hx,hy⟩ := (mem_filter.mp hx).2
      rw [mem_fixed]
      exact b.val.symm_apply_eq.mpr (common_root hp ((power _ ha).trans (power _ hb).symm) hx hy))
  have b := (sum_le_sum dense).trans h
  rw [sum_const,nsmul_eq_mul] at b
  exact_mod_cast (show (Y.card:ℝ) ≤ (n:ℝ)^2 by
    linarith only [b,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) Y.card)])

lemma lift_roots (hn : Room n) (hr : 0 ≤ r) (sep : Tight S (2*r))
    (j : ℕ) (ha : 0 < a) (ha' : a ≤ 2^j)
    (mark : ∀ v ∈ Y, Balanced v)
    (paid : ∀ v ∈ Y, ∀ d : ℕ, 0 < d → d ≤ a → v^d ∈ ball S r) :
    Y.card ≤ (n^2)^j * (Y.image fun v => v^a).card := by
  induction j generalizing Y a with
  | zero =>
    have : a = 1 := by norm_num at ha';omega
    simp [this]
  | succ j ih =>
    by_cases one : a = 1
    · simp only [one,pow_one,image_id']
      exact Nat.le_mul_of_pos_left _ (pow_pos (pow_pos (by have := hn.size;omega) _) _)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd one
    have e := Nat.mul_div_cancel' hd
    have v : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos
    have u : a/p ≤ 2^j := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      exact (Nat.mul_le_mul_right _ hp.two_le).trans ((le_of_eq e).trans
        (ha'.trans_eq (pow_succ' _ _)))
    let Z := Y.image fun y => y^p
    have c : Y.card ≤ n^2*Z.card := by
      refine card_le_mul_card_image (f:=fun y => y^p) Y (n^2) ?_
      intro w _
      refine few_roots hn hr sep hp ?_ (fun y hy => mark y (mem_filter.mp hy).1)
        (fun y hy => (mem_filter.mp hy).2)
      intro y hy
      simpa using paid y (mem_filter.mp hy).1 1 one_pos ha
    have d := ih (Y:=Z) v u (by
      intro w hw
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
      exact (mark _ hb).power hp.pos) (by
        intro w hw d dp dd
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
        rw [← pow_mul]
        exact paid b hb _ (Nat.mul_pos hp.pos dp) ((Nat.mul_le_mul_left _ dd).trans_eq e))
    unfold Z at d
    rw [image_image,show ((fun v : A n => v^(a/p)) ∘ (fun y => y^p)) = (fun v => v^a) by
      ext1 v
      simp only [Function.comp_apply,←pow_mul,e]] at d
    rw [pow_succ',mul_assoc]
    exact c.trans (Nat.mul_le_mul_left _ d)

def rootFactor (n : ℕ) := (n^2)^⌈6*log (n:ℝ)⌉₊

lemma root_count (hn : Room n) (hr : 0 ≤ r) (sep : Tight S (2*r))
    (ha : 0 < a) (ha' : a ≤ n^3)
    (mark : ∀ v ∈ Y, Balanced v)
    (paid : ∀ v ∈ Y, ∀ d : ℕ, 0 < d → d ≤ a → v^d ∈ ball S r) :
    Y.card ≤ rootFactor n * (Y.image fun v => v^a).card := by
  apply lift_roots hn hr sep _ ha _ mark paid
  apply ha'.trans
  suffices (n:ℝ)^3 ≤ 2^⌈6*log (n:ℝ)⌉₊ by exact_mod_cast this
  have np := hn.pos
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [Nat.le_ceil (6*log (n:ℝ)),mul_le_mul_of_nonneg_left
    Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) ⌈6*log (n:ℝ)⌉₊),hn.plus]

end Diameter250.Code
