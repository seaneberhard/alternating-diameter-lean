import Ten.DetectWords

/-!
# A separated family from an explicit finite volume hypothesis
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

def Rich (T : Walk.Cost (A n)) (R : ℕ) :=
  (2*(n^3)^depth n)^depth n < Fintype.card (ringSet T R)

theorem orbitLarge (hn : 5 ≤ n) (gen : spans T) (m : moves T)
    (h : depth n ≤ R) (r : R ≤ n) (many : Rich T R) (b : B ≤ n)
    (x : tests T B) : 2*(n^3)^depth n < (orbitSet T R x.val).card := by
  by_contra! z
  exact (not_le.mpr many) ((orbitCount hn gen m x.property.1 (x.property.2.trans b) h r).trans
    (Nat.pow_le_pow_left z _))

theorem occupied (hn : 0 < n) (many : Rich T R) : ∃ z, z ≠ 1 ∧ T.len z ≤ R := by
  have q : 0 < (2*(n^3)^depth n)^depth n := by positivity
  have high : 1 < Fintype.card (ringSet T R) := lt_of_le_of_lt q many
  by_contra! e
  apply high.not_ge
  apply Fintype.card_le_one_iff.mpr
  intro u v
  have eq (a : ringSet T R) : a.val = 1 := by
    by_contra z
    exact (e a.val z).not_ge a.property
  exact Subtype.ext ((eq u).trans (eq v).symm)

theorem changeDecider (x : A n) (q : DecidableEq (A n)) :
    (@Finset.image _ _ q (fun u => Walk.conj (ringSet T (2*R)) u x) univ).card =
      (orbitSet T R x).card := by
  apply congrArg Finset.card
  ext u
  simp only [orbitSet,mem_image]

theorem supply (hn : 33 ≤ n) (gen : spans T) (m : moves T)
    (pos : 0 < depth n) (h : depth n ≤ R) (r : R ≤ n)
    (b : B ≤ n) (many : Rich T R)
    (steps : 24*(depth n:ℝ)*log ((n^3:ℕ):ℝ) ≤ k)
    (fit : R+4*(k*(2*R)) ≤ B) :
    ∃ A : Finset (A n), A.card = n ∧ (∀ x ∈ A, T.len x ≤ k*(2*R)) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x⁻¹*y)^2 ≠ 1 := by
  have np : 0 < n := by omega
  obtain ⟨z,nz,e⟩ := occupied np many
  have : Nonempty (tests T B) := ⟨⟨z,nz,e.trans (by omega)⟩⟩
  have large : 32*n^2 < n^3 := by
    rw [pow_succ' _ 2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  obtain ⟨S,cost,words,sep⟩ :=
    Walk.packing T (ringSet T (2*R)) (tests T B) (R:=2*R) (B:=B) (k:=k) (N:=n^3) (m:=n) (d:=depth n)
      (fun _ e => e) (fun _ l e => ⟨l,e⟩) pos (by positivity : 0 < n^3)
      (walkDepth np m r b) (fun x =>
        (orbitLarge (by omega) gen m h r many b x).trans_eq
          (changeDecider (T:=T) (R:=R) x.val (fun a b => Classical.propDecidable (a=b))).symm)
      steps (by omega) ⟨z,nz,by omega⟩ large
  exact ⟨S,cost,fun x hx => (words x hx).2,sep⟩

end Ten.LocalBreak
end

/-!
## A cubic logarithmic lower bound suffices for the separated family
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

theorem depthSize (lo : 1 ≤ log (n:ℝ)) : 0 < depth n ∧ (depth n:ℝ) ≤ 65*log (n:ℝ) :=
  ⟨Nat.ceil_pos.mpr (by linarith),(Nat.ceil_lt_add_one
    (by linarith : 0 ≤ 64*log (n:ℝ))).le.trans (by linarith)⟩

theorem richAt (hn : 0 < n) (lo : 1 ≤ log (n:ℝ))
    (vol : 13000*log (n:ℝ)^3 ≤ log (Fintype.card (ringSet T R):ℝ)) :
    Rich T R := by
  have nonempty : Nonempty (ringSet T R) := ⟨⟨1,by show T.len 1 ≤ R; rw [T.unit]; omega⟩⟩
  have nn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have q : 0 < (2*(n^3)^depth n)^depth n := by positivity
  apply Nat.cast_lt (α:=ℝ) |>.mp
  apply (log_lt_log_iff (Nat.cast_pos.mpr q) (Nat.cast_pos.mpr Fintype.card_pos)).mp
  push_cast
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow,log_pow]
  have a := (depthSize lo).2
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have f : log 2+(depth n:ℝ)*((3:ℝ)*log n) ≤ 196*log (n:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right a (log_natCast_nonneg n),
      one_le_pow₀ lo (n:=2),e]
  push_cast
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _)) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 196*log (n:ℝ)^2)) ?_
  linarith only [vol,show 0 < log (n:ℝ)^3 by exact pow_pos (by linarith) _]

def length (n : ℕ) := ⌈24*(depth n:ℝ)*log ((n^3:ℕ):ℝ)⌉₊

theorem lengthBoundLog (lo : 1 ≤ log (n:ℝ)) : (length n:ℝ) ≤ 4700*log (n:ℝ)^2 := by
  have p := (depthSize lo).2
  have t := Nat.ceil_lt_add_one (show 0 ≤ 24*(depth n:ℝ)*log ((n^3:ℕ):ℝ) by
    exact mul_nonneg (by positivity) (log_natCast_nonneg _))
  unfold length
  refine t.le.trans ?_
  push_cast
  rw [log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right p (log_natCast_nonneg n),one_le_pow₀ lo (n:=2)]

end Ten.LocalBreak
end

/-!
## Separated products below a prescribed radius
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

theorem family (hn : 33 ≤ n) (lo : 1 ≤ log (n:ℝ))
    (gen : spans T) (m : moves T) (r : 65*log (n:ℝ) ≤ R)
    (b : B ≤ n) (fit : 40000*log (n:ℝ)^2*R ≤ B)
    (vol : 13000*log (n:ℝ)^3 ≤ log (Fintype.card (ringSet T R):ℝ)) :
    ∃ S : Finset (A n), S.card = n ∧ (∀ x ∈ S, T.len x ≤ B) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x⁻¹*y)^2 ≠ 1 := by
  have h := depthSize lo
  have dl : depth n ≤ R := Nat.cast_le.mp (h.2.trans r)
  have room : R+4*(length n*(2*R)) ≤ B := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have lim := lengthBoundLog lo
    have upper := one_le_pow₀ lo (n:=2)
    have p : 1+8*(length n:ℝ) ≤ 40000*log (n:ℝ)^2 := by linarith
    linarith only [fit,mul_le_mul_of_nonneg_right p (Nat.cast_nonneg R)]
  have rn : R ≤ n := by omega
  obtain ⟨S,c,near,good⟩ := supply (k:=length n) hn gen m h.1 dl rn b
    (richAt (by omega) lo vol) (Nat.le_ceil _) room
  exact ⟨S,c,fun _ e => (near _ e).trans (by omega),good⟩

end Ten.LocalBreak
end

#print axioms Ten.LocalBreak.orbitLarge
#print axioms Ten.LocalBreak.occupied
#print axioms Ten.LocalBreak.supply
#print axioms Ten.LocalBreak.depthSize
#print axioms Ten.LocalBreak.richAt
#print axioms Ten.LocalBreak.lengthBoundLog
#print axioms Ten.LocalBreak.family
