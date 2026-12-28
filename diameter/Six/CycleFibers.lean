import Six.CycleFlat

/-! Intersections of two neighbourhoods in the graph of involutory
quotients, paper.tex lines 244–254. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250
open Six.CycleBreak Six.CycleCentral Six.CycleLarge Six.CycleFlat
namespace Six.CycleFibers
variable {n : ℕ} {S B : Finset (A n)} {x y z : A n} {r : ℝ}

def Bad (a b : A n) := (a⁻¹*b)^2=1
def near (B : Finset (A n)) (a : A n) : Finset (A n) := by
  classical
  exact B.filter (Bad a)

@[simp] lemma mem_near : z ∈ near B x ↔ z ∈ B ∧ Bad x z := by
  classical
  simp [near]

lemma reverse (h : Bad x y) : Bad y x := by
  unfold Bad at *
  rw [show y⁻¹*x = (x⁻¹*y)⁻¹ by simp, inv_pow, h, inv_one]

lemma swap (h : Bad x y) : x*y⁻¹ = y*x⁻¹ := by
  unfold Bad at h
  rw [sq] at h
  have e := congrArg (fun a => x*a*y⁻¹) h
  simpa [mul_assoc] using e.symm

lemma fiber (hx : Bad x z) (hy : Bad y z) : signal (x⁻¹*y) z = x*y⁻¹ := by
  unfold signal
  rw [←mul_assoc,←swap hx,mul_assoc _ y,swap hy]
  group

lemma pack (S : Finset (A n)) (x y : A n) (D : Finset (A n)) (sub : D ⊆ ball S r)
    (rp : 0 ≤ r) (eq : ∀ z ∈ D, signal x z = y) :
    D.card * (copies S x).card ≤ (ball S (r+2*R n)).card := by
  have e (i : ↥(copies S x)) : ∃ v ∈ ball S (2*R n), signal x v = i.val :=
    mem_image.mp i.property
  choose v hv he using e
  have h (z : ↥D) (i : ↥(copies S x)) : signal y (z.val*(v i)⁻¹)⁻¹ = i.val := by
    rw [←he,←eq _ z.property]
    unfold signal
    group
  let F (p : ↥D × ↥(copies S x)) : ↥(ball S (r+2*R n)) :=
    ⟨p.1.val*(v p.2)⁻¹,mem_ball_mul rp (by unfold R; positivity) (sub p.1.property)
      (mem_ball_inv (hv p.2))⟩
  have inj : Function.Injective F := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    have t : a.val*(v i)⁻¹ = b.val*(v j)⁻¹ := congrArg Subtype.val e
    have u : i=j := Subtype.ext (by rw [←h a i,t,h])
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel t)) rfl
  simpa using Fintype.card_le_of_injective F inj

lemma common (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (sep : Tight S ((n:ℝ)^3)) (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S (R n))
    (hr : R n ≤ r) (hi : r ≤ cap n)
    (flat : (ball S (r + 2*R n)).card ≤ 3*(ball S r).card)
    (hx : x ∈ ball S r) (hy : y ∈ ball S r) (ne : x ≠ y) :
    ((near (ball S r) x ∩ near (ball S r) y).card)*n^10 ≤ 3*(ball S r).card := by
  have rp : 0 ≤ r := (show 0 ≤ R n by unfold R; positivity).trans hr
  have len : r+r ≤ n := by linarith only [hi,(cap_bound hn).2]
  have num := many hn gen sep rich (ball_mono len (mem_ball_mul rp rp (mem_ball_inv hx) hy))
    (fun eq => ne (inv_mul_eq_one.mp eq))
  refine (Nat.mul_le_mul_left _ num).trans ((pack S _ (x*y⁻¹) _ ?_ rp ?_).trans flat)
  · exact fun _ h => (mem_near.mp (mem_inter.mp h).1).1
  intro z hz
  exact fiber (mem_near.mp (mem_inter.mp hz).1).2 (mem_near.mp (mem_inter.mp hz).2).2

end Six.CycleFibers
end
