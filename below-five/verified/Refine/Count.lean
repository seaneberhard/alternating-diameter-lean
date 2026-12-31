import Refine.Shift

/-!
# Counting stabilizers after moving the centre
-/

noncomputable section
open Finset Real Six.WalkStabiliser Six.TraceShort Six.RouteCoset
open scoped Classical RealInnerProductSpace
namespace Six.Centred
variable {G V X : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq X] [MulAction G X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : Metric G V) {r R : ℝ}

def tight (x : X) (η : V) (b r : ℝ) (i : ℕ) :=
  ((ball (moved m η) (√(F i b)*r)).filter (fun g => m.L g/m.R ≤ F i 1*r^2)).filter
    (fun g => g • x = x)

theorem step (x : X) (u w : G) (hr : 0 < r) {T : Finset X}
    (Y : X → G) (reps : ∀ y ∈ T, Y y ∈ ball m r ∧ Y y • x = y)
    (η : V) (close : ‖η-m.z‖ ≤ r)
    {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (avg : ∀ a : V, ∑ y ∈ T, ‖a - m.ρ (Y y)⁻¹ m.z‖^2 ≤ (T.card:ℝ)*(‖a-η‖^2+b*r^2))
    (d : ℕ) (hfix : ∀ y ∈ T, u ^ d • y = y)
    (small : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.00001*r)
    (i M : ℕ) (limit : (√(F i b)+4)*r ≤ R)
    (lift : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → Lifts w (u ^ (j*d)) (ball m R) M) :
    (tight m x η b r i).card * T.card ≤
      (tight m x η b r (i+1)).card *
        (maxSlice w (ball m R) * (10000 * (10000 * M))) := by
  let H := tight m x η b r i
  let K := tight m x η b r (i+1)
  let P (h : G) (y : X) := ‖m.ρ h η - m.ρ (Y y)⁻¹ m.z‖^2 ≤ 1.0002*((F i b+b)*r^2)
  let A (h : G) := T.filter (P h)
  let f : (Σ _ : G, X) → G := fun p => Y p.2 * p.1
  have big (h : G) (hh : h ∈ H) : T.card ≤ 10000*(A h).card := by
    have h₁ : ‖m.ρ h η-η‖ ≤ √(F i b)*r :=
      (max_le_iff.mp ((mem_ball _).mp (mem_filter.mp (mem_filter.mp hh).1).1)).1
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [mul_pow,sq_sqrt (pos _ hb₁).le] at h₂
    have hi := pos i hb₁
    exact many (f:=fun y => ‖m.ρ h η - m.ρ (Y y)⁻¹ m.z‖^2) (fun _ => sq_nonneg _)
      (by positivity : 0 < (F i b+b)*r^2)
      ((avg (m.ρ h η)).trans (mul_le_mul_of_nonneg_left (by linarith only [h₂]) (Nat.cast_nonneg _)))
  have inject : Set.InjOn f (H.sigma A : Set (Σ _ : G, X)) := by
    rintro ⟨h,y⟩ hy ⟨k,z⟩ hz he
    obtain ⟨hh,fy⟩ := mem_sigma.mp hy
    obtain ⟨hk,fz⟩ := mem_sigma.mp hz
    change Y y * h = Y z * k at he
    have zy : y = z := by
      have w := congrArg (fun a : G => a • x) he
      rwa [mul_smul,mul_smul,(mem_filter.mp hh).2,(mem_filter.mp hk).2,
        (reps y (mem_filter.mp fy).1).2,(reps z (mem_filter.mp fz).1).2] at w
    subst z
    have e := mul_left_cancel he
    subst k
    rfl
  have count : H.card*T.card ≤ 10000*((H.sigma A).image f).card := by
    rw [card_image_of_injOn inject,card_sigma,mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum big
  let I := Icc (1:ℕ) 10000 ×ˢ K
  let fibreAt := fun p : ℕ × G => fibre (u ^ (p.1*d)) (ball m R) p.2
  have sub : (H.sigma A).image f ⊆ I.biUnion fibreAt := by
    intro g hg
    obtain ⟨⟨h,y⟩,hy,rfl⟩ := mem_image.mp hg
    obtain ⟨hh,fy⟩ := mem_sigma.mp hy
    obtain ⟨hb,hx⟩ := mem_filter.mp hh
    obtain ⟨hb,wordH⟩ := mem_filter.mp hb
    have hm : len (moved m η) h ≤ √(F i b)*r := (mem_ball _).mp hb
    obtain ⟨yt,yp⟩ := mem_filter.mp fy
    obtain ⟨yb,yx⟩ := reps y yt
    have ym := (mem_ball m).mp yb
    have inBall : Y y*h ∈ ball m R :=
      (mem_ball m).mpr ((len_mul m ym (recenter_back m h η close hm)).trans
        (by linarith only [hr,limit]))
    have word : m.L (Y y*h) / m.R ≤ (F i 1+1)*r^2 := by
      have a : m.L (Y y)/m.R ≤ r^2 := (sqrt_le_iff.mp (max_le_iff.mp ym).2).2
      apply le_trans (div_le_div_of_nonneg_right (m.sub _ _) m.pos.le)
      rw [add_div]
      linarith only [a,wordH]
    have near : ‖m.ρ (Y y*h) η-m.z‖^2 ≤ 1.0002*((F i b+b)*r^2) := by
      have eq : ‖m.ρ h η - m.ρ (Y y)⁻¹ m.z‖ = ‖m.ρ (Y y*h) η-m.z‖ := by
        rw [← (m.ρ (Y y)).norm_map (m.ρ h η - m.ρ (Y y)⁻¹ m.z),map_sub]
        change ‖(m.ρ (Y y) * m.ρ h) η - (m.ρ (Y y) * m.ρ (Y y)⁻¹) m.z‖ = _
        rw [← map_mul,← map_mul,mul_inv_cancel,map_one]
        rfl
      rw [← eq]
      exact yp
    obtain ⟨j,hj,hj',hc,cost⟩ := asym_conjugate m η (Y y*h) u d i hr hb₀ hb₁ small word near
    have hv : conjugate (u ^ (j*d)) (Y y*h) ∈ K := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_ball _).mpr hc,cost⟩,?_⟩
      have hyx : (Y y*h) • x = y := by rw [mul_smul,hx,yx]
      have fixed := fixed_by_multiple u d j (hfix _ yt)
      rw [← hyx] at fixed
      rw [conjugate,mul_smul,mul_smul,fixed,inv_smul_smul]
    exact mem_biUnion.mpr ⟨(j, conjugate (u ^ (j*d)) (Y y*h)),
      mem_product.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,hv⟩,mem_filter.mpr ⟨inBall,rfl⟩⟩
  have upper (p : ℕ × G) (hp : p ∈ I) : (fibreAt p).card ≤ maxSlice w (ball m R) * M := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp hp).1
    exact (lift p.1 h₁ h₂).bound p.2
  refine count.trans ((Nat.mul_le_mul_left 10000
    ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum upper)))).trans ?_)
  rw [sum_const,smul_eq_mul, show I.card = 10000 * K.card by rw [card_product,Nat.card_Icc]]
  apply le_of_eq
  unfold K
  ac_rfl

end Six.Centred
end
#print axioms Six.Centred.step
