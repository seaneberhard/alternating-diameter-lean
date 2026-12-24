import Improved.SquareClimb

/-!
# From a short list on s points to a positive fraction of all points
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


include D

lemma choose_row (su : s ≤ 200*(U.card:ℝ)) (us : 100*(U.card:ℝ) ≤ s) :
    ∃ σ ∈ ball S r, (n:ℝ)/1000 ≤ (cover (label σ D.F) U).card := by
  let f := fun g => ((cover (label g D.F) U).card:ℝ)
  obtain ⟨σ,hσ,q⟩ := exists_max_image _ f D.μ.nonempty
  refine ⟨σ,hσ,le_trans ?_ (D.μ.cap _ _ q)⟩
  apply le_trans _ (spread_lower D.draw (D.cap.down D.valid.sub) D.width.le D.enough U)
  have np := D.draw.tall.pos
  have u : 2*(U.card:ℝ)*a/n ≤ 2/100 := by
    rw [div_le_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left us D.width.le,D.factor]
  have v : 1/(n:ℝ) ≤ 1/100 := by rw [div_le_iff₀ np];linarith only [D.draw.tall.huge]
  have w := mul_le_mul_of_nonneg_left su D.width.le
  have y : 1/2 ≤ 1-1/100-1/(n:ℝ)-2*U.card*a/n := by linarith only [u,v]
  linarith only [D.factor,w,
    mul_le_mul_of_nonneg_right y (mul_nonneg (Nat.cast_nonneg U.card) D.width.le),np]

lemma enlarge (hσ : σ ∈ ball S r) (sub : U ⊆ limited S (10*r) T M)
    (hm : 1 ≤ M) (ms : M^4 ≤ s) :
    cover (label σ D.F) U ⊆ limited S (10*r) (T ∪ pull σ D.P) (n/√s) := by
  have hp := D.pos
  have hs := D.scale
  have act := D.valid.move hp (s:=10*r) (by positivity) hσ (by linarith)
  intro y hy
  obtain ⟨x,xU,xy⟩ := in_cover.mp hy
  have h : imagesAt S (10*r) (T ∪ pull σ D.P) y ⊆
      cover (label σ D.J) (imagesAt S (10*r) T x) := by
    apply images_le
    intro g hg
    exact in_cover.mpr ⟨_,(hg.mono le_rfl subset_union_left).image x,
      act.act (hg.mono le_rfl subset_union_right) xy⟩
  apply in_limited.mpr
  apply ((Nat.cast_le.mpr (card_le_card h)).trans ((D.cap.renamed σ).price _)).trans
  have m : M ≤ √s := Real.le_sqrt_of_sq_le
    ((pow_le_pow_right₀ hm (by decide : 2 ≤ 4)).trans ms)
  apply (mul_le_mul_of_nonneg_right ((in_limited.mp (sub xU)).trans m) D.width.le).trans
  rw [le_div_iff₀ (by positivity)]
  exact le_of_eq (by rw [mul_comm (√s),mul_assoc,← sq,sq_sqrt hs.le,D.factor])

def profileFee (K b : ℝ) (n : ℕ) := seed K + (turns n:ℝ)*(2*b)+b

lemma positive_part (hn : (seed K:ℝ) ≤ n) (hs : 200 ≤ s) :
    ∃ T : Finset (Fin n), (T.card:ℝ) ≤ profileFee K b n ∧
      (n:ℝ)/1000 ≤ ((limited S (10*r) T (n/√s)).card:ℝ) := by
  obtain ⟨T,M,f,hm,ms,c⟩ := D.reach hn (by linarith)
  have l : (⌊s/100⌋₊:ℕ) ≤ (limited S (10*r) T M).card :=
    Nat.floor_le_of_le (by linarith only [c])
  obtain ⟨U,hU,e⟩ := exists_subset_card_eq l
  have su : s ≤ 200*(U.card:ℝ) := by rw [e];linarith only [Nat.lt_floor_add_one (s/100),hs]
  have us : 100*(U.card:ℝ) ≤ s := by
    rw [e];linarith only [Nat.floor_le (show 0 ≤ s/100 by linarith only [hs])]
  obtain ⟨σ,hσ,k⟩ := D.choose_row su us
  have p : ((pull σ D.P).card:ℝ) ≤ b := by
    simp only [pull_size]
    linarith only [D.cost,Nat.cast_nonneg (α:=ℝ) D.Q.card]
  exact ⟨T ∪ pull σ D.P,pin_union _ _ f p,
    k.trans (Nat.cast_le.mpr (card_le_card (D.enlarge hσ hU hm ms)))⟩

end Kit

end Diameter250.Initial.Duo
