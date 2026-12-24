import Improved.CellLoss

/-!
# Squaring the number of points with few images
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


lemma count_losses (T U V : Finset (Fin n)) (ht : 0 ≤ t) (w : Trial n) :
    t * (reached D.F U V D.W w).card ≤
      t * (limited S (10*r) (T ∪ D.guards w) t).card +
      ∑ x ∈ U, ∑ y ∈ V, t*((D.lost T t x y w).card:ℝ) := by
  let L := limited S (10*r) (T ∪ D.guards w) t
  have sub : reached D.F U V D.W w ⊆
      L ∪ U.biUnion fun x => V.biUnion fun y => D.lost T t x y w := by
    intro z hz
    by_cases zL : z ∈ L
    · exact mem_union_left _ zL
    obtain ⟨x,hx,y,hy,e⟩ := reached_iff.mp hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr
      ⟨y,hy,mem_sdiff.mpr ⟨e,zL⟩⟩⟩)
  have c := ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le))) _)
  have e := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr c) ht
  simp only [Nat.cast_add,Nat.cast_sum,mul_add,mul_sum,L] at e
  exact e

lemma count_charge (ht : 0 ≤ t) (hm : 0 ≤ M) (hu : U ⊆ limited S (10*r) T M)
    (hv : V ⊆ limited S (10*r) T M) (dis : Disjoint U V) :
    t * (trials D.μ).mean (fun w => ((reached D.F U V D.W w).card:ℝ)) ≤
      t * (trials D.μ).mean (fun w =>
        ((limited S (10*r) (T ∪ D.guards w) t).card:ℝ)) +
      U.card*(V.card*(M*(M*(50*K^3)))) := by
  have u := (trials D.μ).mono (fun w _ => D.count_losses T U V ht w)
  rw [(trials D.μ).mean_add,(trials D.μ).scale,(trials D.μ).scale] at u
  apply u.trans
  apply add_le_add le_rfl
  rw [(trials D.μ).linear_sum U (fun x w => ∑ y ∈ V, t*((D.lost T t x y w).card:ℝ))]
  apply sum_real_upper
  intro x hx
  rw [(trials D.μ).linear_sum V (fun y w => t*((D.lost T t x y w).card:ℝ))]
  apply sum_real_upper
  intro y hy
  exact D.average_loss (fun e => disjoint_left.mp dis hx (e.symm ▸ hy)) ht hm (hu hx) (hv hy)

def largeCost (K : ℝ) := 400*K^4

lemma large_ge (h : 1 ≤ K) : 1 ≤ largeCost K :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)

include D
lemma choose_pins (hm : 0 < M) (hu : U ⊆ limited S (10*r) T M)
    (hv : V ⊆ limited S (10*r) T M) (dis : Disjoint U V)
    (su : 100*(U.card:ℝ) ≤ s) (sv : 100*(V.card:ℝ) ≤ s) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ (T.card:ℝ)+2*b ∧
      (U.card:ℝ)*V.card/(8*K) ≤ ((limited S (10*r) P (largeCost K*M^2)).card:ℝ) := by
  let t := largeCost K*M^2
  have kp := zero_lt_one.trans_le D.one
  have tp := mul_pos (zero_lt_one.trans_le (large_ge D.one)) (sq_pos_of_pos hm)
  have u := D.count_charge tp.le hm.le hu hv dis
  have c := cell_coverage D.draw (D.cap.down D.valid.sub) D.simple D.enough
    D.width D.one D.scale D.factor su sv D.lo
  let g := fun w => ((limited S (10*r) (T ∪ D.guards w) t).card:ℝ)
  obtain ⟨w,_,a⟩ := exists_max_image _ g (trials D.μ).nonempty
  have up : (trials D.μ).mean g ≤ g w := (trials D.μ).cap _ _ a
  have eq : t*((U.card:ℝ)*V.card/(8*K)) = U.card*(V.card*(M*(M*(50*K^3)))) := by
    unfold t largeCost
    field_simp
    ring
  have z : t*((U.card:ℝ)*V.card/(4*K)) ≤ t*g w + U.card*(V.card*(M*(M*(50*K^3)))) :=
    ((mul_le_mul_of_nonneg_left c tp.le).trans u).trans
      (add_le_add (mul_le_mul_of_nonneg_left up tp.le) le_rfl)
  refine ⟨T ∪ D.guards w,pin_union _ _ le_rfl (D.price w),?_⟩
  change _ ≤ g w
  apply le_of_mul_le_mul_left _ tp
  rw [show t*((U.card:ℝ)*V.card/(4*K)) = 2*(t*((U.card:ℝ)*V.card/(8*K))) by ring] at z
  linarith only [eq,z]

lemma square (T : Finset (Fin n)) (hm : 0 < M)
    (n0 : 3 ≤ (limited S (10*r) T M).card)
    (sz : 100*((limited S (10*r) T M).card:ℝ) ≤ s) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ (T.card:ℝ)+2*b ∧
      ((limited S (10*r) T M).card:ℝ)^2/(72*K) ≤
        ((limited S (10*r) P (largeCost K*M^2)).card:ℝ) := by
  let X := limited S (10*r) T M
  obtain ⟨U,hu,cu⟩ := exists_subset_card_eq (s:=X)
    (show X.card/2 ≤ X.card by omega)
  let V := X \ U
  have hv : V ⊆ X := sdiff_subset
  have cv : V.card = X.card-U.card := card_sdiff_of_subset hu
  have su : 100*(U.card:ℝ) ≤ s :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu)) (by norm_num)).trans sz
  have sv : 100*(V.card:ℝ) ≤ s :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv)) (by norm_num)).trans sz
  have d : Disjoint U V := disjoint_left.mpr fun _ h u => (mem_sdiff.mp u).2 h
  obtain ⟨P,p,q⟩ := D.choose_pins hm hu hv d su sv
  have kp := zero_lt_one.trans_le D.one
  change 3 ≤ X.card at n0
  have ux : (X.card:ℝ) ≤ 3*U.card := by exact_mod_cast (show X.card ≤ 3*U.card by omega)
  have vx : (X.card:ℝ) ≤ 3*V.card := by exact_mod_cast (show X.card ≤ 3*V.card by omega)
  refine ⟨P,p,le_trans ?_ q⟩
  change (X.card:ℝ)^2/(72*K) ≤ _
  field_simp
  linarith only [mul_le_mul ux vx (Nat.cast_nonneg (α:=ℝ) X.card) (by positivity)]

end Kit

end Diameter250.Initial.Duo
