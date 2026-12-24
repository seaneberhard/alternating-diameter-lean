import Improved.ProofCost

/-!
# A graph obstruction from a poorly expanding set

On the shorter tuples we only assume expansion. Clipping both relevant
projections makes every row and column short enough, at a small cost
in total size. The two inner neighbourhoods enforce stability.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {L : ℕ} {X Y Z : Finset (Tuples n (k+2))}

lemma δ_root (hn : Tall n) (h : k ≤ stop n) : (k:ℝ) ≤ δ n * n := by
  have p := hn.plus
  apply le_trans _ (mul_le_mul_of_nonneg_right (inverse_le hn) (Nat.cast_nonneg _))
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  have e : (k:ℝ) ≤ log (n:ℝ) := by linarith only [Nat.cast_le (α:=ℝ) |>.mpr h,short_stop hn,hn.plus]
  apply le_trans (mul_le_mul_of_nonneg_right e p.le)
  rw [←sq]
  apply (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : (2:ℕ) ≤ 10)).trans
  exact hn.toRoom.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num :
    (1:ℝ)/10^12 ≤ 1)).trans (rpow_one _).le)

lemma best {η : ℝ} (y : 0 < η) (h : (k:ℝ) ≤ η*n) (room : k ≤ n) (flat : (1-η)*(d:ℝ)*Fintype.card (Tuples n (k+1)) ≤ X.card) :
    ∃ p : Tuples n k, (1-2*η) * n * d ≤ (#(slice X p):ℝ) := by
  have one : Nonempty (Tuples n k) := ⟨Fin.castLEEmb room⟩
  have a : (1-2*η)*n ≤ (1-η)*((n-k:ℕ):ℝ) := by
    rw [Nat.cast_sub room]
    linarith only [h,mul_nonneg y.le (Nat.cast_nonneg (α:=ℝ) k)]
  rw [tuple_card,Nat.descFactorial_succ,←tuple_card,Nat.cast_mul] at flat
  have q : (∑ _ : Tuples n k, (1-2*η)*n*d) ≤
      ∑ p : Tuples n k, (#(slice X p):ℝ) := by
    simp only [slice_card,sum_const,card_univ,nsmul_eq_mul]
    have total : (∑ p : Tuples n k, (#(atPrefix X p):ℝ)) = X.card := by
      unfold atPrefix
      exact_mod_cast (card_eq_sum_card_fiberwise (s:=X) (t:=univ)
        (f:=dropTwo) (fun _ _ => mem_univ _)).symm
    rw [total]
    apply le_trans _ flat
    linarith only [mul_le_mul_of_nonneg_right a
      (show 0 ≤ (d:ℝ)*Fintype.card (Tuples n k) by positivity)]
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty q
  exact ⟨p,hp⟩

lemma clipped_size {D : ℕ} (p : 1000 ≤ D) (_hr : 0 ≤ r) (q : 0 < Fintype.card (Tuples n (k+1)))
    (W : Finset (Tuples n (k+2))) (sub : X ⊆ W)
    (h : Push S r W Z) (gap : Grows S r (k+1) L)
    (large : 1 ≤ L)
    (defn : d = (D+2)*Z.card / (D*Fintype.card (Tuples n (k+1))))
    (small : D^5*L*(Z.card-X.card) < X.card) :
    D*(Z.card - #(X ∩ clip W d)) ≤ Z.card := by
  have l (e : Fin (k+1) ↪ Fin (k+2)) :
      (heavyTuples e W d).card ≤ (D+2)*(D*L*(Z.card-X.card)) := by
    apply (remove_bound e h gap (by omega) q defn).trans
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (card_le_card sub) _))
  have e : X ⊆ (X ∩ clip W d) ∪
      (heavyTuples (pick 0 (by simp)) W d ∪ heavyTuples (pick 1 (by simp)) W d) := by
    intro x hx
    rw [mem_union,mem_inter,clip,mem_sdiff]
    exact or_iff_not_imp_right.mpr fun n => ⟨hx,sub hx,n⟩
  have z := (card_le_card e).trans (card_union_le _ _)
  apply trim_bill p large _ (card_le_card (sub.trans h.includes)) small
  rw [two_mul]
  exact z.trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add (l _) (l _))) _)

theorem scaled_obstruction {D : ℕ} {η : ℝ} (hn : Tall n)
    (enough : 1000 ≤ D) (pos : 0 < η) (small : η ≤ δ n)
    (scale : 100 ≤ (D:ℝ)*η) (few : (k:ℝ) ≤ η*n)
    (top : k+2 ≤ stop n) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (gap : Grows S R (k+1) L) (large : 1 ≤ L)
    (fail : ¬Grows S (R+(3*r+3*r)) (k+2) (D^5*L)) :
    ∃ P G H d, Full S r k P G H d ∧ (1-2*η)*n*d ≤ (G.card:ℝ) := by
  unfold Grows at fail
  push Not at fail
  obtain ⟨X,Z,push,sizes,cost⟩ := fail
  let Y := nextSet S (3*r) X
  let W := nextSet S (3*r) Y
  have f : Push S (3*r) X Y := first_push S _ X
  have g : Push S (3*r) Y W := first_push S _ Y
  have h : Push S R W Z := by
    rw [←add_assoc] at push
    exact further hR (by positivity) (further (by positivity) (by positivity) push)
  have room := hn.toLarge.room ((stop_first hn).trans (Babai.Alt.Boot.first_stage hn.toLarge).top)
  let N := Fintype.card (Tuples n (k+1))
  have n0 : 0 < N := Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb (by omega)⟩
  let d := (D+2)*Z.card/(D*N)
  have d0 : d*(D*N) ≤ (D+2)*Z.card := Nat.div_mul_le_self _ _
  let X' := X ∩ clip W d
  have z : D*(Z.card-X'.card) ≤ Z.card :=
    clipped_size (d:=d) enough hR n0 W (f.includes.trans g.includes) h gap large rfl cost
  have d1 : 100*d ≤ 51*(n-(k+1)) := by
    refine upper_ratio enough n0 z (card_le_card (show X' ⊆ X from inter_subset_left)) ?_ d0
    have b := card_add_card_compl Z
    rw [tuple_card,Nat.descFactorial_succ,←tuple_card] at b
    change _ ≤ (n-(k+1))*Fintype.card (Tuples n (k+1))
    omega
  have act : Push S (3*r) X' (clip Y d) := clip_action f g d
  have dp : 0 < d := by
    have p := enough
    have u : 2*(Z.card-X'.card) ≤ Z.card :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ D)).trans z
    have y := card_le_card push.includes
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < X'.card)
    have v := act.includes hx
    apply Nat.pos_of_ne_zero
    intro c
    have mem : x ∈ heavyTuples (pick 0 (by simp)) Y d := by
      refine mem_filter.mpr ⟨(mem_sdiff.mp v).1,?_⟩
      rw [c]
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_sdiff.mp v).1,rfl⟩⟩
    exact (mem_sdiff.mp v).2 (mem_union_left _ mem)
  have w : (1-η)*(d:ℝ)*N ≤ X'.card := by
    rw [mul_assoc,←Nat.cast_mul]
    apply lower_ratio enough pos scale z
    exact (show d*N*D = d*(D*N) by ring).le.trans d0
  obtain ⟨p,hp⟩ := best pos few (by omega) w
  have paid : #(univ.image p) = k := by rw [card_image_of_injective _ p.injective];simp
  refine ⟨_,_,_,_,⟨dp,d1,paid,?_,clipped_bound Y p d,?_,?_,slice_action act p⟩,hp⟩
  · exact image_subset_image (filter_subset_filter _ act.includes)
  · linarith only [hp,mul_le_mul_of_nonneg_right small (show 0 ≤ (n:ℝ)*d by positivity)]
  intro x y mem
  obtain ⟨u,_,rfl,rfl,rfl⟩ := slice_iff.mp mem
  constructor <;> intro e <;> obtain ⟨i,_,he⟩ := mem_image.mp e <;>
    change u i.succ.succ = _ at he <;> have a := congrArg Fin.val (u.injective he) <;>
    simp at a

theorem obstruction (hn : Tall n) (top : k+2 ≤ stop n) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (gap : Grows S R (k+1) L) (large : 1 ≤ L)
    (fail : ¬Grows S (R+(3*r+3*r)) (k+2) (toll*L)) :
    ∃ P G H d, Full S r k P G H d := by
  have scale : (pad:ℝ)*δ n=100 := by
    rw [pad,δ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    rw [mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  obtain ⟨P,G,H,d,a,_⟩ := scaled_obstruction hn pad_large (tiny hn).1 le_rfl scale.ge
    (δ_root hn (by omega : k ≤ stop n)) top hr hR gap large fail
  exact ⟨P,G,H,d,a⟩

end Diameter250.Initial
