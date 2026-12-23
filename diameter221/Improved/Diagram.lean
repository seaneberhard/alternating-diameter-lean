import Improved.Arcs

/-!
# Averaging over a prefix gives a dense slice
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}

variable {X Y Z : Finset (Tuples n (k+2))}

lemma δ_root (hn : Tall n) (h : k ≤ stop n) : (k:ℝ) ≤ δ n * n := by
  have p := hn.plus
  rw [δ,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  have e : (k:ℝ) ≤ log (n:ℝ) := by linarith only [Nat.cast_le (α:=ℝ) |>.mpr h,short_stop hn,hn.plus]
  apply le_trans (mul_le_mul_of_nonneg_right e p.le)
  rw [←sq]
  apply (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : (2:ℕ) ≤ 10)).trans
  exact hn.toRoom.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num :
    (1:ℝ)/10^12 ≤ 1)).trans (rpow_one _).le)

lemma best (hn : Tall n) (h : k ≤ stop n) (room : k ≤ n) (w : Shell S r X Y Z) :
    ∃ p : Tuples n k, (1-2*δ n) * n * degree Z ≤ (#(slice X p):ℝ) := by
  have one : Nonempty (Tuples n k) := ⟨Fin.castLEEmb room⟩
  have u := tiny hn
  have a : (1-2*δ n)*n ≤ (1-δ n)*((n-k:ℕ):ℝ) := by
    rw [Nat.cast_sub room]
    linarith only [δ_root hn h,mul_nonneg u.1.le (Nat.cast_nonneg (α:=ℝ) k)]
  have b : (degree Z:ℝ)*(↑(n-k:ℕ) * (Fintype.card (Tuples n k):ℝ)) ≤ Z.card := by
    have hd := Nat.div_mul_le_self Z.card (Fintype.card (Tuples n (k+1)))
    change degree Z * Fintype.card (Tuples n (k+1)) ≤ Z.card at hd
    rw [tuple_card,Nat.descFactorial_succ,←tuple_card] at hd
    exact_mod_cast hd
  have q : (∑ _ : Tuples n k, (1-2*δ n)*n*degree Z) ≤
      ∑ p : Tuples n k, (#(slice X p):ℝ) := by
    simp only [slice_card,sum_const,card_univ,nsmul_eq_mul]
    have total : (∑ p : Tuples n k, (#(atPrefix X p):ℝ)) = X.card := by
      unfold atPrefix
      exact_mod_cast (card_eq_sum_card_fiberwise (s:=X) (t:=univ)
        (f:=dropTwo) (fun _ _ => mem_univ _)).symm
    rw [total]
    apply le_trans _ w.flat
    apply le_trans _ (mul_le_mul_of_nonneg_left b (show 0 ≤ 1-δ n by linarith only [u.2]))
    linarith only [mul_le_mul_of_nonneg_right a
      (show 0 ≤ (degree Z:ℝ)*Fintype.card (Tuples n k) by positivity)]
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty q
  exact ⟨p,hp⟩

structure Full (S : Finset (A n)) (r : ℝ) (k : ℕ) (P : Finset (Fin n))
    (G H : Arcs n) (d : ℕ) : Prop where
  pos : 0 < d
  half : 2*d ≤ n-(k+1)
  pins : P.card = k
  sub : G ⊆ H
  bounded : Bounded H d
  edges : (1-2*δ n)*n*d ≤ (G.card:ℝ)
  avoids : ∀ {x y}, (x,y) ∈ G → x ∉ P ∧ y ∉ P
  acts : Action S r P G H

theorem obstruction (hn : Tall n) (top : k+2 ≤ stop n) (hr : 0 ≤ r)
    (reach : Reaches (ball S r) (Tuples n (k+1)))
    (miss : ¬Reaches (ball S (step n * r)) (Tuples n (k+2))) :
    ∃ P G H d, Full S r k P G H d := by
  have c := hn.toLarge.room ((stop_first hn).trans (Babai.Alt.Boot.first_stage hn.toLarge).top)
  obtain ⟨X,Y,Z,w⟩ := shell hn (by omega : k+1+2 ≤ n) hr reach miss
  obtain ⟨p,hp⟩ := best hn (by omega : k ≤ stop n) (by omega) w
  have paid : #(univ.image p) = k := by rw [card_image_of_injective _ p.injective];simp
  refine ⟨_,_,_,_,degree_pos (by omega) reach w,degree_top (by omega) w,
    paid,?_,slice_bound (by omega) reach w.last p,hp,?_,slice_action w.push p⟩
  · exact image_subset_image (filter_subset_filter _ w.inc)
  intro x y mem
  obtain ⟨u,_,rfl,rfl,rfl⟩ := slice_iff.mp mem
  constructor <;> intro e <;> obtain ⟨i,_,he⟩ := mem_image.mp e <;>
    change u i.succ.succ = _ at he <;> have a := congrArg Fin.val (u.injective he) <;>
    simp at a

end Diameter250.Initial
