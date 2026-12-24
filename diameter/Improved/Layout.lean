import Improved.Band

/-!
# Choosing all the integer parameters for one doubling

Choose the width h and the number of temporarily added coordinates j as
multiples of m, rounding both up. The free block uses about 49.5 percent
of the indices and the rotating blocks use about 0.4 percent.
-/
noncomputable section
open Real Filter Babai.Alt GroupDiameter
namespace Diameter250.Shuffle
variable {n t b h k m s j v : ℕ}

structure Layout (n t b h k m s j : ℕ) : Prop where
  band : Band n t
  mp : 0 < m
  hp : 0 < h
  sk : s ≤ k
  half : 2*(h+b*m) ≤ t
  width : k*m = h
  size : s*m = j
  wide : 495/1000 * (t:ℝ) ≤ h
  many : (t:ℝ) ≤ 250*b*(m:ℝ)
  low : log (t:ℝ)^2 ≤ m
  cap : (m:ℝ) ≤ 2*log (t:ℝ)^2
  added : 244/1000*amount n t ≤ j
  limit : (j:ℝ) ≤ 245/1000 * amount n t

lemma rounded {x : ℝ} (hx : 0 ≤ x) (hm : 0 < (m:ℝ)) :
    x ≤ (⌈x/m⌉₊:ℝ)*m ∧ (⌈x/m⌉₊:ℝ)*m ≤ x+m := by
  refine ⟨(div_le_iff₀ hm).mp (Nat.le_ceil _),?_⟩
  have z := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hx hm.le)) hm
  rw [add_mul,div_mul_cancel₀ _ hm.ne',one_mul] at z
  exact z.le

theorem layout (d : Band n t) : ∃ b h k m s j, Layout n t b h k m s j := by
  let m := ⌈log (t:ℝ)^2⌉₊
  let b := ⌈(t/250:ℝ)/m⌉₊
  let k := ⌈(495/1000*(t:ℝ))/m⌉₊
  let s := ⌈(244/1000*amount n t)/m⌉₊
  have l := d.roomy.plus
  have p := d.roomy.pos
  have a := d.positive
  have lo : log (t:ℝ)^2 ≤ m := Nat.le_ceil _
  have l1 : 1 ≤ log (t:ℝ) := by linarith only [d.roomy.L]
  have hi : (m:ℝ) ≤ 2*log (t:ℝ)^2 := by
    have c : (m:ℝ) < log (t:ℝ)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [c,one_le_pow₀ (n:=2) l1]
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) lo
  have ms : 1000*(m:ℝ) ≤ amount n t := by
    linarith only [hi,d.enough_small, pow_le_pow_right₀ l1 (by decide : (2:ℕ) ≤ 5),
      sq_nonneg (log (t:ℝ))]
  obtain ⟨bl,bh⟩ := rounded (by positivity : 0 ≤ (t/250:ℝ)) mp
  obtain ⟨kl,kh⟩ := rounded (by positivity : 0 ≤ 495/1000*(t:ℝ)) mp
  obtain ⟨sl,sh⟩ := rounded (by positivity : 0 ≤ 244/1000 * amount n t) mp
  have cap : (s:ℝ)*m ≤ 245/1000*amount n t := by
    unfold s; linarith only [sh,ms]
  refine ⟨b,k*m,k,m,s,s*m,d,Nat.cast_pos.mp mp,?_,?_,?_,rfl,rfl,?_,?_,lo,hi,?_,?_⟩
  · exact Nat.cast_pos (α:=ℝ) |>.mp (by rw [Nat.cast_mul]; exact lt_of_lt_of_le (by positivity) kl)
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ mp
    unfold k
    linarith only [cap,kl,d.tiny,p]
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    unfold k b
    linarith only [bh,kh,ms,d.tiny,p]
  · rwa [Nat.cast_mul]
  · unfold b; linarith only [bl]
  · rw [Nat.cast_mul]; exact sl
  · rw [Nat.cast_mul]; exact cap

end Diameter250.Shuffle
