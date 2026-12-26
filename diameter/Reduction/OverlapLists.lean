import Reduction.Records

/-! Two records can share the same unknown word. The alphabet charges
relative to the two auxiliary pools multiply, as do the list bounds. -/

noncomputable section
open Finset Classical
namespace Babai.Alt.Overlap

variable {n p q : ℕ} {s₁ s₂ L₁ L₂ : ℝ}

theorem join_lists {B : Finset (A n)} {P : Tuples n (p+q)}
    {T₁ T₂ R₁ R₂ : Type} {D₁ : Finset T₁} {D₂ : Finset T₂}
    {ρ₁ : A n × T₁ → R₁} {ρ₂ : A n × T₂ → R₂}
    {ok₁ : A n → T₁ → Prop} {ok₂ : A n → T₂ → Prop}
    (hb : B.Nonempty) (sl : 0 ≤ s₁) (_sr : 0 ≤ s₂) (lr : 0 ≤ L₂)
    (l : Report.Lists (B ×ˢ D₁) ρ₁ s₁ (B.card:ℝ) ok₁ (observing (cut p q P).1) L₁)
    (r : Report.Lists (B ×ˢ D₂) ρ₂ s₂ (B.card:ℝ) ok₂ (observing (cut p q P).2) L₂) :
    Report.Lists (B ×ˢ (D₁ ×ˢ D₂)) (fun z => (ρ₁ (z.1,z.2.1),ρ₂ (z.1,z.2.2)))
      (s₁*s₂) (B.card:ℝ) (fun v d => ok₁ v d.1 ∧ ok₂ v d.2) (observing P) (L₁*L₂) := by
  let : DecidableEq (R₁ × R₂) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  let : DecidableEq (Tuples n (p+q)) := Classical.typeDecidableEq _
  let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  let : DecidableEq (Tuples n q) := Classical.typeDecidableEq _
  let code (z : A n × T₁ × T₂) := (ρ₁ (z.1,z.2.1),ρ₂ (z.1,z.2.2))
  have sub : ((B ×ˢ (D₁ ×ˢ D₂)).image code) ⊆
      (B ×ˢ D₁).image ρ₁ ×ˢ (B ×ˢ D₂).image ρ₂ := by
    intro u hu
    obtain ⟨⟨x,a,b⟩,h,rfl⟩ := mem_image.mp hu
    obtain ⟨hx,h⟩ := mem_product.mp h
    obtain ⟨ha,hb'⟩ := mem_product.mp h
    exact mem_product.mpr ⟨mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hx,ha⟩,rfl⟩,
      mem_image.mpr ⟨(x,b),mem_product.mpr ⟨hx,hb'⟩,rfl⟩⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,a,b⟩ h ⟨y,c,d⟩ h' e (e' : x = y)
    subst y
    obtain ⟨hx,h⟩ := mem_product.mp h
    obtain ⟨ha,hb'⟩ := mem_product.mp h
    obtain ⟨_,h'⟩ := mem_product.mp h'
    obtain ⟨hc,hd⟩ := mem_product.mp h'
    have ac := l.reverse (x,a) (mem_product.mpr ⟨hx,ha⟩) (x,c)
      (mem_product.mpr ⟨hx,hc⟩) (congrArg Prod.fst e) rfl
    have bd := r.reverse (x,b) (mem_product.mpr ⟨hx,hb'⟩) (x,d)
      (mem_product.mpr ⟨hx,hd⟩) (congrArg Prod.snd e) rfl
    rw [(Prod.mk.inj ac).2,(Prod.mk.inj bd).2]
  · have hp : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
    have h₁ := l.count
    have h₂ := r.count
    rw [card_product,Nat.cast_mul,mul_assoc,mul_comm _ (B.card:ℝ)] at h₁ h₂
    have c₁ := le_of_mul_le_mul_left h₁ hp
    have c₂ := le_of_mul_le_mul_left h₂ hp
    have H := mul_le_mul c₁ c₂ (by positivity) (by positivity)
    have H' := card_le_card sub
    rw [card_product] at H'
    have H'' := (Nat.cast_le (α:=ℝ)).mpr H'
    rw [Nat.cast_mul] at H''
    refine (mul_le_mul_of_nonneg_right (H''.trans H) hp.le).trans_eq ?_
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    ring
  · intro u hu v
    obtain ⟨u₁,u₂⟩ := mem_product.mp (sub hu)
    have h₁ := l.predict _ u₁ v
    have h₂ := r.predict _ u₂ v
    rw [mul_comm L₁ L₂]
    refine le_trans ?_ (mul_le_mul h₂ h₁ (Nat.cast_nonneg _) lr)
    rw [mul_comm]
    rw [← Nat.cast_mul,← card_product]
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (cut p q) ?_ (cut_inj p q).injOn
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x,a,b⟩,h,rfl⟩ := mem_image.mp hx
    simp only [mem_filter] at h
    obtain ⟨hc,ha',hb'⟩ := h
    obtain ⟨hw,he⟩ := mem_filter.mp hc
    obtain ⟨hx,hd⟩ := mem_product.mp hw
    obtain ⟨ha,hb''⟩ := mem_product.mp hd
    refine mem_product.mpr ⟨mem_image.mpr ⟨x,?_,rfl⟩,mem_image.mpr ⟨x,?_,rfl⟩⟩
    · exact mem_image.mpr ⟨(x,a),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hx,ha⟩,congrArg Prod.fst he⟩,ha'⟩,rfl⟩
    · exact mem_image.mpr ⟨(x,b),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hx,hb''⟩,congrArg Prod.snd he⟩,hb'⟩,rfl⟩

end Babai.Alt.Overlap
end
