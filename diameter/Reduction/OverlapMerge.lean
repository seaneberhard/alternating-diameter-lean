import Reduction.OverlapLists
import Reduction.OverlapCut
import Reduction.OverlapBatch

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical

variable {X Y : Type} {D : Finset X} {D' : Finset Y}

private lemma mean_split (μ : Law D) (ν : Law D') (f : X → ℝ) (g : Y → ℝ) :
    (μ.independent ν).mean (fun t => f t.1 * g t.2) = μ.mean f * ν.mean g := by
  change μ.mean (fun x => ν.mean (fun y => f x * g y)) = _
  simp_rw [ν.scale]
  rw [mul_comm,← μ.scale]
  exact μ.congr fun _ _ => mul_comm _ _

private lemma prob_split (μ : Law D) (ν : Law D') (P : X → Prop) (Q : Y → Prop) :
    (μ.independent ν).prob (fun t => P t.1 ∧ Q t.2) = μ.prob P * ν.prob Q := by
  simp only [Law.prob,bit_and]
  exact mean_split μ ν (fun x => bit (P x)) (fun y => bit (Q y))

private lemma uniform_split (hd : D.Nonempty) (hd' : D'.Nonempty)
    (P : X → Prop) (Q : Y → Prop) :
    (Law.uniform (hd.product hd')).prob (fun z => P z.1 ∧ Q z.2) =
      (Law.uniform hd).prob P * (Law.uniform hd').prob Q := by
  change ((D ×ˢ D').card:ℝ)⁻¹ * (∑ z ∈ D ×ˢ D', bit (P z.1 ∧ Q z.2)) =
    ((D.card:ℝ)⁻¹ * ∑ x ∈ D, bit (P x)) * ((D'.card:ℝ)⁻¹ * ∑ y ∈ D', bit (Q y))
  rw [card_product,Nat.cast_mul,sum_product]
  simp only [bit_and,← mul_sum,← sum_mul,mul_inv]
  ring

variable {n p q : ℕ} {B : Finset (A n)} {lo₁ hi₁ U₁ s₁ L₁ lo₂ hi₂ U₂ s₂ L₂ : ℝ}

/-- Run independent tests on disjoint prefix blocks, sharing the same word x. -/
def merge {P : Tuples n (p+q)} (hb : B.Nonempty)
    (a : Batch B (cut p q P).1 lo₁ hi₁ U₁ s₁ L₁)
    (b : Batch B (cut p q P).2 lo₂ hi₂ U₂ s₂ L₂)
    :
    Batch B P (lo₁*lo₂) (hi₁*hi₂) (U₁*U₂) (s₁*s₂) (L₁*L₂) where
  Index := a.Index × b.Index
  D := a.D ×ˢ b.D
  law := a.law.independent b.law
  E t v := a.E t.1 v ∧ b.E t.2 v
  Aux := a.Aux × b.Aux
  Symbol := a.Symbol × b.Symbol
  pool := a.pool ×ˢ b.pool
  ready := a.ready.product b.ready
  ok t v d := a.ok t.1 v d.1 ∧ b.ok t.2 v d.2
  code t z := (a.code t.1 (z.1,z.2.1),b.code t.2 (z.1,z.2.2))
  lower v := by
    let f := fun t => (Law.uniform a.ready).prob (a.ok t v)
    let g := fun t => (Law.uniform b.ready).prob (b.ok t v)
    refine le_trans ?_ (le_of_eq ((mean_split a.law b.law f g).symm.trans
      ((a.law.independent b.law).congr (fun t _ =>
        (uniform_split a.ready b.ready (a.ok t.1 v) (b.ok t.2 v)).symm))))
    exact mul_le_mul (a.lower v) (b.lower v) b.pos.1 (a.pos.1.trans (a.lower v))
  upper v := by
    rw [prob_split a.law b.law (fun t => a.E t v) (fun t => b.E t v)]
    exact mul_le_mul (a.upper v) (b.upper v) (b.law.prob_nonneg _) a.pos.2.1
  joint := by
    intro v w
    have he : (fun t : a.Index × b.Index =>
        (a.E t.1 v ∧ b.E t.2 v) ∧ (a.E t.1 w ∧ b.E t.2 w)) =
      (fun t => (a.E t.1 v ∧ a.E t.1 w) ∧ (b.E t.2 v ∧ b.E t.2 w)) :=
      funext fun _ => propext and_and_and_comm
    rw [he,prob_split a.law b.law (fun t => a.E t v ∧ a.E t w) (fun t => b.E t v ∧ b.E t w)]
    have hu := a.pos.2.2.1
    have hv := b.pos.2.2.1
    refine (mul_le_mul (a.joint v w) (b.joint v w) (b.law.prob_nonneg _)
      ((a.law.prob_nonneg _).trans (a.joint v w))).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (wt_cut P v w) (mul_nonneg hu hv)
  valid t ht v d hd ok := by
    obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
    obtain ⟨hd₁,hd₂⟩ := mem_product.mp hd
    exact ⟨a.valid _ ht₁ _ _ hd₁ ok.1,b.valid _ ht₂ _ _ hd₂ ok.2⟩
  reports t ht := by
    obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
    exact join_lists (P:=P) hb a.pos.2.2.2.1 b.pos.2.2.2.1 b.pos.2.2.2.2
      (a.reports _ ht₁) (b.reports _ ht₂)
  pos := by
    obtain ⟨al,ah,au,as',aw⟩ := a.pos
    obtain ⟨bl,bh,bu,bs,bw⟩ := b.pos
    exact ⟨mul_nonneg al bl,mul_nonneg ah bh,mul_nonneg au bu,mul_nonneg as' bs,mul_nonneg aw bw⟩

end Babai.Alt.Overlap
end
