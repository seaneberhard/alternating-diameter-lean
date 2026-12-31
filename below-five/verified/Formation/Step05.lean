import Formation.Step04

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Reduction/OverlapGram.lean -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q h k d : ℕ} {T : Type} {D : Finset T} {B C : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U L R τ β : ℝ} {u : Tuples n q → ℝ}


def lightPrice (n q : ℕ) (U J : ℝ) :=
  U * ((n:ℝ)^((53/100:ℝ)*q) * (patternLoss q * (slots n q)⁻¹) +
       (n:ℝ)^(-(11/100:ℝ)*q)*J)

def value (n q h : ℕ) (U J τ β : ℝ) :=
  2 * (slots n h * τ * √(lightPrice n q U J) +
    √(slots n h * β) * √(U * (J * (slots n h)⁻¹)))

/-- The same bound works for any choice of fibre after the tests are known. -/
theorem gram_average {c : ℝ}
    (hk : k+2 ≤ n) (hn : 2*k ≤ n) (kp : 2*p+6*q ≤ 3*k)
    (small : 2*(p:ℝ) ≤ (n:ℝ)^(4/100:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hu : Harmonic u)
    (norm : energy u ≤ 1) (off : Avoids P u)
    (hU : 0 ≤ U) (joint : Joint ρ E P U)
    {F : T → Finset (A n)} (ν : ∀ t, Law (F t)) (hc : 0 ≤ c)
    (test : ∀ h, q ≤ h → h ≤ 2*q → ∃ τ β, 0 ≤ τ ∧
      (∀ t, (ν t).Tail (Tuples n h) τ β) ∧ value n q h U (2*2^p) τ β ≤ c) :
    ρ.mean (fun t => μ.mean (fun v => bit (E t v)*energy (gram (ν t) (shifted u v)))) ≤
      countShapes q * c := by
  have win : Window μ P q (2*2^p) := fun {_} => window_bound hk hn kp small hm P
  have h1 : 1 ≤ n := by omega
  have li := light_moment h1 hU joint win hk hn (by omega) hm hu norm
  let g (z : Tuples n q × Tuples n q) (t : T) (v : A n) :=
    bit (E t v)*gram (ν t) (shifted u v) z ^ 2
  simp_rw [energy,mul_sum]
  have swap : (fun t => μ.mean (fun v => ∑ z, g z t v)) =
      (fun t => ∑ z, μ.mean (g z t)) :=
    funext fun t => μ.linear_sum univ (fun z => g z t)
  refine le_trans (congrArg ρ.mean swap).le ?_
  rw [ρ.linear_sum univ (fun z t => μ.mean (g z t))]
  refine shape_sum _ (fun z => ρ.lower _ _ (fun _ _ => μ.lower _ _
    (fun _ _ => mul_nonneg (bit_pos _) (sq_nonneg _)))) hc ?_
  intro h lo hi s hs
  obtain ⟨τ,β,ht,tail,price⟩ := test h lo hi
  have step := shape_bound μ E ρ ν ht tail norm off s hs li (heavy_moment h1 hU joint win hi)
  refine le_trans ?_ (step.trans price)
  rw [← ρ.linear_sum univ (fun z t => μ.mean (g (pairAt s z) t))]
  apply ρ.mono
  intro t _
  rw [← μ.linear_sum univ (fun z => g (pairAt s z) t)]
  apply μ.mono
  intro v _
  exact (mul_sum _ _ _).symm.le

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapBatch.lean -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p : ℕ}

/-- The sample x is shared. The test t and training randomness d are fresh. -/
structure Batch (B : Finset (A n)) (P : Tuples n p) (lo hi U s L : ℝ) where
  Index : Type
  D : Finset Index
  law : Law D
  E : Index → A n → Prop
  Aux : Type
  Symbol : Type
  pool : Finset Aux
  ready : pool.Nonempty
  ok : Index → A n → Aux → Prop
  code : Index → A n × Aux → Symbol
  lower : ∀ v, lo ≤ law.mean (fun t => (Law.uniform ready).prob (ok t v))
  upper : ∀ v, law.prob (fun t => E t v) ≤ hi
  joint : Joint law E P U
  valid : ∀ t ∈ D, ∀ v, ∀ d ∈ pool, ok t v d → E t v
  reports : ∀ t ∈ D, Report.Lists (B ×ˢ pool) (code t) s (B.card:ℝ) (ok t) (observing P) L
  pos : 0 ≤ lo ∧ 0 ≤ hi ∧ 0 ≤ U ∧ 0 ≤ s ∧ 0 ≤ L

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapGain.lean -/
/-! Pay the list cost at the sampled auxiliary index before averaging. The
bound on the second moment can depend on the index, but holds on every
large fibre at that index. -/
noncomputable section

open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q : ℕ} {B C D : Finset (A n)} {μ : Law C} {P : Tuples n p}
  {lo hi U s L H c a : ℝ}

private lemma change_threshold (b : Batch B P lo hi U s L) (hb : B.Nonempty)
    (hh : 0 < H) (t : b.Index) (ht : t ∈ b.D) :
    Report.Lists (B ×ˢ b.pool) (b.code t) (s*H/B.card) H (b.ok t) (observing P) L := by
  have r := b.reports t ht
  have bn : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
  refine ⟨r.reverse,?_,r.predict⟩
  rw [← mul_div_assoc]
  apply (le_div_iff₀ bn).mpr
  exact le_trans (le_of_eq (mul_right_comm _ _ _))
    ((mul_le_mul_of_nonneg_right r.count hh.le).trans_eq (mul_assoc _ _ _))

private lemma average_root {T : Type} {D' : Finset T} (π₀ : Law D')
    (m r : T → ℝ) (hm : ∀ t ∈ D', 0 ≤ m t) (hr : ∀ t ∈ D', 0 ≤ r t)
    (upper : π₀.mean m ≤ hi) (avg : π₀.mean r ≤ c) (hc : 0 ≤ c) :
    π₀.mean (fun t => √(m t * r t)) ≤ √(hi*c) := by
  have mn := π₀.lower m 0 hm
  have eq := π₀.congr (f:=fun t => √(m t*r t))
    (g:=fun t => √(m t)*√(r t)) fun t ht => Real.sqrt_mul (hm t ht) _
  rw [eq]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg (mn.trans upper) hc)]
  refine (π₀.cauchy (fun t => √(m t)) (fun t => √(r t))).trans ?_
  rw [π₀.congr (f:=fun t => √(m t)^2) (g:=m) (fun t ht => Real.sq_sqrt (hm t ht)),
      π₀.congr (f:=fun t => √(r t)^2) (g:=r) (fun t ht => Real.sq_sqrt (hr t ht))]
  exact mul_le_mul upper avg (π₀.lower _ _ hr) (mn.trans upper)

private theorem batch_gain (hb : B.Nonempty) (hh : 0 < H) (hl : 0 < lo)
    (hL : 0 ≤ L) (hc : 0 ≤ c)
    (price : s * H / (B.card:ℝ) * hi + L*√(hi*c) ≤ lo*a)
    (b : Batch B P lo hi U s L)
    (u : Tuples n q → ℝ)
    (r : b.Index → ℝ) (hr : ∀ t ∈ b.D, 0 ≤ r t) (avg : b.law.mean r ≤ c)
    (cov : ∀ t ∈ b.D, ∀ J ⊆ B, H ≤ (J.card:ℝ) →
      Cost μ (b.E t) J (shifted u) (√(μ.prob (b.E t) * r t) * energy u))
    (g : A n → Tuples n p → Tuples n q → ℝ) :
    let f := fun v => (Law.uniform hb).mean fun x =>
      gain (shifted u v x) (g v (observing P v x))
    (∀ v ∈ C, 0 ≤ f v) → μ.mean f ≤ a * energy u := by
  intro f pos
  let m (t : b.Index) := μ.prob (b.E t)
  have up : b.law.mean m ≤ hi := by
    unfold m Law.prob
    rw [b.law.swap μ (fun t v => bit (b.E t v))]
    exact μ.cap _ _ (fun v _ => b.upper v)
  have root := average_root b.law m r (fun t _ => μ.prob_nonneg _) hr up avg hc
  let w (t : b.Index) (v : A n) := (Law.uniform b.ready).prob (b.ok t v)
  let S := s*H/(B.card:ℝ)
  have sn : 0 ≤ S := div_nonneg (mul_nonneg b.pos.2.2.2.1 hh.le) (Nat.cast_nonneg _)
  have bound : b.law.mean (fun t => μ.mean (fun v => w t v * f v)) ≤
      (lo*a)*energy u := by
    calc
      _ ≤ b.law.mean (fun t => (S*m t + L*√(m t*r t))*energy u) := by
        apply b.law.mono
        intro t ht
        exact (change_threshold b hb hh t ht).estimate hb b.ready (μ:=μ)
          (A:=b.E t) (Z:=shifted u) (u:=u) le_rfl (Real.sqrt_nonneg _) hL hh.le
          (fun v x => energy_action _ _) (fun v _ => b.valid t ht v) (cov t ht) g
      _ ≤ _ := by
        rw [b.law.times,b.law.mean_add,b.law.scale,b.law.scale]
        exact mul_le_mul_of_nonneg_right ((add_le_add (mul_le_mul_of_nonneg_left up sn)
          (mul_le_mul_of_nonneg_left root hL)).trans price) (energy_nonneg _)
  rw [b.law.swap μ (fun t v => w t v * f v)] at bound
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc]
  refine le_trans ?_ bound
  rw [← μ.scale]
  apply μ.mono
  intro v hv
  exact (mul_le_mul_of_nonneg_right (b.lower v) (pos v hv)).trans_eq
    (b.law.times _ _).symm

theorem batch_damp {μ : Law C}
    (hb : B.Nonempty) (len : ∀ v ∈ C, ∀ x ∈ B, v*x ∈ D)
    (hh : 0 < H) (hl : 0 < lo) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (price : s * H / (B.card:ℝ) * hi + L*√(hi*c) ≤ lo*a)
    (data : ∀ P : Tuples n p, ∃ b : Batch B P lo hi U s L,
      ∀ u : Tuples n q → ℝ, Harmonic u → Avoids P u → energy u ≤ 1 →
      ∃ r : b.Index → ℝ, (∀ t ∈ b.D, 0 ≤ r t) ∧ b.law.mean r ≤ c ∧
      ∀ t ∈ b.D, ∀ J ⊆ B, H ≤ (J.card:ℝ) → ∀ hj : J.Nonempty,
      μ.mean (fun v => bit (b.E t v) * energy (gram (Law.uniform hj) (shifted u v))) ≤ r t) :
    OnLayer (μ.product (Law.uniform hb) len) (p+q) a := by
  intro f hf
  let η := μ.product (Law.uniform hb) len
  rw [← energy_marginal (cut_inj p q) (η.act f),← η.act_marginal (cut_action p q),
    ← energy_marginal (cut_inj p q) f]
  apply product_rows
  intro P g
  let u := fun y => Babai.marginal (cut p q) f (P,y)
  obtain ⟨b,tests⟩ := data P
  obtain ⟨w,hw,ow,nw,eq⟩ := normalize (u:=u) (hf.rows P) (disjoint_cut f P)
  obtain ⟨r,hr,avg,cov⟩ := tests w hw ow nw
  refine batch_gain (μ:=μ) hb hh hl hL hc price b u r hr avg ?_ g
  intro t ht J sub big
  have hj : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le big))
  have cost := (Cost.of_gram hj le_rfl (Real.sqrt_nonneg _)
    (Real.sq_sqrt (mul_nonneg (μ.prob_nonneg _) (hr t ht))).symm.le
    (cov t ht J sub big hj)).scale (√(energy u))
  rw [Real.sq_sqrt (energy_nonneg _)] at cost
  have e : shifted u (G:=A n) =
      fun v x y => √(energy u) * shifted w v x y := by
    funext v x y
    exact congrFun eq _
  rw [e]
  exact cost

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapPins.lean -/
/-! Two membership tests cost one pin per distinct label in the union. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p k : ℕ} {B : Finset (A n)} {μ : Law B}

private lemma pin_cover (F : Finset (Fin n)) (P : Tuples n p) (V : A n)
    (h : pin P F V) (x : Fin n) (hx : x ∈ labels P) :
    (V⁻¹).val x ∈ F := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact h i

private lemma union_price (hn : 1 ≤ (n:ℝ)) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (P : Tuples n p) (v w : A n)
    {m : ℕ} (size : m + hits P v w = p * 2) :
    chargePins n F.card m ≤ (chargePins n F.card p)^2 * wt P (53/100) v w := by
  have pos := zero_lt_one.trans_le hn
  let a := 2*(F.card:ℝ)/n
  have ha : 1 ≤ a * (n:ℝ)^(53/100:ℝ) := by
    unfold a
    rw [div_mul_eq_mul_div,le_div_iff₀ pos,one_mul]
    have bound := mul_le_mul_of_nonneg_right hf
      (by positivity : 0 ≤ (n:ℝ)^(53/100:ℝ))
    rw [← Real.rpow_add pos,show (47/100:ℝ)+53/100 = 1 by norm_num,
      Real.rpow_one] at bound
    linarith only [pos, bound]
  have h := le_mul_of_one_le_right
    (by unfold a; positivity : 0 ≤ a^m) (one_le_pow₀ (n:=hits P v w) ha)
  rw [mul_pow,← mul_assoc,← pow_add,size,pow_mul] at h
  unfold wt
  rw [Real.rpow_mul_natCast pos.le]
  exact h

theorem pin_twice (hk : k+2 ≤ n) (large : 2*k ≤ n) (len : 2*p ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (P : Tuples n p) (v w : A n) :
    μ.prob (fun V => pin P (movedSet V F) v ∧ pin P (movedSet V F) w) ≤
      2 * (chargePins n F.card p)^2 * wt P (53/100) v w := by
  let U := labels (v⁻¹ • P) ∪ labels (w⁻¹ • P)
  let T : Tuples n U.card := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have size : U.card + hits P v w = p * 2 := by
    unfold U hits
    rw [card_union_add_card_inter]
    simp [labels, mul_two]
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have he : precision n k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
  rw [mul_assoc]
  refine (μ.prob_mono (Q:=pin T F) ?_).trans
    ((pin_upper (by omega) (by omega) T F (marginal hm hk (by omega)) he).trans
      (mul_le_mul_of_nonneg_left (union_price one F hf P v w size) (by norm_num)))
  intro V _ e i
  have hi : T i ∈ U := (U.equivFin.symm i).property
  rcases mem_union.mp hi with h|h
  · exact pin_cover F _ V ((moved_pin V v F P).mp e.1) _ h
  · exact pin_cover F _ V ((moved_pin V w F P).mp e.2) _ h

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapLists.lean -/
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
end

section
/- Reduction/OverlapCut.lean -/
/-! Within-block intersections are disjoint subsets of the full intersection. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap

variable {n p q : ℕ}

private lemma cut_left (P : Tuples n (p+q)) :
    labels (cut p q P).1 ⊆ labels P := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_map.mp hz
  exact mem_map.mpr ⟨Fin.castAdd q i, mem_univ _, rfl⟩

private lemma cut_right (P : Tuples n (p+q)) :
    labels (cut p q P).2 ⊆ labels P := by
  intro z hz
  obtain ⟨j, _, rfl⟩ := mem_map.mp hz
  exact mem_map.mpr ⟨Fin.natAdd p j, mem_univ _, rfl⟩

private lemma cut_disjoint (P : Tuples n (p+q)) :
    Disjoint (labels (cut p q P).1) (labels (cut p q P).2) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i, _, hi⟩ := mem_map.mp hz
  obtain ⟨j, _, hj⟩ := mem_map.mp hz'
  have e : P (Fin.castAdd q i) = P (Fin.natAdd p j) := hi.trans hj.symm
  have h := congrArg Fin.val (P.injective e)
  rw [Fin.val_castAdd, Fin.val_natAdd] at h
  omega

theorem hits_cut (P : Tuples n (p+q)) (v w : A n) :
    hits (cut p q P).1 v w + hits (cut p q P).2 v w ≤ hits P v w := by
  unfold hits
  have hd : Disjoint (labels (v⁻¹ • (cut p q P).1)) (labels (v⁻¹ • (cut p q P).2)) :=
    cut_disjoint (v⁻¹ • P)
  rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  apply card_le_card
  exact union_subset (inter_subset_inter (cut_left (v⁻¹ • P)) (cut_left (w⁻¹ • P)))
    (inter_subset_inter (cut_right (v⁻¹ • P)) (cut_right (w⁻¹ • P)))

theorem wt_cut (P : Tuples n (p+q)) (v w : A n) :
    wt (cut p q P).1 (53/100) v w * wt (cut p q P).2 (53/100) v w ≤
      wt P (53/100) v w := by
  rcases Nat.eq_zero_or_pos n with h|hn
  · subst n
    have zero {a : ℕ} (Q : Tuples 0 a) : hits Q v w = 0 := by
      unfold hits
      exact Nat.eq_zero_of_le_zero (by simpa using
        (card_le_univ (labels (v⁻¹ • Q) ∩ labels (w⁻¹ • Q))))
    simp [wt, zero]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold wt
  rw [← rpow_add (zero_lt_one.trans_le h1), ← mul_add, ← Nat.cast_add]
  exact rpow_le_rpow_of_exponent_le h1
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hits_cut P v w)) (by norm_num))

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapMerge.lean -/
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
end

section
/- Reduction/OverlapFour.lean -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q h k d : ℕ} {T : Type} {D : Finset T} {B C : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U L R τ β : ℝ} {u : Tuples n q → ℝ}

variable {F : Finset (Fin n)} {s w ε : ℝ}

private lemma lower_one (r : Forecast B F s (B.card:ℝ) w)
    (P : Tuples n p) (hn : 1 ≤ n) (lf : 4*p ≤ F.card)
    (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2) (v : A n) :
    (1/4:ℝ)*((F.card:ℝ)/(4*n))^p ≤
      μ.mean (fun V => (Law.uniform r.ready).prob (r.ok V P v)) := by
  let law := Law.uniform r.ready
  let t (d : r.Aux) := μ.prob (pin (v⁻¹ • P) (r.good d))
  let a := (1/2:ℝ)*((F.card:ℝ)/(4*n))^p
  have lower (d : r.Aux) (_ : d ∈ r.pool) (hd : F.card ≤ 2*(r.good d).card) : a ≤ t d := by
    have g := pin_lower hn (v⁻¹ • P) (r.good d) (by omega) hm he
    refine le_trans ?_ g
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    have eq : (F.card:ℝ) ≤ 2*(r.good d).card := by exact_mod_cast hd
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right eq (Nat.cast_nonneg (α:=ℝ) n)])
  have avg := law.markov (f:=t) (fun _ _ => μ.prob_nonneg _) lower
  refine le_trans ?_
    ((mul_le_mul_of_nonneg_left r.often (by positivity)).trans (avg.trans_eq ?_))
  · unfold a; exact le_of_eq (by ring)
  exact law.swap μ (fun d V => bit (pin (v⁻¹ • P) (r.good d) V))


def Pack (B : Finset (A n)) (f m p : ℕ) (s w : ℝ) : Prop :=
  ∀ P : Tuples n p, Nonempty (Batch B P
    ((1/4:ℝ)^m*((f:ℝ)/(4*n))^p) (2^m*chargePins n f p)
    (2^m*(chargePins n f p)^2) (s^m) (w^p))

private theorem combine {m f i j : ℕ} (hb : B.Nonempty)
    (a : Pack B f m i s w) (b : Pack B f m j s w) :
    Pack B f (m+m) (i+j) s w := by
  intro P
  obtain ⟨a'⟩ := a (cut i j P).1
  obtain ⟨b'⟩ := b (cut i j P).2
  have H := merge (P:=P) hb a' b'
  simp only [pow_add,chargePins,mul_pow] at H ⊢
  refine ⟨?_⟩
  convert H using 1 <;> ring

private theorem combine_all {m f l : ℕ} (hb : B.Nonempty)
    (a : ∀ i ≤ l, Pack B f m i s w) (p : ℕ) (hp : p ≤ 2*l) :
    Pack B f (m+m) p s w := by
  have use := combine hb (a (p/2) (by omega)) (a (p-p/2) (by omega))
  rwa [show p/2+(p-p/2)=p by omega] at use

theorem four (hk : k+2 ≤ n) (large : 2*k ≤ n) (hb : B.Nonempty)
    (hk1 : 1 ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (lf : 4*k ≤ F.card)
    (r : Forecast B F s (B.card:ℝ) w) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (len : p ≤ 4*(k/2)) : Pack B F.card 4 p s w := by
  have first (i : ℕ) (hi : i ≤ k/2) : Pack B F.card 1 i s w := by
    intro Q
    simp only [pow_one]
    refine ⟨⟨_,_,μ,fun V v => pin Q (movedSet V F) v,r.Aux,r.Symbol,r.pool,r.ready,
      (fun V => r.ok V Q),r.code,?_,?_,pin_twice hk large (by omega) hm F hf Q,
      ?_,fun _ hV => r.reports Q hV,?_⟩⟩
    · exact lower_one r Q (by omega) (by omega) (marginal hm hk (show i ≤ k by omega)) (half_precision hk hk1)
    · intro v
      have eq : (fun V => pin Q (movedSet V F) v) = pin (v⁻¹ • Q) F :=
        funext fun V => propext (moved_pin V v F Q)
      rw [eq]
      exact pin_upper (by omega) (by omega) _ _ (marginal hm hk (by omega))
        (by linarith [half_precision hk hk1])
    · intro V _ v d hd ok
      exact (moved_pin V v F Q).mpr fun j => r.sub d hd (ok j)
    · unfold chargePins
      exact ⟨by positivity,by positivity,by positivity,hs,by positivity⟩
  exact combine_all hb (combine_all hb first) p (by omega)

end Babai.Alt.Overlap
end
end

section
/- Reduction/OverlapDouble.lean -/
/-!
# Two promotions with one transition threshold

All the hypotheses on the samples, the list sizes, and the transitions concern
the original ball. Only the law of the outer permutation changes in step two.
-/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q h k d : ℕ} {T : Type} {D : Finset T} {B C : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U L R τ β : ℝ} {u : Tuples n q → ℝ}

open Rates Vtlean.NonVN
variable {F : Finset (Fin n)} {s H w σ a r : ℝ} {S : Finset (A n)}

/-- A single heavy-entry threshold at every relevant degree. -/
def TailInput (B : Finset (A n)) (q : ℕ) (H σ : ℝ) : Prop :=
  ∀ h, q ≤ h → h ≤ 2*q → ∀ J ⊆ B, H ≤ (J.card:ℝ) → ∀ hj : J.Nonempty,
    (Law.uniform hj).Tail (Tuples n h) (threshold n h (2/100)) (decay n h σ)

/-- Finite numerical inequalities. The same bounds work for either step. -/
def Prices (n k q f b : ℕ) (s H w σ a : ℝ) : Prop :=
  ∀ p : ℕ, p+q ≤ 2*k →
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ h, q ≤ h → h ≤ 2*q →
        value n q h (2^4*(chargePins n f p)^2) (2*2^p)
          (threshold n h (2/100)) (decay n h σ) ≤ c) ∧
      s^4 * H / (b:ℝ) * (2^4*chargePins n f p) +
        w^p * √((2^4*chargePins n f p)*(countShapes q*c)) ≤
        (1/4:ℝ)^4*((f:ℝ)/(4*n))^p * rate n (2*k) a

structure Inputs (B : Finset (A n)) (F : Finset (Fin n)) (k q : ℕ)
    (s H w σ a : ℝ) : Prop where
  big : 4*k ≤ n
  room : 4*(k:ℝ) ≤ (n:ℝ)^(4/100:ℝ)
  start : 1 ≤ k
  many : (n:ℝ)^(47/100:ℝ) ≤ F.card
  enough : 4*k ≤ F.card
  report : Nonempty (Forecast B F s (B.card:ℝ) w)
  hpos : 0 < H
  cap : H ≤ (B.card:ℝ)
  width : 0 ≤ w
  budget : 0 ≤ s
  ratepos : 0 < a
  ratele : a ≤ 20
  tail : TailInput B q H σ
  price : Prices n k q F.card B.card s H w σ a

theorem layer {D' : Finset (A n)} {ξ : Law C}
    (cfg : Inputs B F k q s H w σ a)
    (hb : B.Nonempty) (len : ∀ v ∈ C, ∀ x ∈ B, v*x ∈ D')
    (startMix : μ.Mixes (Tuples n k) (precision n k))
    (dk : d ≤ 2*k)
    (hm : ξ.Mixes (Tuples n d) (precision n d))
    (top : p+q ≤ 2*k) (split : p ≤ 4*(k/2)) (cover : 2*p+6*q ≤ 3*d) :
    OnLayer (ξ.product (Law.uniform hb) len) (p+q) (rate n d a) := by
  have big := cfg.big
  have kp := cfg.start
  have nn : 1 ≤ n := by omega
  have one := Nat.one_le_cast (α:=ℝ) |>.mpr nn
  have fl := cfg.enough
  have fpos : 0 < (F.card:ℝ) := by exact_mod_cast (by omega : 0 < F.card)
  obtain ⟨rpt⟩ := cfg.report
  have packs := four (by omega) (by omega) hb kp startMix cfg.many cfg.enough rpt
    cfg.budget cfg.width split
  obtain ⟨c,hc,tests,price⟩ := cfg.price p top
  have up : rate n (2*k) a ≤ rate n d a := by
    unfold rate
    exact inv_anti₀ (by positivity)
      (rpow_le_rpow_of_exponent_le one (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr dk) cfg.ratepos.le))
  have fin := price.trans (mul_le_mul_of_nonneg_left up (by positivity))
  have cn : 0 ≤ countShapes q*c := by unfold countShapes; positivity
  refine batch_damp (U:=2^4*(chargePins n F.card p)^2) hb len cfg.hpos (by positivity)
    (pow_nonneg cfg.width _) cn fin ?_
  intro P
  obtain ⟨b⟩ := packs P
  refine ⟨b,?_⟩
  intro u hu off norm
  refine fibre_choice b.law B cfg.hpos cfg.cap
    (fun t J hj => ξ.mean (fun v => bit (b.E t v) * energy (gram (Law.uniform hj) (shifted u v))))
    (fun t _ _ => ξ.lower _ _ (fun v _ => mul_nonneg (bit_pos _) (energy_nonneg _))) ?_
  intro Js ready sub high
  have small : 2*(p:ℝ) ≤ (n:ℝ)^(4/100:ℝ) :=
    le_trans (by exact_mod_cast (by omega : 2*p ≤ 4*k)) cfg.room
  refine gram_average (by omega) (by omega) cover small hm hu norm off
    (by positivity) b.joint (fun t => Law.uniform (ready t)) hc ?_
  intro h lo hi
  exact ⟨_,_,threshold_nn _ _ _,fun t => cfg.tail h lo hi _ (sub t) (high t) (ready t),
    tests h lo hi⟩

def repetitions (a : ℝ) := ⌈44/a⌉₊

theorem promote {t : ℕ}
    (cfg : Inputs (ball S r) F k q s H w σ a)
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (orig : Level S r k) (level : Level S R d)
    (kd : k ≤ d) (dt : d ≤ t) (tk : t ≤ 2*k)
    (len : t ≤ 4*(k/2)+q) (cover : 2*t+4*q ≤ 3*d) :
    Level S ((repetitions a:ℝ)*(R+r)) t := by
  have kp := cfg.start
  have big := cfg.big
  have hn : 1 ≤ n := by omega
  have ht : t+2 ≤ n := by omega
  obtain ⟨_,μ₀,startMix⟩ := orig
  obtain ⟨_,ξ,hm⟩ := level
  have hb : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  have length : ∀ v ∈ ball S R, ∀ x ∈ ball S r, v*x ∈ ball S (R+r) :=
    fun _ hv _ hx => mem_ball_mul hR hr hv hx
  have base := (hm.damps.mono (precision_rate hn cfg.ratele)).right (Law.uniform hb) length
  have new : ∀ j, d < j → j ≤ t →
      OnLayer (ξ.product (Law.uniform hb) length) j (rate n d a) := by
    intro j dj jt
    let p := j-q
    have eq : j = p+q := by unfold p; omega
    rw [eq]
    exact layer cfg hb length startMix (by omega) hm (by omega) (by omega) (by omega)
  have dp := all_layers dt ht base new
  have nn : 0 ≤ rate n d a := by unfold rate; positivity
  obtain ⟨η,hη⟩ := iterate_damping _ (by positivity) nn dp (repetitions a)
  have en : 44 ≤ a*(repetitions a:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ cfg.ratepos).mp (Nat.le_ceil _)
  have ne : Nonempty (Tuples n t) := ⟨Fin.castLEEmb (by omega)⟩
  exact ⟨ht,η,hη.mixes (pow_nonneg nn _) (by unfold precision; positivity)
    (rate_power hn (by omega) (by omega) en)⟩

/-- Doubling in exactly two passes. There is no second call to a growth or
separation assumption. Every multiplier counts original generators. -/
theorem doubling (hk : 72 ≤ k) (hr : 0 ≤ r)
    (cfg : Inputs (ball S r) F k (k/24) s H w σ a)
    (orig : Level S r k) :
    Level S ((repetitions a:ℝ)*(2*(repetitions a:ℝ)+1)*r) (2*k) := by
  have first := promote (d:=k) (t:=7*k/5) cfg hr hr orig orig
    le_rfl (by omega) (by omega) (by omega) (by omega)
  have second := promote (t:=2*k) cfg hr (by positivity) orig first
    (by omega) (by omega) le_rfl (by omega) (by omega)
  exact second.radius (le_of_eq (by ring))

end Babai.Alt.Overlap
end
end

section
/- Reduction/DirectBase.lean -/
/-! A finite comparison for the joint prefix tests in the reading version.
The weight a is signed. A test A asks only for all matches in A.
No independence of the match events, or positivity of the weights, is assumed. -/
open Finset
noncomputable section
namespace Babai.Alt.Prefix
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]

/-- Knowing all the containment sums controls every bounded function of
the match set. The cost is at most three per position. -/
theorem kernel (P : Finset I) (S : Ω → Finset I) (a : Ω → ℝ)
    (K : Finset I → ℝ) (M ε : ℝ)
    (bounded : ∀ A ⊆ P, |K A| ≤ M)
    (tests : ∀ A ⊆ P, |∑ x, if A ⊆ S x then a x else 0| ≤ ε) :
    |∑ x, a x * K (S x ∩ P)| ≤ 3 ^ P.card * M * ε := by
  induction P using Finset.induction_on generalizing a K M with
  | empty =>
    have ht := tests ∅ (by simp)
    simp only [empty_subset, ↓reduceIte] at ht
    have hb := bounded ∅ (by simp)
    simp only [inter_empty, ← sum_mul, abs_mul, card_empty, pow_zero, one_mul]
    rw [mul_comm M]
    exact mul_le_mul ht hb (abs_nonneg _) ((abs_nonneg _).trans ht)
  | @insert i P hi ih =>
    let d : Finset I → ℝ := fun A => K (insert i A) - K A
    let a' : Ω → ℝ := fun x => if i ∈ S x then a x else 0
    have psub : P ⊆ insert i P := subset_insert _ _
    have small := ih a K M (fun A h => bounded A (h.trans psub))
      (fun A h => tests A (h.trans psub))
    have bd : ∀ A ⊆ P, |d A| ≤ 2*M := by
      intro A h
      exact (abs_sub _ _).trans ((add_le_add (bounded _ (insert_subset_insert i h))
        (bounded _ (h.trans psub))).trans_eq (two_mul M).symm)
    have tst : ∀ A ⊆ P, |∑ x, if A ⊆ S x then a' x else 0| ≤ ε := by
      intro A h
      have eq : (∑ x, if A ⊆ S x then a' x else 0) =
          ∑ x, if insert i A ⊆ S x then a x else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases e : i ∈ S x <;> simp [a', insert_subset_iff, e]
      rw [eq]
      exact tests _ (insert_subset_insert i h)
    have big := ih a' d (2*M) bd tst
    have split : (∑ x, a x * K (S x ∩ insert i P)) =
        (∑ x, a x * K (S x ∩ P)) + ∑ x, a' x * d (S x ∩ P) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases e : i ∈ S x
      · have eq : S x ∩ insert i P = insert i (S x ∩ P) := by
          ext j
          by_cases h : j = i <;> simp [h,e]
        rw [eq]
        simp only [a', e, ↓reduceIte, d]
        ring
      · have eq : S x ∩ insert i P = S x ∩ P := by
          ext j
          by_cases h : j = i <;> simp [h,e]
        simp [eq, a', e]
    rw [split, card_insert_of_notMem hi, pow_succ]
    exact (abs_add_le _ _).trans ((add_le_add small big).trans_eq (by ring))

/-- Only low order signed tests and the absolute mass at the cutoff are
needed. In the application a is the signed law times a fourth power,
and S x records the positions at which two inverse prefixes meet. -/
theorem cutoff (P : Finset I) (S : Ω → Finset I) (a : Ω → ℝ)
    (K : Finset I → ℝ) (M ε r : ℝ) (b : ℕ)
    (support : ∀ x, S x ⊆ P) (bounded : ∀ A ⊆ P, |K A| ≤ M)
    (low : ∀ A ⊆ P, A.card ≤ b → |∑ x, if A ⊆ S x then a x else 0| ≤ ε)
    (tail : ∀ A ⊆ P, A.card = b → (∑ x, if A ⊆ S x then |a x| else 0) ≤ r) :
    |∑ x, a x * K (S x)| ≤ 3 ^ P.card * M * max ε r := by
  have tests : ∀ A ⊆ P, |∑ x, if A ⊆ S x then a x else 0| ≤ max ε r := by
    intro A h
    rcases le_or_gt A.card b with small | large
    · exact (low A h small).trans (le_max_left _ _)
    obtain ⟨D, hd, eq⟩ := exists_subset_card_eq large.le
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      ((tail D (hd.trans h) eq).trans (le_max_right _ _)))
    apply sum_le_sum
    intro x _
    by_cases hx : A ⊆ S x
    · simp [hx, hd.trans hx]
    · by_cases hdx : D ⊆ S x <;> simp [hx, hdx]
  have result := kernel P S a K M (max ε r) bounded tests
  simpa only [fun x => inter_eq_left.mpr (support x)] using result

variable {R Z : Type} [Fintype R] [Fintype Z]

/-- Expand a squared comparison before estimating it. U can be an
arbitrary array, in particular a vector of fourth products. -/
theorem expand (p : R → ℝ) (L : R → Ω → ℝ) (ξ : Ω → ℝ) (U : Ω → Z → ℝ) :
    (∑ r, p r * ∑ z, (∑ v, ξ v * L r v * U v z)^2) =
      ∑ w, ξ w * ∑ v, (ξ v * ∑ z, U v z * U w z) * ∑ r, p r * L r v * L r w := by
  simp only [sq, mul_sum, sum_mul]
  conv_lhs =>
    arg 2; ext r
    rw [sum_comm]
    arg 2; ext w
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro z _
  ring

/-- The signed tests and one absolute tail bound give a mean square
comparison. The two-copy kernel here is exact (uniform auxiliaries). -/
theorem compare (P : Finset I) (S : Ω → Ω → Finset I)
    (p : R → ℝ) (L : R → Ω → ℝ) (ξ : Ω → ℝ) (U : Ω → Z → ℝ)
    (K : Ω → Finset I → ℝ) (M ε r : ℝ) (b : ℕ)
    (support : ∀ w v, S w v ⊆ P)
    (pair : ∀ w v, (∑ t, p t * L t v * L t w) = K w (S w v))
    (bounded : ∀ w A, A ⊆ P → |K w A| ≤ M)
    (low : ∀ w A, A ⊆ P → A.card ≤ b →
      |∑ v, if A ⊆ S w v then ξ v * ∑ z, U v z * U w z else 0| ≤ ε)
    (tail : ∀ w A, A ⊆ P → A.card = b →
      (∑ v, if A ⊆ S w v then |ξ v * ∑ z, U v z * U w z| else 0) ≤ r) :
    (∑ t, p t * ∑ z, (∑ v, ξ v * L t v * U v z)^2) ≤
        (∑ w, |ξ w|) * (3 ^ P.card * M * max ε r) := by
  rw [expand, sum_mul]
  apply sum_le_sum
  intro w _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simp_rw [pair w]
  exact cutoff P (S w) (fun v => ξ v * ∑ z, U v z * U w z)
    (K w) M ε r b (support w) (bounded w) (low w) (tail w)


end Babai.Alt.Prefix
end

open Finset Real
noncomputable section
namespace Babai.Alt.Direct
open Classical
variable {n p q : ℕ} {G : Type} {B C : Finset G}
def diff (μ : Law B) (ν : Law C) (x : G) : ℝ := μ.weight x - ν.weight x
def meets (P : Tuples n p) (D : Fin p → Finset (Fin n)) (v : A n) : Finset (Fin p) :=
  univ.filter fun i => (v⁻¹ • P) i ∈ D i
def idx (I : Finset (Fin p)) : Fin I.card ↪ Fin p :=
  I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
abbrev Vec (n q : ℕ) := (Tuples n q × Tuples n q) × (Tuples n q × Tuples n q)
def vec (u : Tuples n q → ℝ) (v : A n) :=
  squareVec (squareVec (Overlap.moved u v))
def dot4 (u : Tuples n q → ℝ) (v w : A n) :=
  pairing (vec u v) (vec u w)
def delta {B C : Finset (A n)} (μ : Law B) (ν : Law C)
    (E : A n → Prop) (u : Tuples n q → ℝ) :=
  fun z => ∑ v, diff μ ν v * bit (E v) * vec u v z
end Babai.Alt.Direct
end
end

section
/- Reduction/DirectNorm.lean -/
/-! Euclidean operator norm in the same counting measure as the Gram estimate. -/

noncomputable section
open Finset Real
namespace Babai.Alt.Direct

variable {n q : ℕ}

/-- Absolute bilinear values on the two Euclidean unit balls. -/
def gramValues (C : Tuples n q × Tuples n q → ℝ) : Set ℝ :=
  {r | ∃ x y : Tuples n q → ℝ, energy x ≤ 1 ∧ energy y ≤ 1 ∧
    r = |pairing C (fun z => x z.1 * y z.2)|}

/-- The Euclidean operator norm, defined also when the tuple space is empty. -/
def gramNorm (C : Tuples n q × Tuples n q → ℝ) : ℝ := sSup (gramValues C)

private lemma zero_value (C : Tuples n q × Tuples n q → ℝ) : 0 ∈ gramValues C := by
  exact ⟨0, 0, by simp [energy], by simp [energy], by simp [pairing]⟩

private lemma values_le (C : Tuples n q × Tuples n q → ℝ) :
    ∀ r ∈ gramValues C, r ≤ √(energy C) := by
  rintro _ ⟨x, y, hx, hy, rfl⟩
  have prod : energy (fun z : Tuples n q × Tuples n q => x z.1 * y z.2) =
      energy x * energy y := by
    unfold energy
    rw [Fintype.sum_prod_type, sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_pow _ _ _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine (pairing_sq _ _).trans (mul_le_of_le_one_right (energy_nonneg _) ?_)
  rw [prod]
  exact (mul_le_of_le_one_right (energy_nonneg _) hy).trans hx

theorem le_gramNorm (C : Tuples n q × Tuples n q → ℝ)
    {x y : Tuples n q → ℝ} (hx : energy x ≤ 1) (hy : energy y ≤ 1) :
    |pairing C (fun z => x z.1 * y z.2)| ≤ gramNorm C :=
  le_csSup ⟨_, values_le C⟩ ⟨x, y, hx, hy, rfl⟩

theorem gramNorm_nonneg (C : Tuples n q × Tuples n q → ℝ) : 0 ≤ gramNorm C :=
  le_csSup ⟨_, values_le C⟩ (zero_value C)

/-- The square of the Euclidean operator norm is at most the sum of
the squares of all entries. No symmetry assumption is needed. -/
theorem gramNorm_sq (C : Tuples n q × Tuples n q → ℝ) : (gramNorm C)^2 ≤ energy C := by
  have h : gramNorm C ≤ √(energy C) := csSup_le ⟨0, zero_value C⟩ (values_le C)
  exact (pow_le_pow_left₀ (gramNorm_nonneg C) h 2).trans_eq
    (Real.sq_sqrt (energy_nonneg C))

end Babai.Alt.Direct
end
end

section
/- Reduction/DirectBlock.lean -/
/-! The exact one-block kernel for the two independent prefix tests of §10. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Direct
open Classical Overlap

variable {n p k m f : ℕ} {B : Finset (A n)} {μ : Law B} {ε : ℝ}

def blockK (n f p m : ℕ) : ℝ :=
  slots f (2*p-m) * (slots n (2*p-m))⁻¹

theorem blockK_nonneg (n f p m : ℕ) : 0 ≤ blockK n f p m := by
  unfold blockK slots
  positivity

private lemma pin_labels (F : Finset (Fin n)) (P : Tuples n p) (V : A n) :
    pin P F V ↔ ∀ x ∈ labels P, (V⁻¹).val x ∈ F := by
  constructor
  · intro h x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact h i
  intro h i
  exact h (P i) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)

/-- Test all distinct preimages in one tuple. This is an equality of events
even if the two copies overlap or the set F is too small. -/
theorem block_kernel (hk : k+2 ≤ n) (_large : 2*k ≤ n) (len : 2*p ≤ k)
    (_he : 0 ≤ ε) (hm : μ.Mixes (Tuples n k) ε)
    (F : Finset (Fin n)) (P : Tuples n p) (v w : A n) :
    |μ.prob (fun V => pin P (movedSet V F) v ∧ pin P (movedSet V F) w) -
      blockK n F.card p (Overlap.hits P v w)| ≤ ε * blockK n F.card p (Overlap.hits P v w) := by
  -- The exact comparison itself needs neither of these numerical bounds.
  let U := labels (v⁻¹ • P) ∪ labels (w⁻¹ • P)
  let T : Tuples n U.card := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have lab : labels T = U := by
    apply eq_of_subset_of_card_le _ (by simp [labels])
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (U.equivFin.symm i).property
  have size : U.card + Overlap.hits P v w = 2*p := by
    unfold U Overlap.hits
    rw [card_union_add_card_inter]
    simp [labels, two_mul]
  have event : μ.prob (fun V => pin P (movedSet V F) v ∧ pin P (movedSet V F) w) =
      μ.prob (pin T F) := by
    apply μ.prob_congr
    intro V _
    rw [moved_pin, moved_pin, pin_labels, pin_labels, pin_labels, lab]
    constructor
    · rintro ⟨a,b⟩ x hx
      exact (mem_union.mp hx).elim (a x) (b x)
    intro h
    exact ⟨fun x hx => h x (mem_union_left _ hx), fun x hx => h x (mem_union_right _ hx)⟩
  have bounds := pin_cost T F (marginal hm hk (by omega))
  rw [event, blockK, show 2*p - Overlap.hits P v w = U.card by omega, abs_le]
  constructor <;> linarith only [bounds.1, bounds.2]

/-- Sampling distinct elements without replacement can only lower the
probability of landing entirely in a fixed set. -/
private lemma slots_fraction (hf : f ≤ n) (t : ℕ) :
    slots f t * (slots n t)⁻¹ ≤ ((f:ℝ)/n)^t := by
  induction t with
  | zero => simp [slots]
  | succ t ih =>
    have ratio : ((f-t:ℕ):ℝ) / ((n-t:ℕ):ℝ) ≤ (f:ℝ)/n := by
      by_cases h : t < f
      · have htn : t < n := h.trans_le hf
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
          Nat.cast_sub h.le, Nat.cast_sub htn.le]
        nlinarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) (Nat.cast_nonneg (α:=ℝ) t)]
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt h), Nat.cast_zero, zero_div]
      positivity
    have step (a : ℕ) : slots a (t+1) = ((a-t:ℕ):ℝ) * slots a t := by
      simp only [slots, Nat.descFactorial_succ, Nat.cast_mul]
    rw [step, step, mul_inv, mul_mul_mul_comm, ← div_eq_mul_inv, pow_succ']
    exact mul_le_mul ratio ih (by unfold slots; positivity) (by positivity)

/-- Keep the exact normalization (f/n)^(2p) and charge only actual matches. -/
theorem block_exact_size (hn : 1 ≤ n) (hm : m ≤ p) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) :
    blockK n F.card p m ≤ ((F.card:ℝ)/n)^(2*p) * (n:ℝ)^((53/100:ℝ)*(m:ℝ)) := by
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ha : 1 ≤ ((F.card:ℝ)/n) * (n:ℝ)^(53/100:ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pos, one_mul]
    have bound := mul_le_mul_of_nonneg_right hf
      (by positivity : 0 ≤ (n:ℝ)^(53/100:ℝ))
    rw [← Real.rpow_add pos, show (47/100:ℝ)+53/100 = 1 by norm_num,
      Real.rpow_one] at bound
    exact bound
  have h := le_mul_of_one_le_right
    (by positivity : 0 ≤ ((F.card:ℝ)/n)^(2*p-m)) (one_le_pow₀ (n:=m) ha)
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega),
    ← Real.rpow_mul_natCast pos.le] at h
  exact (slots_fraction (show F.card ≤ n by simpa using card_le_univ F) _).trans h

theorem block_size (hn : 1 ≤ n) (hm : m ≤ p) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) :
    blockK n F.card p m ≤ (chargePins n F.card p)^2 * (n:ℝ)^((53/100:ℝ)*(p:ℝ)) := by
  refine (block_exact_size hn hm F hf).trans (mul_le_mul ?_ ?_ (by positivity) (sq_nonneg _))
  · rw [mul_comm 2 p, pow_mul, chargePins]
    apply pow_le_pow_left₀ (by positivity) _ 2
    apply pow_le_pow_left₀ (by positivity) _ p
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) F.card]) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num))

end Babai.Alt.Direct
end
end

section
/- Reduction/DirectSplit.lean -/
/-! The two within-block overlaps are functions of a single set of matches. -/
noncomputable section
open Finset
namespace Babai.Alt.Direct

variable {n h p : ℕ}

private def blockCount (e : Fin h ↪ Fin p) (I : Finset (Fin p)) : ℕ :=
  (univ.filter fun a => e a ∈ I).card

private lemma blockCount_le (e : Fin h ↪ Fin p) (I : Finset (Fin p)) :
    blockCount e I ≤ h := by
  simpa only [blockCount, Fintype.card_fin] using card_le_univ (univ.filter fun a => e a ∈ I)

private lemma blockCount_meets (P : Tuples n p) (D : Fin p → Finset (Fin n))
    (e : Fin h ↪ Fin p) (v w : A n)
    (same : ∀ a, D (e a) = Overlap.labels (w⁻¹ • face e P)) :
    blockCount e (meets P D v) = Overlap.hits (face e P) v w := by
  let U := univ.filter fun a => e a ∈ meets P D v
  have mem (a : Fin h) : a ∈ U ↔ (v⁻¹ • face e P) a ∈ Overlap.labels (w⁻¹ • face e P) := by
    rw [← same a]
    simp only [U, meets, mem_filter, mem_univ, true_and]
    rfl
  have eq : U.map (v⁻¹ • face e P) =
      Overlap.labels (v⁻¹ • face e P) ∩ Overlap.labels (w⁻¹ • face e P) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_map.mpr ⟨a, mem_univ _, rfl⟩, (mem a).mp ha⟩
    · intro hz
      obtain ⟨left, right⟩ := mem_inter.mp hz
      obtain ⟨a, _, rfl⟩ := mem_map.mp left
      exact mem_map.mpr ⟨a, (mem a).mpr right, rfl⟩
  rw [Overlap.hits, ← eq, card_map]
  rfl

/-- Matches are tested only against the corresponding block of the other
inverse prefix. Cross-block coincidences do not affect either count. -/
theorem split_meets (i j : ℕ) (P : Tuples n (i+j)) (w : A n) :
    ∃ (D : Fin (i+j) → Finset (Fin n)) (m₁ m₂ : Finset (Fin (i+j)) → ℕ),
      (∀ a, D a ⊆ Overlap.labels (w⁻¹ • P)) ∧
      (∀ I, m₁ I ≤ i ∧ m₂ I ≤ j) ∧
      ∀ v : A n, m₁ (meets P D v) = Overlap.hits (cut i j P).1 v w ∧
        m₂ (meets P D v) = Overlap.hits (cut i j P).2 v w := by
  let D := fun a : Fin (i+j) =>
    if a.val < i then Overlap.labels (w⁻¹ • (cut i j P).1) else Overlap.labels (w⁻¹ • (cut i j P).2)
  refine ⟨D, blockCount (Fin.castAddEmb j), blockCount (Fin.natAddEmb i), ?_,
    fun I => ⟨blockCount_le _ I, blockCount_le _ I⟩, ?_⟩
  · intro a z hz
    unfold D at hz
    split at hz
    · obtain ⟨b, _, rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨Fin.castAdd j b, mem_univ _, rfl⟩
    · obtain ⟨b, _, rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨Fin.natAdd i b, mem_univ _, rfl⟩
  · intro v
    refine ⟨blockCount_meets P D (Fin.castAddEmb j) v w ?_,
      blockCount_meets P D (Fin.natAddEmb i) v w ?_⟩
    · intro a
      exact ite_eq_left (show (Fin.castAdd j a).val < i from a.isLt)
    · intro a
      exact ite_eq_right (show ¬ (Fin.natAdd i a).val < i by rw [Fin.val_natAdd]; omega)

end Babai.Alt.Direct
end
end

section
/- Reduction/DirectJoint.lean -/
/-! Joint containment for two independent auxiliary permutations in §10. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Direct
open Overlap

variable {n k i j : ℕ} {B : Finset (A n)} {μ : Law B}

def jointEvent (P : Tuples n (i+j)) (F : Finset (Fin n)) (t : A n × A n) (v : A n) :=
  pin (cut i j P).1 (movedSet t.1 F) v ∧ pin (cut i j P).2 (movedSet t.2 F) v

private lemma independent_pair (μ : Law B) (L R : A n → Prop) :
    (μ.independent μ).prob (fun t => L t.1 ∧ R t.2) = μ.prob L * μ.prob R := by
  rw [Law.independent_prob, mul_comm, show μ.prob L = μ.mean (fun x => bit (L x)) from rfl, ← μ.scale]
  apply μ.congr
  intro x _
  change μ.prob (fun y => L x ∧ R y) = μ.prob R * bit (L x)
  by_cases h : L x
  · simp [h]
  rw [μ.zero_prob fun _ _ a => h a.1, bit_no h, mul_zero]

/-- Only the two auxiliaries are independent. Each must pass both copies. -/
theorem joint_factor (μ : Law B) (P : Tuples n (i+j)) (F : Finset (Fin n)) (v w : A n) :
    (μ.independent μ).prob (fun t => jointEvent P F t v ∧ jointEvent P F t w) =
    μ.prob (fun V => pin (cut i j P).1 (movedSet V F) v ∧ pin (cut i j P).1 (movedSet V F) w) *
    μ.prob (fun V => pin (cut i j P).2 (movedSet V F) v ∧ pin (cut i j P).2 (movedSet V F) w) := by
  rw [← independent_pair]
  apply Law.prob_congr
  intro t _
  exact and_and_and_comm

private lemma relative_product {a b x y e : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (he' : e ≤ 1)
    (ha : |a-x| ≤ e*x) (hb : |b-y| ≤ e*y) :
    |a*b-x*y| ≤ 3*e*(x*y) := by
  have hby : |b| ≤ 2*y := by
    calc
      |b| = |b-y+y| := by rw [sub_add_cancel]
      _ ≤ |b-y|+|y| := abs_add_le _ _
      _ ≤ e*y+y := add_le_add hb (abs_of_nonneg hy).le
      _ ≤ 2*y := by linarith only [mul_le_mul_of_nonneg_right he' hy]
  calc
    _ = |(a-x)*b+x*(b-y)| := by congr 1; ring
    _ ≤ |(a-x)*b|+|x*(b-y)| := abs_add_le _ _
    _ ≤ (e*x)*(2*y)+x*(e*y) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx]
      exact add_le_add (mul_le_mul ha hby (abs_nonneg _) (mul_nonneg he hx))
        (mul_le_mul_of_nonneg_left hb hx)
    _ = _ := by ring

/-- Use the paper's exact prefix scale before charging any additional factors. -/
theorem joint_kernel_exact (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (F : Finset (Fin n)) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (P : Tuples n (i+j)) (w : A n) :
    let M := (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^((53/100:ℝ)*↑(i+j))
    ∃ (D : Fin (i+j) → Finset (Fin n)) (K : Finset (Fin (i+j)) → ℝ),
      (∀ a, D a ⊆ labels (w⁻¹ • P)) ∧ (∀ I, |K I| ≤ M) ∧
      ∀ v, |(μ.independent μ).prob (fun t => jointEvent P F t v ∧ jointEvent P F t w) -
        K (meets P D v)| ≤ 3*precision n k*M := by
  intro M
  obtain ⟨D,m₁,m₂,hD,hlen,hits⟩ := split_meets i j P w
  let K := fun I => blockK n F.card i (m₁ I) * blockK n F.card j (m₂ I)
  have hn : 1 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : 0 ≤ precision n k := by unfold precision; positivity
  have bound (I) : K I ≤ M := by
    obtain ⟨ha,hb⟩ := hlen I
    refine (mul_le_mul (block_exact_size hn ha F hf) (block_exact_size hn hb F hf)
      (blockK_nonneg _ _ _ _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hn',
      show 2*i + 2*j = (i+j)*2 by omega, pow_mul, ← mul_add, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.add_le_add ha hb)) (by norm_num)))
      (sq_nonneg _)
  refine ⟨D,K,hD,?_,?_⟩
  · intro I
    have pos : 0 ≤ K I := mul_nonneg (blockK_nonneg _ _ _ _) (blockK_nonneg _ _ _ _)
    rw [abs_of_nonneg pos]
    exact bound I
  intro v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound (meets P D v)) (by positivity))
  unfold K
  rw [joint_factor, (hits v).1, (hits v).2]
  exact relative_product (blockK_nonneg _ _ _ _) (blockK_nonneg _ _ _ _) he
    (precision_lt hk₁ (by omega)).le
    (block_kernel hk large hi he hm F (cut i j P).1 v w)
    (block_kernel hk large hj he hm F (cut i j P).2 v w)

/-- The unnormalised joint event in the scale used by the prefix estimates. -/
theorem joint_kernel (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (F : Finset (Fin n)) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (P : Tuples n (i+j)) (w : A n) :
    let M := (chargePins n F.card (i+j))^2 * (n:ℝ)^((53/100:ℝ)*↑(i+j))
    ∃ (D : Fin (i+j) → Finset (Fin n)) (K : Finset (Fin (i+j)) → ℝ),
      (∀ a, D a ⊆ labels (w⁻¹ • P)) ∧ (∀ I, |K I| ≤ M) ∧
      ∀ v, |(μ.independent μ).prob (fun t => jointEvent P F t v ∧ jointEvent P F t w) -
        K (meets P D v)| ≤ 3*precision n k*M := by
  intro M
  obtain ⟨D,K,hD,bound,err⟩ := joint_kernel_exact hk large hk₁ hi hj hm F hf P w
  have hM : (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^((53/100:ℝ)*↑(i+j)) ≤ M := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity) _ 2
    apply pow_le_pow_left₀ (by positivity) _ (i+j)
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) F.card]) (by positivity)
  exact ⟨D,K,hD,fun I => (bound I).trans hM,fun v => (err v).trans
    (mul_le_mul_of_nonneg_left hM (by unfold precision; positivity))⟩

end Babai.Alt.Direct
end
end

section
/- Reduction/ReadBessel.lean -/
/-! §11. Successful predictions give a list of input prefixes. Every
direction is tested on the entire record fibre, without any orthogonality
assumption on the different directions. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading
open Classical Direct

variable {n p q i j : ℕ} {B : Finset (A n)} {T R : Type} {D : Finset T}
  {ρ : A n × T → R} {ok : A n → T → Prop} {P : Tuples n p}
  {s h L : ℝ} {E : Prop}

def prefixes (B : Finset (A n)) (D : Finset T) (ρ : A n × T → R) (r : R)
    (ok : A n → T → Prop) (P : Tuples n p) (v : A n) : Finset (Tuples n p) :=
  letI : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  (Report.keep (B ×ˢ D) ρ r (ok v)).image (observing P v)

/-- For the recorded outcome, the true input prefix occurs among the
possibilities whenever the independent prediction succeeds. -/
theorem success_pointwise (P : Tuples n p) (v : A n)
    (valid : ∀ d ∈ D, ok v d → E)
    (u : Tuples n q → ℝ) (e : Tuples n p → Tuples n q → ℝ)
    {r : R} {z : A n × T} (hz : z ∈ Report.cell (B ×ˢ D) ρ r) :
    bit (ok v z.2) * pairing (shifted u v z.1) (e (observing P v z.1)) ^ 2 ≤
      bit E * ∑ y ∈ prefixes B D ρ r ok P v, pairing (shifted u v z.1) (e y) ^ 2 := by
  by_cases good : ok v z.2
  · have pin := valid _ (mem_product.mp (mem_filter.mp hz).1).2 good
    let : DecidableEq (A n) := Classical.typeDecidableEq _
    let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
    have mem : observing P v z.1 ∈ prefixes B D ρ r ok P v := by
      change observing P v z.1 ∈ (Report.keep (B ×ˢ D) ρ r (ok v)).image (observing P v)
      unfold Report.keep
      exact mem_image_of_mem _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hz,good⟩))
    rw [bit_yes good, bit_yes pin, one_mul, one_mul]
    exact single_le_sum (f := fun y => pairing (shifted u v z.1) (e y) ^ 2)
      (fun _ _ => sq_nonneg _) mem
  rw [bit_no good, zero_mul]
  exact mul_nonneg (bit_pos _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The norm on the posterior fibre. The empty case is never sampled. -/
def posteriorNorm (H : Finset (A n)) (Z : A n → Tuples n q → ℝ) : ℝ :=
  if hH : H.Nonempty then gramNorm (gram (Law.uniform hH) Z) else 0

private lemma posterior_direction (H : Finset (A n)) (Z : A n → Tuples n q → ℝ)
    (e : Tuples n q → ℝ) (he : energy e ≤ 1) :
    ∑ x ∈ H, pairing (Z x) e ^ 2 ≤ H.card * posteriorNorm H Z := by
  by_cases hH : H.Nonempty
  · rw [posteriorNorm, dite_eq_left hH]
    apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hH) : 0 < (H.card:ℝ))).mp
    change (Law.uniform hH).mean (fun x => pairing (Z x) e ^ 2) ≤ _
    rw [gram_pair]
    exact (le_abs_self _).trans (le_gramNorm _ he he)
  rw [not_nonempty_iff_eq_empty.mp hH]
  simp

/-- With the two records fixed, average over every word in the fibre,
including those for which the prediction fails. -/
theorem success_fibre (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L)
    (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u : Tuples n q → ℝ) (e : Tuples n p → Tuples n q → ℝ)
    (he : ∀ y, energy (e y) ≤ 1)
    (r : R) (hr : r ∈ (B ×ˢ D).image ρ) :
    ∑ z ∈ Report.cell (B ×ˢ D) ρ r,
        bit (ok v z.2) * pairing (shifted u v z.1) (e (observing P v z.1)) ^ 2 ≤
      ∑ _z ∈ Report.cell (B ×ˢ D) ρ r,
        L * (bit E * posteriorNorm (Report.words (B ×ˢ D) ρ r) (shifted u v)) := by
  let H := Report.words (B ×ˢ D) ρ r
  let Z := shifted u v
  let S := prefixes B D ρ r ok P v
  have width : (S.card:ℝ) ≤ L := by
    let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
    exact rpt.predict _ hr v
  have pos : 0 ≤ posteriorNorm H Z := by
    unfold posteriorNorm
    split
    · exact gramNorm_nonneg _
    exact le_rfl
  have all : ∑ x ∈ H, ∑ y ∈ S, pairing (Z x) (e y) ^ 2 ≤
      L * (H.card * posteriorNorm H Z) := by
    rw [sum_comm]
    refine (sum_le_sum fun y _ => posterior_direction H Z (e y) (he y)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right width (mul_nonneg (Nat.cast_nonneg _) pos)
  have fold : (∑ z ∈ Report.cell (B ×ˢ D) ρ r, ∑ y ∈ S, pairing (Z z.1) (e y) ^ 2) =
      ∑ x ∈ H, ∑ y ∈ S, pairing (Z x) (e y) ^ 2 :=
    by
      let : DecidableEq (A n) := Classical.typeDecidableEq _
      exact (sum_image (f := fun x => ∑ y ∈ S, pairing (Z x) (e y) ^ 2)
        (rpt.reverse.unique r)).symm
  refine (sum_le_sum fun _ hz => success_pointwise P v valid u e hz).trans ?_
  rw [← mul_sum, fold, sum_const, nsmul_eq_mul, ← rpt.reverse.size r]
  exact (mul_le_mul_of_nonneg_left all (bit_pos E)).trans_eq (by unfold H Z; ring)

/-- Before seeing the record the word and auxiliary data are independent.
After seeing it the success indicator has been removed, leaving the pin. -/
theorem success_average (hb : B.Nonempty) (hd : D.Nonempty)
    (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L)
    (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u : Tuples n q → ℝ) (e : Tuples n p → Tuples n q → ℝ)
    (he : ∀ y, energy (e y) ≤ 1) :
    (Law.uniform hd).prob (ok v) *
      (Law.uniform hb).mean (fun x => pairing (shifted u v x) (e (observing P v x)) ^ 2) ≤
      L * (bit E * (Law.uniform (hb.product hd)).mean (fun z =>
        posteriorNorm (Report.words (B ×ˢ D) ρ (ρ z)) (shifted u v))) := by
  let W := B ×ˢ D
  let law := Law.uniform (hb.product hd)
  let f (x : A n) := pairing (shifted u v x) (e (observing P v x)) ^ 2
  let g (r : R) := posteriorNorm (Report.words W ρ r) (shifted u v)
  have indep : (Law.uniform hd).prob (ok v) * (Law.uniform hb).mean f =
      law.mean (fun z => bit (ok v z.2) * f z.1) := by
    unfold law
    rw [Law.uniform_pair hb hd, ← Law.scale]
    apply Law.congr
    intro x _
    change (Law.uniform hd).mean (fun d => bit (ok v d)) * f x =
      (Law.uniform hd).mean (fun d => bit (ok v d) * f x)
    rw [mul_comm, ← Law.scale]
    exact Law.congr _ fun d _ => mul_comm _ _
  rw [indep, ← Law.scale, ← Law.scale]
  change (W.card:ℝ)⁻¹ * (∑ z ∈ W, bit (ok v z.2) * f z.1) ≤
    (W.card:ℝ)⁻¹ * (∑ z ∈ W, L * (bit E * g (ρ z)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Report.fold (W:=W) (ρ:=ρ) (fun z => bit (ok v z.2) * f z.1),
      ← Report.fold (W:=W) (ρ:=ρ) (fun z => L * (bit E * g (ρ z)))]
  apply sum_le_sum
  intro r hr
  refine (success_fibre rpt v valid u e he r hr).trans_eq ?_
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

/-- Both records use the same unknown word. Their success events depend
only on the auxiliary choices, and their list sizes multiply. -/
theorem two_record_bound {F : Finset (Fin n)} {w : ℝ}
    (r : Forecast B F s (B.card:ℝ) w) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hb : B.Nonempty) (P : Tuples n (i+j))
    (V : A n × A n) (hV : V ∈ B ×ˢ B) (v : A n)
    (u : Tuples n q → ℝ) (e : Tuples n (i+j) → Tuples n q → ℝ)
    (he : ∀ y, energy (e y) ≤ 1) :
    let ok := fun v (d : r.Aux × r.Aux) =>
      r.ok V.1 (cut i j P).1 v d.1 ∧ r.ok V.2 (cut i j P).2 v d.2
    let ρ := fun z : A n × r.Aux × r.Aux =>
      (r.code V.1 (z.1,z.2.1), r.code V.2 (z.1,z.2.2))
    (Law.uniform (r.ready.product r.ready)).prob (ok v) *
      (Law.uniform hb).mean (fun x => pairing (shifted u v x) (e (observing P v x)) ^ 2) ≤
      w^(i+j) * (bit (jointEvent P F V v) *
        (Law.uniform (hb.product (r.ready.product r.ready))).mean (fun z =>
          posteriorNorm (Report.words (B ×ˢ (r.pool ×ˢ r.pool)) ρ (ρ z)) (shifted u v))) := by
  intro ok ρ
  obtain ⟨h₁,h₂⟩ := mem_product.mp hV
  have both := Overlap.join_lists (P:=P) hb hs hs (pow_nonneg hw j)
    (r.reports (cut i j P).1 h₁) (r.reports (cut i j P).2 h₂)
  rw [pow_add]
  refine success_average hb (r.ready.product r.ready) both v ?_ u e he
  intro d hd good
  obtain ⟨hd₁,hd₂⟩ := mem_product.mp hd
  exact ⟨(moved_pin _ _ _ _).mpr fun a => r.sub _ hd₁ (good.1 a),
    (moved_pin _ _ _ _).mpr fun a => r.sub _ hd₂ (good.2 a)⟩

end Babai.Alt.Reading
end
end

section
/- Reduction/ReadGain.lean -/
/-! §11. Pass from the estimate on arbitrary unit directions to the
variational form used by product_rows. Test vectors need not be centred. -/
noncomputable section
open Finset Real
namespace Babai.Alt.Reading
open Direct

variable {n p q : ℕ} {B : Finset (A n)} {T R : Type} {D : Finset T}
  {ρ : A n × T → R} {ok : A n → T → Prop} {P : Tuples n p}
  {s h L : ℝ} {E : Prop}

/-- Normalize a possible test direction, including the zero vector. -/
private lemma direction (e : Tuples n q → ℝ) :
    ∃ t : Tuples n q → ℝ, energy t ≤ 1 ∧ e = fun y => √(energy e) * t y := by
  rcases (energy_nonneg e).eq_or_lt with zero | pos
  · refine ⟨e, by rw [← zero]; norm_num, ?_⟩
    rw [← zero, energy_zero zero.symm]
    ext y
    simp
  refine ⟨fun y => (√(energy e))⁻¹ * e y, ?_, ?_⟩
  · rw [energy_scale, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  ext y
  rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr pos).ne']

private lemma gain_direction (u w e t : Tuples n q → ℝ)
    (eq : u = fun y => √(energy u) * w y)
    (et : e = fun y => √(energy e) * t y) (v x : A n) :
    gain (shifted u v x) e ≤ pairing (shifted w v x) t ^ 2 * √(energy u) ^ 2 := by
  have scale : pairing (shifted u v x) e =
      (√(energy u) * √(energy e)) * pairing (shifted w v x) t := by
    unfold pairing shifted
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    have eq' (z : Tuples n q) : u z = √(energy u) * w z := congrFun eq z
    rw [eq', congrFun et y]
    ring
  rw [gain, scale]
  have a := sq_nonneg (pairing (shifted w v x) t * √(energy u) - √(energy e))
  rw [sub_sq, mul_pow, Real.sq_sqrt (energy_nonneg e)] at a
  linarith only [a]

/-- Use a normalized direction for each possible prefix. The membership
indicator stays inside the estimate, and only the final bound is scaled
back by the energy of the original section. -/
theorem success_gain (hb : B.Nonempty) (hd : D.Nonempty)
    (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L) (hL : 0 ≤ L)
    (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u w : Tuples n q → ℝ) (eq : u = fun y => √(energy u) * w y)
    (e : Tuples n p → Tuples n q → ℝ) :
    (Law.uniform hd).prob (ok v) *
      (Law.uniform hb).mean (fun x => gain (shifted u v x) (e (observing P v x))) ≤
      L * (bit E * (Law.uniform (hb.product hd)).mean (fun z =>
        posteriorNorm (Report.words (B ×ˢ D) ρ (ρ z)) (shifted w v))) * energy u := by
  choose t ht et using fun y => direction (e y)
  have bound := success_average hb hd rpt v valid w t ht
  refine le_trans ?_ (mul_le_mul bound (Real.sq_sqrt (energy_nonneg u)).le (sq_nonneg _)
    (mul_nonneg hL (mul_nonneg (bit_pos E) ?_)))
  · rw [mul_assoc, ← Law.times]
    apply mul_le_mul_of_nonneg_left _ ((Law.uniform hd).prob_nonneg _)
    exact (Law.uniform hb).mono fun x _ =>
      gain_direction u w _ _ eq (et (observing P v x)) v x
  apply Law.lower
  intro z _
  unfold posteriorNorm
  split
  · exact gramNorm_nonneg _
  exact le_rfl

end Babai.Alt.Reading
end
end

section
/- Reduction/ReadFibre.lean -/
/-! Section 9. A record contributes one to the unnormalised sum of
reciprocal fibre sizes. Here the word projection is injective on each
record cell, before imposing any success event. -/

noncomputable section
open Finset Real Classical Vtlean.NonVN
namespace Babai.Alt.Reading
namespace Fibre

section
variable {G T R : Type*} {W : Finset (G × T)} {ρ : G × T → R}

lemma cell_ready {i : R} (hi : i ∈ W.image ρ) :
    (Report.cell W ρ i).Nonempty := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  exact ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩

lemma words_ready {i : R} (hi : i ∈ W.image ρ) :
    (Report.words W ρ i).Nonempty :=
  (cell_ready hi).image _

/-- Conditional uniformity stated for all test functions on the word. -/
theorem conditional_uniform (recov : Report.Recovers W ρ)
    {i : R} (hi : i ∈ W.image ρ) (f : G → ℝ) :
    (Law.uniform (cell_ready hi)).mean (fun z => f z.1) =
      (Law.uniform (words_ready hi)).mean f := by
  change ((Report.cell W ρ i).card:ℝ)⁻¹ * (∑ z ∈ Report.cell W ρ i, f z.1) =
    ((Report.words W ρ i).card:ℝ)⁻¹ * ∑ x ∈ Report.words W ρ i, f x
  rw [recov.size,Report.words,sum_image (recov.unique i)]

/-- The numerator counts attained reports, even with unused symbols. -/
theorem reciprocal_eq (hW : W.Nonempty) (recov : Report.Recovers W ρ) :
    (Law.uniform hW).mean (fun z => ((Report.words W ρ (ρ z)).card:ℝ)⁻¹) =
      ((W.image ρ).card:ℝ) / W.card := by
  let f (z : G × T) := ((Report.words W ρ (ρ z)).card:ℝ)⁻¹
  change (W.card:ℝ)⁻¹ * (∑ z ∈ W, f z) = _
  rw [← Report.fold (W:=W) (ρ:=ρ) f,div_eq_inv_mul]
  congr 1
  have one (i : R) (hi : i ∈ W.image ρ) :
      ∑ z ∈ Report.cell W ρ i, f z = 1 := by
    have hp : 0 < ((Report.cell W ρ i).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (cell_ready hi))
    calc
      _ = ∑ _z ∈ Report.cell W ρ i, ((Report.words W ρ i).card:ℝ)⁻¹ := by
        exact sum_congr rfl fun z hz => by unfold f; rw [(mem_filter.mp hz).2]
      _ = 1 := by rw [sum_const,nsmul_eq_mul,recov.size,mul_inv_cancel₀ hp.ne']
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one]
end

/-- Interface for a joint Overlap batch, pointwise in its auxiliary index. -/
theorem batch_reciprocal {n p : ℕ} {P : Tuples n p} {B : Finset (A n)}
    {lo hi U s L : ℝ} (b : Overlap.Batch B P lo hi U s L)
    (hb : B.Nonempty) {v : b.Index} (hv : v ∈ b.D) :
    (Law.uniform (hb.product b.ready)).mean (fun z =>
      ((Report.words (B ×ˢ b.pool) (b.code v) (b.code v z)).card:ℝ)⁻¹) ≤
      s / B.card := by
  have h := b.reports v hv
  rw [reciprocal_eq _ h.reverse]
  have hp : 0 < ((B ×ˢ b.pool).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (hb.product b.ready))
  have hb' : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
  rw [div_le_div_iff₀ hp hb',mul_comm s]
  exact h.count

/-! Two records with three tests apiece. We allow arbitrary (fixed) V in
each test, in particular the same V on each block of three indices.
The exponent, training string and insertion index are all recorded. -/

open Decoder
variable {n t : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n}
  {F : Finset (Fin n)} {V : Fin 6 → A n}

abbrev Schedule (n t : ℕ) := Fin 6 → Block n t × ℕ × Fin (t+1)

def schedules (F : Finset (Fin n)) (t : ℕ) : Finset (Schedule n t) :=
  pool (pool F t ×ˢ Icc 1 (n^4) ×ˢ univ) 6

abbrev TrialSpace (n t : ℕ) := A n × Schedule n t × (Fin 6 → A n)

def space (B : Finset (A n)) (F : Finset (Fin n)) (t : ℕ) : Finset (TrialSpace n t) :=
  B ×ˢ (schedules F t ×ˢ pool B 6)

lemma schedules_ready (hn : 1 ≤ n) (hf : F.Nonempty) (t : ℕ) :
    (schedules F t).Nonempty :=
  pool_ready ((pool_ready hf t).product
    ((show (Icc 1 (n^4)).Nonempty from
      ⟨1,mem_Icc.mpr ⟨le_rfl,one_le_pow₀ hn⟩⟩).product univ_nonempty)) 6

lemma space_ready (S : Finset (A n)) (r : ℝ) (hn : 1 ≤ n) (hf : F.Nonempty) (t : ℕ) :
    (space (ball S r) F t).Nonempty := by
  have hb : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  exact hb.product ((schedules_ready hn hf t).product (pool_ready hb 6))

def record (g : A n) (V : Fin 6 → A n) (z : TrialSpace n t) :
    Schedule n t × (Fin 6 → Block n t × A n) :=
  (z.2.1,fun j => (outcome (z.2.2 j,(z.2.1 j).1),
    z.2.2 j * g^(z.2.1 j).2.1 * (V j)⁻¹ * z.1))

/-- Once X and the report are known, cancellation recovers each Y. -/
theorem reconstruct (g : A n) (V : Fin 6 → A n) (W : Finset (TrialSpace n t)) :
    Report.Recovers W (record g V) := by
  rintro ⟨x,d,y⟩ _ ⟨x',d',y'⟩ _ e (h : x = x')
  subst x'
  have hd : d = d' := congrArg Prod.fst e
  subst d'
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change y = y'
  funext j
  have a : y j * g^(d j).2.1 * (V j)⁻¹ * x =
           y' j * g^(d j).2.1 * (V j)⁻¹ * x :=
    congrArg (fun u => (u.2 j).2) e
  exact mul_right_cancel (mul_right_cancel (mul_right_cancel a))

lemma record_count (hr : 0 ≤ r) (powers : ShortPowers S r g (n^4))
    (hv : ∀ j, V j ∈ ball S r) (F : Finset (Fin n)) (t : ℕ) :
    ((space (ball S r) F t).image (record g V)).card ≤
      (schedules F t).card * (n^t * (ball S (4*r)).card)^6 := by
  let alphabet := schedules F t ×ˢ pool (pool (univ : Finset (Fin n)) t ×ˢ ball S (4*r)) 6
  have sub : (space (ball S r) F t).image (record g V) ⊆ alphabet := by
    intro a ha
    obtain ⟨⟨x,d,y⟩,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨hd,hy⟩ := mem_product.mp hy
    refine mem_product.mpr ⟨hd,pool_mem.mpr ?_⟩
    intro j
    have hh : (d j).2.1 ∈ Icc 1 (n^4) :=
      (mem_product.mp (mem_product.mp (pool_mem.mp hd j)).2).1
    obtain ⟨lo,hi⟩ := mem_Icc.mp hh
    have a := mem_ball_mul hr hr (pool_mem.mp hy j) (powers _ lo hi)
    have b := mem_ball_mul (add_nonneg hr hr) hr a (mem_ball_inv (hv j))
    refine mem_product.mpr ⟨pool_mem.mpr (fun i => mem_univ _),?_⟩
    exact ball_mono (by linarith : r+r+r+r ≤ 4*r)
      (mem_ball_mul (by positivity) hr b hx)
  simpa only [alphabet,card_product,pool_card,card_univ,Fintype.card_fin] using card_le_card sub

theorem six_reciprocal (hr : 0 ≤ r) (hn : 1 ≤ n) (hf : F.Nonempty)
    (powers : ShortPowers S r g (n^4)) (hv : ∀ j, V j ∈ ball S r) (t : ℕ) :
    (Law.uniform (space_ready S r hn hf t)).mean (fun z =>
      ((Report.words (space (ball S r) F t) (record g V) (record g V z)).card:ℝ)⁻¹) ≤
      ((n:ℝ)^t * (ball S (4*r)).card)^6 / ((ball S r).card:ℝ)^7 := by
  rw [reciprocal_eq _ (reconstruct g V _)]
  have hd : 0 < ((schedules F t).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (schedules_ready hn hf t))
  have hb : 0 < ((ball S r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  have hp : 0 < ((space (ball S r) F t).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (space_ready S r hn hf t))
  have count := (Nat.cast_le (α:=ℝ)).mpr (record_count hr powers hv F t)
  rw [div_le_div_iff₀ hp (pow_pos hb 7)]
  simp only [Nat.cast_mul,Nat.cast_pow] at count
  refine (mul_le_mul_of_nonneg_right count (pow_pos hb 7).le).trans_eq ?_
  rw [show (space (ball S r) F t).card =
      (ball S r).card * ((schedules F t).card * (ball S r).card^6) by
        simp only [space,card_product,pool_card],Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  ring

end Fibre
end Babai.Alt.Reading
end

noncomputable section
open Finset Real Classical Vtlean.NonVN
namespace Babai.Alt.Reading.Fibre
variable {n t : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n}
  {F : Finset (Fin n)} {V : Fin 6 → A n}

/-- Section 9 with the actual floor and a sufficient growth constant.
The inequality holds conditionally for each choice of V, hence also
when a different distribution chooses V before the experiment. -/
theorem six_exponential (hr : 0 ≤ r) (hn : 1 < n) (hf : F.Nonempty)
    (powers : ShortPowers S r g (n^4)) (hv : ∀ j, V j ∈ ball S r)
    (ht : t = ⌊volume S r / (100 * log n)⌋₊)
    (slow : 150 * (volume S (36*r) - volume S r) ≤ 11 * volume S r) :
    (Law.uniform (space_ready S r hn.le hf t)).mean (fun z =>
      ((Report.words (space (ball S r) F t) (record g V) (record g V z)).card:ℝ)⁻¹) ≤
      exp (-(volume S r)/2) := by
  refine (six_reciprocal hr hn.le hf powers hv t).trans ?_
  have hb : 0 < ((ball S r).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have hc : 0 < ((ball S (4*r)).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have ht' : (t:ℝ) * (100 * log n) ≤ volume S r := by
    rw [ht,← le_div_iff₀ (by positivity : 0 < 100 * log n)]
    exact Nat.floor_le (div_nonneg (volume_nonneg _ _) (by positivity))
  have hmono : volume S (4*r) ≤ volume S (36*r) :=
    volume_le (ball_mono (by linarith))
  rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_div (by positivity) (by positivity),log_pow,log_mul (by positivity) hc.ne',
      log_pow,log_pow,log_exp]
  unfold volume at ht' hmono slow ⊢
  push_cast
  linarith only [ht',hmono,slow]

end Babai.Alt.Reading.Fibre
end
end
