import Reduction.Clipping

noncomputable section -- Babai.SlotFibre
/-! One-coordinate marginals, on the full list and on the list with that coordinate deleted. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable {i : Fin (t+1)}

abbrev fill (i : Fin (t+1)) (x : Fin n) (P : Listing n t) : Listing n (t+1) := i.insertNth x P

lemma fill_move (i : Fin (t+1)) (σ : Sym n) (x : Fin n) (P : Listing n t) :
    fill i (σ x) (move σ P) = move σ (fill i x P) := by
  funext j
  cases j using Fin.succAboveCases i <;> simp [fill,move]

lemma fill_fresh {P : Listing n t} (b : Function.Injective (fill i x P)) :
    Function.Injective P := by
  have e := b.comp (Fin.succAbove_right_injective (p:=i))
  simpa only [Function.comp_def,fill,Fin.insertNth_apply_succAbove] using e

variable [NeZero n]

def marginal (i : Fin (t+1)) (f : Listing n (t+1) → ℝ) (P : Listing n t) :=
  (labels n).mean fun x => f (fill i x P)

def fibre (i : Fin t) (f : Listing n t → ℝ) (P : Listing n t) :=
  (labels n).mean fun x => f (Function.update P i x)

lemma marginal_mean (i : Fin (t+1)) (F : Listing n (t+1) → ℝ) :
    (lists n t).mean (marginal i F) = (lists n (t+1)).mean F := by
  rw [←flat_change (Fin.insertNthEquiv (fun _ : Fin (t+1) => Fin n) i)]
  have y := Law.uniform_pair (univ_nonempty (α:=Fin n)) (univ_nonempty (α:=Listing n t))
    (fun p => F (fill i p.1 p.2))
  simp only [univ_product_univ] at y
  exact (Law.swap (lists n t) (labels n) (fun P x => F (fill i x P))).trans y.symm

lemma fibre_full (i : Fin t) (g : Listing n t → ℝ) :
    (lists n t).mean (fibre i g) = (lists n t).mean g :=
  flat_fresh i g

lemma fibre_fill (F : Listing n (t+1) → ℝ) (P : Listing n t) (x : Fin n) :
    fibre i F (fill i x P) = marginal i F P := by
  unfold fibre marginal fill
  simp_rw [←Fin.insertNth_removeNth,Fin.removeNth_insertNth]

lemma fibre_law (i : Fin (t+1)) (F : Listing n (t+1) → ℝ) (G : ℝ → ℝ) :
    (lists n (t+1)).mean (fun P => G (fibre i F P)) =
      (lists n t).mean (fun P => G (marginal i F P)) := by
  rw [←marginal_mean i]
  unfold marginal
  simp_rw [fibre_fill,Law.const]
  rfl

lemma Smooth.marginal {F : Listing n (t+1) → ℝ} (m : Smooth S r δ F) (i : Fin (t+1)) :
    Smooth S r δ (Slot.marginal i F) := by
  refine ⟨fun P => Law.lower _ _ _ (fun x _ => m.pos _),?_,?_⟩
  · intro P p
    exact (Law.congr _ (g:=fun _ => 0)
      (fun x _ => m.off _ (mt fill_fresh p))).trans (Law.const _ _)
  intro w hw P
  unfold Slot.marginal
  rw [←Law.scale,←flat_shift _ w.val.injective]
  apply Law.mono
  intro x _
  rw [fill_move]
  exact m.change w hw _

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotRegular
/-! Before trimming, all coordinate degrees of the threshold sets are regular in mean. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

abbrev Rel (n t : ℕ) := Listing n t → Prop
def bits (H : Rel n t) (P : Listing n t) := bit (H P)
variable [NeZero n] {F : Listing n (t+1) → ℝ}

def line (i : Fin t) (H : Rel n t) := fibre i (bits H)
def near (H : Rel n t) (p ε : ℝ) :=
  ∀ i, (lists n t).mean (fun P => |line i H P - p|) ≤ ε*p

lemma fibre_contract (i : Fin t) (f g : Listing n t → ℝ) :
    (lists n t).mean (fun P => |fibre i f P - fibre i g P|) ≤
      (lists n t).mean (fun P => |f P - g P|) := by
  rw [←fibre_full i (fun P => |f P-g P|)]
  apply Law.mono
  intro P _
  unfold fibre
  rw [← Law.mean_sub]
  exact mean_abs _ _

lemma Threshold.marginals (b : Threshold n j F v p) (h : Window S R r k j ν)
    (l : Lower S r k t j) (sf : Smooth S r (delta n k (t+1)) F)
    (kt : k ≤ t) (i : Fin (t+1)) :
    deviation (lists n t) (marginal i (fun P => soft v (steep n) (F P))) ≤
      tiny n 100 * (10*p) := by
  have e := delta_pos n k (t+1)
  apply l.relative h (g:=marginal i (fun P => soft v 4 (F P)))
  · exact (sf.soft e.le b.height (by have := steep_four n;omega) h.steep_change).marginal i
  · apply Smooth.marginal
    exact sf.soft e.le b.height (by decide) (by push_cast;rw [delta_step n kt])
  · exact fun P => Law.mono _ fun _ _ => soft_steep b.height (sf.pos _)
  · exact mul_pos (by norm_num) b.pos
  rw [marginal_mean]
  linarith only [b.major,b.pos]

lemma Threshold.regular (b : Threshold n j F v p) (h : Window S R r k j ν)
    (l : Lower S r k t j) (sf : Smooth S r (delta n k (t+1)) F)
    (kt : k ≤ t) (a : |c| ≤ 10*tiny n 100) :
    near (cut F v c) p (tiny n 58) := by
  intro i
  let D := cut F v c
  let G (P) := soft v (steep n) (F P)
  let μ := lists n (t+1)
  let m := μ.mean G
  have w : μ.mean (fun P => |line i D P - fibre i G P|) ≤ tiny n 59*p :=
    (fibre_contract i (bits D) G).trans (b.boundary h a sf.pos)
  have r : μ.mean (fun P => |fibre i G P - m|) ≤ tiny n 100*(10*p) := by
    rw [fibre_law i G (fun x => |x-m|)]
    unfold m μ
    rw [←marginal_mean i G]
    exact b.marginals h l sf kt i
  have z : |m-p| ≤ tiny n 59*p := b.total h sf.pos
  have y (P) : |line i D P-p| ≤ |line i D P - fibre i G P| + |fibre i G P-m| + |m-p| :=
    (abs_sub_le _ m _).trans (add_le_add_left (abs_sub_le _ (fibre i G P) _) _)
  refine (μ.mono (fun P _ => y P)).trans ?_
  rw [Law.mean_add,Law.mean_add,Law.const]
  linarith only [r,w,z,mul_le_mul_of_nonneg_right (h.tiny_le (by decide : 59 ≤ 100)) b.pos.le,
    mul_le_mul_of_nonneg_right (h.tiny_small (by decide : 58 < 59)) b.pos.le,
    mul_pos (tiny_pos n 59) b.pos]

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotTrim
/-! Trimming every coordinate. Heavy fibres account for at most twice their excess. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable [NeZero n] {H G A : Rel n t}

def trim (H G : Rel n t) (p : ℝ) : Rel n t :=
  fun P => H P ∧ ∀ i, line i G P ≤ 2*p

def capped (H : Rel n t) (p : ℝ) :=
  ∀ i P, line i H P ≤ 2*p

lemma line_mono (h : ∀ P, H P → G P) (i : Fin t) (P : Listing n t) :
    line i H P ≤ line i G P := Law.mono _ fun _ _ => bit_mono (h _)

lemma line_update (i : Fin t) (G : Rel n t) (P : Listing n t) (x : Fin n) :
    line i G (Function.update P i x) = line i G P := by
  simp only [line,fibre,Function.update_idem]

lemma line_mean (i : Fin t) (H : Rel n t) :
    (lists n t).mean (line i H) = (lists n t).prob H := fibre_full i (bits H)

lemma trim_cap (hg : ∀ P, H P → G P) (pp : 0 ≤ p) : capped (trim H G p) p := by
  intro i P
  by_cases e : line i G P ≤ 2*p
  · exact (line_mono (H:=trim H G p) (fun Q q => hg Q q.1) i P).trans e
  apply Law.cap
  intro x _
  have m : ¬trim H G p (Function.update P i x) :=
    fun b => e (by simpa only [line_update] using b.2 i)
  rw [bits,bit_no m]
  positivity

lemma heavy (h : near G p ε) (i : Fin t) :
    (lists n t).prob (fun P => G P ∧ 2*p < line i G P) ≤ 2*(ε*p) := by
  let Z : Rel n t := fun P => G P ∧ 2*p < line i G P
  rw [←line_mean i Z]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (by norm_num : (0:ℝ) ≤ 2))
  rw [←Law.scale]
  apply Law.mono
  intro P _
  by_cases e : 2*p < line i G P
  · refine (line_mono (H:=Z) (G:=G) (fun _ q => q.1) i P).trans ?_
    linarith only [e,le_abs_self (line i G P-p)]
  apply Law.cap
  intro x _
  have m : ¬ Z (Function.update P i x) :=
    fun b => e (by simpa only [line_update] using b.2)
  rw [bits,bit_no m]
  positivity

lemma trim_mass (hg : ∀ P, H P → G P) (c : near G p ε) :
    (lists n t).prob H - (lists n t).prob (trim H G p) ≤ (t:ℝ)*(2*(ε*p)) := by
  let μ := lists n t
  let E (P) := H P ∧ ¬trim H G p P
  have d : μ.prob H - μ.prob (trim H G p) ≤ μ.prob E := by
    exact sub_le_iff_le_add.mpr (μ.split_le (fun P _ b => by
      by_cases r : trim H G p P
      · exact .inr r
      exact .inl ⟨b,r⟩))
  refine d.trans ((μ.union_bound univ (fun i P => G P ∧ 2*p < line i G P) ?_
    (fun i _ => heavy c i)).trans_eq ?_)
  · intro P _ b
    have y : ¬∀ i, line i G P ≤ 2*p := fun w => b.2 ⟨b.1,w⟩
    obtain ⟨i,l⟩ := not_forall.mp y
    exact ⟨i,mem_univ _,hg P b.1,lt_of_not_ge l⟩
  rw [card_univ,Fintype.card_fin]

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotLayers
/-! Nested regular relations and transport of their trimming conditions. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

def Carries (S : Finset (A n)) (r : ℝ) (G H : Rel n t) :=
  ∀ w ∈ ball S (3*r), ∀ P, G P → H (move w.val P)

variable {G H D E : Rel n t}

lemma Carries.sub (c : Carries S r G H) (P) : G P → H P :=
  c 1 (one_ball _ _) P

lemma move_unmove (w : A n) (P : Listing n t) : move (w⁻¹).val (move w.val P) = P :=
  funext fun _ => w.val.symm_apply_apply _

lemma Smooth.carry (m : Smooth S r ε f) (p : 0 < v)
    (le : d+ε ≤ c) : Carries S r (cut f v c) (cut f v d) := by
  intro w hw P e
  have z := m.change _ (mem_ball_inv hw) (move w.val P)
  rw [move_unmove] at z
  apply le_of_mul_le_mul_left _ (exp_pos ε)
  have q := (slide_mono p le).trans ((show slide v c ≤ f P from e).trans z)
  rw [slide,exp_add] at q
  unfold slide
  exact le_trans (le_of_eq (by ring)) q

variable [NeZero n]

structure Regular (G : Rel n t) (p : ℝ) : Prop where
  valid : ∀ P, G P → Function.Injective P
  cap : capped G p
  close : near G p (tiny n 50)

structure Layers (S : Finset (A n)) (r : ℝ) (j : ℕ) (p : ℝ) (G H D : Rel n t) : Prop where
  pos : 0 < p
  rare : p ≤ exp (-10 * width j)
  inner : Regular G p
  main : Regular H p
  outer : Regular D p
  a : Carries S r G H
  b : Carries S r H D

lemma Carries.line (c : Carries S r G H) {w : A n} (hw : w ∈ ball S (3*r))
    (i : Fin t) (P : Listing n t) : Slot.line i G P ≤ Slot.line i H (move w.val P) := by
  unfold Slot.line fibre
  refine le_trans ?_ (flat_shift _ w.val.injective
    (fun x => bits H (Function.update (move w.val P) i x))).le
  apply Law.mono
  intro x _
  apply bit_mono
  have m := c w hw (Function.update P i x)
  unfold move at m
  rw [Function.comp_update] at m
  exact m

lemma Carries.trimmed (a : Carries S r G H) (b : Carries S r E D) (p : ℝ) :
    Carries S r (trim G D p) (trim H E p) := by
  intro w hw P c
  refine ⟨a _ hw _ c.1,fun i => ?_⟩
  have d := b.line (mem_ball_inv hw) i (move w.val P)
  rw [move_unmove] at d
  exact d.trans (c.2 i)

lemma trim_near (h : Window S R r k j ν) (ht : t ≤ first n)
    (sub : ∀ P, H P → G P) (pp : 0 ≤ p)
    (b : near H p (tiny n 58)) (e : near G p (tiny n 58)) :
    near (trim H G p) p (tiny n 50) := by
  intro i
  let U := trim H G p
  let μ := lists n t
  have d (P) : |line i U P - p| ≤ |line i H P-p| + (line i H P-line i U P) := by
    have a := line_mono (H:=U) (G:=H) (fun _ u => u.1) i P
    have l := abs_le.mp (le_refl |line i H P-p|)
    exact abs_le.mpr ⟨by linarith only [l.1],by linarith only [a,l.2]⟩
  refine (μ.mono (fun P _ => d P)).trans ?_
  rw [Law.mean_add,Law.mean_sub,line_mean,line_mean]
  refine (add_le_add (b i) (trim_mass sub e)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (h.mul_arity (a:=57) ht) pp,
    mul_le_mul_of_nonneg_right (h.tiny_le (by decide : 57 ≤ 58)) pp,
    mul_le_mul_of_nonneg_right (h.tiny_small (by decide : 50 < 57)) pp,
    mul_nonneg (tiny_pos n 57).le pp]

end Babai.Alt.Slot
end

noncomputable section -- Babai.SlotObstruction
/-! The regular-relation obstruction at a single new arity. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}

variable [NeZero n]

theorem Window.obstruction (h : Window S R r k j ν)
    (ht : t+1 ≤ first n) (kt : k ≤ t) (l : Lower S r k t j)
    (m : ¬ Diffuse S r (delta n k (t+1)) (t+1) (spread j)) :
    ∃ p G H D, Layers S r j p (G : Rel n (t+1)) H D := by
  unfold Diffuse at m
  push Not at m
  obtain ⟨f,sf,e⟩ := m
  obtain ⟨v,p,b⟩ := h.threshold sf.pos e
  let u := tiny n 100
  let A (c : ℝ) := trim (cut f v c) (cut f v (-3*u-c)) p
  have p₀ : 0 < u := tiny_pos _ _
  have reg (c : ℝ) (lo : 0 ≤ c) (hi : c ≤ 2*u) : Regular (A c) p := by
    have q (P) : cut f v c P → cut f v (-3*u-c) P :=
      cut_anti b.height (by linarith only [p₀,lo])
    refine ⟨?_,trim_cap q b.pos.le,trim_near h ht q b.pos.le
      (b.regular h l sf kt ?_) (b.regular h l sf kt ?_)⟩
    · intro P g
      by_contra d
      exact (slide_pos b.height c).not_ge ((show slide v c ≤ f P from g.1).trans_eq (sf.off P d))
    · exact abs_le.mpr ⟨by linarith only [lo,p₀],by linarith only [hi,p₀]⟩
    exact abs_le.mpr ⟨by linarith only [hi,p₀],by linarith only [lo,p₀]⟩
  have d : delta n k (t+1) ≤ u :=
    (delta_le _ _ _).trans (h.tiny_le (by decide : 100 ≤ 1000))
  have step (c d' : ℝ) (e' : d'+u ≤ c) : Carries S r (A c) (A d') := by
    apply Carries.trimmed
    · exact sf.carry b.height (by linarith only [e',d])
    exact sf.carry b.height (by linarith only [e',d])
  exact ⟨p,A (2*u),A u,A 0,b.pos,b.rare,reg _ (by positivity) le_rfl,
    reg _ p₀.le (by linarith only [p₀]),reg _ le_rfl (by positivity),
    step _ _ (by linarith),step _ _ (by linarith)⟩

/-- The only remaining implication at this step is to rule out the three relations. -/
def SparseExit : Prop :=
  ∀ {n k j t : ℕ} [NeZero n] {S : Finset (A n)} {r R : ℝ} {ν : Law (ball S r)},
    Window S R r k j ν → k < t → t ≤ k+j → t ≤ first n →
    ∀ {p : ℝ} {G H D : Rel n t}, Layers S r j p G H D → False

lemma Window.raise (h : Window S R r k j ν) (exit : SparseExit)
    (ht : t+1 ≤ first n) (kt : k ≤ t) (tj : t+1 ≤ k+j) (l : Lower S r k t j) :
    Diffuse S r (delta n k (t+1)) (t+1) (spread j) := by
  by_contra e
  obtain ⟨_,_,_,_,b⟩ := h.obstruction ht kt l e
  exact exit h (by omega) tj ht b

end Babai.Alt.Slot
end
