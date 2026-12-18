import Reduction.Pairs

noncomputable section -- Babai.BuildClosure
/-! Closing a set under short pointwise fixers, charging word length for one label only. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

lemma stable_more (p : Preserved S R T U) (s : T ⊆ V) : Preserved S R V U :=
  fun w c h => p w c (fun i hi => h i (s hi))

structure Tracks (S : Finset (A n)) (R : ℝ) (T : Finset (Fin n)) (w : A n) : Prop where
  pins : Pins w T
  keeps : ∀ X, Preserved S R T X → ∀ x ∈ X, w.val x ∈ X

lemma Tracks.step (p : Tracks S R T g₀) (m : w₀ ∈ ball S (2*R))
    (h : Pins w₀ T) : Tracks S R T (w₀*g₀) := by
  refine ⟨?_,fun X q x hx => q w₀ m h _ (p.keeps X q x hx)⟩
  intro x hx
  change w₀.val (g₀.val x) = x
  rw [p.pins _ hx,h _ hx]

def From (S : Finset (A n)) (R r : ℝ) (T U V : Finset (Fin n)) :=
  ∀ y ∈ V, ∃ x ∈ U, ∃ w ∈ ball S r, Tracks S R T w ∧ w.val x = y

lemma From.mono (h : From S R r T U V) (e : r ≤ s) : From S R s T U V := by
  intro y hy
  obtain ⟨x,hx,w,m,t,d⟩ := h y hy
  exact ⟨x,hx,w,ball_mono e m,t,d⟩

lemma From.extend (hr : 0 ≤ R) (a : U ⊆ V) (h : From S R (k*(2*R)) T U V)
    (c : ¬Preserved S R T V) :
    ∃ D : Finset (Fin n), U ⊆ D ∧ V.card < D.card ∧
      From S R ((k+1:ℕ)*(2*R)) T U D := by
  unfold Preserved at c
  push Not at c
  obtain ⟨w,m,l,y,o,u⟩ := c
  refine ⟨insert (w.val y) V,a.trans (subset_insert _ _),by rw [card_insert_of_notMem u];omega,?_⟩
  intro z hz
  rw [Nat.cast_succ,add_mul,one_mul,add_comm]
  rcases mem_insert.mp hz with rfl|r
  · obtain ⟨x,hx,g,b,t,d⟩ := h _ o
    exact ⟨x,hx,w*g,mem_ball_mul (by positivity) (by positivity) m b,t.step m l,
      congrArg w.val d⟩
  exact h.mono (le_add_of_nonneg_left (by positivity)) _ r

lemma From.close {k : ℕ} {V : Finset (Fin n)} (hr : 0 ≤ R) (c : k ≤ V.card) (e : k ≤ n) (a : U ⊆ V)
    (h : From S R (k*(2*R)) T U V) :
    ∃ D, U ⊆ D ∧ Preserved S R T D ∧ From S R ((n:ℝ)*(2*R)) T U D := by
  by_cases q : Preserved S R T V
  · exact ⟨V,a,q,h.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (by positivity))⟩
  obtain ⟨D,d,g,b⟩ := h.extend hr a q
  have z : D.card ≤ n := by simpa using card_le_univ D
  exact From.close (k:=k+1) hr (by omega) (by omega) d b
termination_by n-k

lemma close (h : Window S R r k j ν) (T U : Finset (Fin n)) :
    ∃ V, U ⊆ V ∧ Preserved S R T V ∧ From S R r T U V := by
  have f : From S R ((0:ℕ)*(2*R)) T U U :=
    fun x hx => ⟨x,hx,1,one_ball _ _,⟨fun _ _ => rfl,fun _ _ _ hx => hx⟩,rfl⟩
  obtain ⟨D,a,b,c⟩ := f.close (zero_le_one.trans h.base) (Nat.zero_le _) (Nat.zero_le _) (Subset.refl _)
  exact ⟨D,a,b,c.mono (by linarith only [h.radii])⟩

lemma From.subset (h : From S R r T U V) (a : U ⊆ W) (b : Preserved S R T W) : V ⊆ W := by
  intro y hy
  obtain ⟨x,hx,w,_,p,rfl⟩ := h _ hy
  exact p.keeps W b _ (a hx)

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildGraphs
/-! Writing a union of output neighbourhoods and transporting whole rows. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

def outputs (H : Rel n (a+2)) (P : Listing n a) (W : Finset (Fin n)) :=
  W.biUnion (row H P)

lemma mem_outputs : z ∈ outputs H P₀ W ↔ ∃ x ∈ W, arc H P₀ x z := by
  simp [outputs]

lemma sum_rows (H : Rel n (a+2)) (P : Listing n a) (W : Finset (Fin n)) :
    ((outputs H P W).card:ℝ) ≤ ∑ x ∈ W, degree H P x := by
  simp only [degree,←Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

lemma move_pin {P : Listing n t} (s : univ.image P ⊆ T) (l : Pins w₀ T) :
    move w₀.val P = P :=
  funext fun i => l _ (s (mem_image_of_mem P (mem_univ i)))

lemma arc_move (c : Carries S r H D) (hw : w₀ ∈ ball S (3*r))
    (e : arc H P₀ x z) : arc D (move w₀.val P₀) (w₀.val x) (w₀.val z) := by
  have u := c _ hw _ e
  rw [put_move,put_move] at u
  exact u

lemma degree_move (c : Carries S r H D) (hw : w₀ ∈ ball S (3*r))
    (P : Listing n a) (x : Fin n) :
    degree H P x ≤ degree D (move w₀.val P) (w₀.val x) :=
  Nat.cast_le.mpr (card_le_card_of_injOn w₀.val
    (fun _ hz => mem_row.mpr (arc_move c hw (mem_row.mp hz))) w₀.val.injective.injOn)

lemma output_move (c : Carries S r H D) (hw : w₀ ∈ ball S (3*r))
    (w : ∀ x ∈ W, w₀.val x ∈ V) (e : z ∈ outputs H P₀ W) :
    w₀.val z ∈ outputs D (move w₀.val P₀) V := by
  obtain ⟨x,hx,b⟩ := mem_outputs.mp e
  exact mem_outputs.mpr ⟨_,w x hx,arc_move c hw b⟩

lemma close_outputs (hr : 0 ≤ r) (c : Carries S r H D)
    (s : univ.image P₀ ⊆ T) (ps : Preserved S R T W)
    (f : From S R r T U V) (m : U ⊆ outputs H P₀ W) : V ⊆ outputs D P₀ W := by
  intro y hy
  obtain ⟨z,hz,w,hw,d,rfl⟩ := f y hy
  have b := output_move c (ball_mono (by linarith : r ≤ 3*r) hw)
    (d.keeps W ps) (m hz)
  rwa [move_pin s d.pins] at b

variable [NeZero n]

lemma output_cap (h : Regular H p) (P : Listing n a) (W : Finset (Fin n)) :
    ((outputs H P W).card:ℝ) ≤ W.card*(2*p*n) :=
  (sum_rows H P W).trans ((sum_le_card_nsmul _ _ _ (fun x _ =>
    h.row_cap P x)).trans_eq (by rw [nsmul_eq_mul]))

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildSlice
/-! A three-coordinate slice with most inputs carrying many edges. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

omit [NeZero n] in
lemma accuracy (h : Window S R r k j ν) : tiny n 50 ≤ 1/10000 := by
  linarith only [h.tiny_small (by decide : 1 < 50),h.tiny_one 1,tiny_pos n 50]

lemma degree_min (h : Window S R r k j ν) (q : 0 < p) (b : Regular H p) :
    1/2 ≤ p*n := by
  have m : 0 < (lists n (a+2)).prob H := by
    linarith only [(abs_le.mp b.mass).1,mul_le_mul_of_nonneg_right (accuracy h) q.le,q]
  obtain ⟨P,_,e⟩ := Law.occurs _ m
  let x := (Fin.tail P) 0
  let Q : Listing n a := Fin.tail (Fin.tail P)
  have z : P 0 ∈ row H Q x := by
    rw [mem_row]
    unfold arc Q x put
    simpa only [Fin.cons_self_tail] using e
  have c : (1:ℝ) ≤ (row H Q x).card := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨_,z⟩)
  linarith only [c,b.row_cap Q x]

def volumeAt (H : Rel n (a+3)) (P : Listing n a) (w : Fin n) :=
  (labels n).mean fun y => degree H (put y P) w

lemma volume_move (c : Carries S r B₀ C₀) (m : w₀ ∈ ball S (3*r))
    (P : Listing n a) (w : Fin n) :
    volumeAt B₀ P w ≤ volumeAt C₀ (move w₀.val P) (w₀.val w) := by
  refine le_trans ?_ (flat_shift _ w₀.val.injective
    (fun y => degree C₀ (put y (move w₀.val P)) (w₀.val w))).le
  apply Law.mono
  intro y _
  have d := degree_move c m (put y P) w
  rwa [put_move] at d

lemma slice_mean (b : Regular B₀ p) :
    (lists n a).mean (fun P => (labels n).mean fun w =>
      |volumeAt B₀ P w-p*n|) ≤ tiny n 50*(p*n) := by
  have e := b.mean_row
  rw [flat_put,Law.swap] at e
  refine le_trans ?_ e
  apply Law.mono
  intro P _
  rw [Law.swap (labels n) (labels n)]
  apply Law.mono
  intro w _
  have u := mean_abs (labels n) (fun y => degree B₀ (put y P) w-p*n)
  rw [Law.mean_sub,Law.const] at u
  exact u

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildCore
/-! Keeping most inputs in an invariant set with a uniform lower bound on the edge count. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

structure Core (S : Finset (A n)) (R : ℝ) (p : ℝ)
    (H : Rel n (a+3)) (P : Listing n a) (U : Finset (Fin n)) : Prop where
  full : 100*(Uᶜ).card ≤ n
  stable : Preserved S R (univ.image P) U
  edges : ∀ w ∈ U, (9/10)*(p*n) ≤ volumeAt H P w

lemma label_prob (A₀ : Finset (Fin n)) :
    (labels n).prob (fun x => x ∈ A₀) = (A₀.card:ℝ)/n := by
  rw [flat_count,Fintype.card_fin]
  simp

lemma core_exists (h : Window S R r k j ν) (l : Layers S r j p B₀ C₀ D₀) :
    ∃ P U, Core S R p C₀ P U := by
  obtain ⟨P,_,e⟩ := (lists n a).choose_le (slice_mean l.inner)
  let A₀ := univ.filter fun w => (9/10)*(p*n) ≤ volumeAt B₀ P w
  have y : 100*(A₀ᶜ).card ≤ n := by
    have m := (labels n).markov (P:=fun x => x ∈ A₀ᶜ) (f:=fun x => |volumeAt B₀ P x-p*n|)
      (r:=(p*n)/10) (fun _ _ => abs_nonneg _) (fun x _ u => by
        simp only [A₀,mem_compl,mem_filter,mem_univ,true_and,not_le] at u
        linarith only [u,neg_le_abs (volumeAt B₀ P x-p*n)])
    rw [label_prob,←mul_div_assoc,div_le_iff₀ h.toLarge.pos] at m
    have z := m.trans (mul_le_mul_of_nonneg_right e h.toLarge.pos.le)
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply le_of_mul_le_mul_left _ (mul_pos l.pos h.toLarge.pos)
    have c := mul_le_mul_of_nonneg_right (accuracy h)
      (mul_pos (mul_pos l.pos h.toLarge.pos) h.toLarge.pos).le
    linarith only [z,c,mul_pos (mul_pos l.pos h.toLarge.pos) h.toLarge.pos]
  obtain ⟨U,b,d,f⟩ := close h (univ.image P) A₀
  refine ⟨P,U,⟨(Nat.mul_le_mul_left _ (card_le_card (compl_le_compl b))).trans y,d,?_⟩⟩
  intro w hw
  obtain ⟨x,hx,g,hg,m,rfl⟩ := f _ hw
  have q := volume_move l.a (ball_mono (by linarith only [h.toArena.rad] : r ≤ 3*r) hg) P x
  rw [move_pin (Subset.refl _) m.pins] at q
  exact (mem_filter.mp hx).2.trans q

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildOutside
/-! Averaging the pin of one additional label leaves many new edges. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

lemma parameter_cap (h : Regular B₀ p) (P : Listing n a) (w z : Fin n) :
    (labels n).prob (fun y => arc B₀ (put y P) w z) ≤ 2*p := by
  have c := h.cap (Fin.succ (Fin.succ 0)) (put z (put w (put w P)))
  simp only [line,fibre,bits,put,←Fin.cons_update,Fin.update_cons_zero] at c
  exact c

def edgesTo (H : Rel n (a+3)) (P : Listing n a) (V : Finset (Fin n))
    (y w : Fin n) := ∑ z ∈ V, bit (arc H (put y P) w z)

omit [NeZero n] in
lemma edges_split (H : Rel n (a+3)) (P : Listing n a) (V : Finset (Fin n))
    (y w : Fin n) : edgesTo H P V y w + edgesTo H P Vᶜ y w = degree H (put y P) w := by
  unfold edgesTo
  rw [sum_add_sum_compl,bit_sum]
  rfl

lemma edges_excluded (h : Regular B₀ p) (P : Listing n a) (V : Finset (Fin n)) (w : Fin n) :
    (labels n).mean (fun y => edgesTo B₀ P V y w) ≤ (V.card:ℝ)*(2*p) := by
  unfold edgesTo
  rw [Law.linear_sum _ V (fun z y => bit (arc B₀ (put y P) w z))]
  exact (sum_le_card_nsmul _ _ _ (fun z _ => parameter_cap h P w z)).trans_eq
    (by rw [nsmul_eq_mul])

lemma Core.outside (h : Core S R p B₀ P₀ U) (q : 0 ≤ p) (l : Regular B₀ p)
    (m : 50*W.card ≤ n) (e : w ∈ U) :
    (1/2)*(p*n) ≤ (labels n).mean (fun y => edgesTo B₀ P₀ (U \ W) y w) := by
  have c : (U \ W)ᶜ ⊆ Uᶜ ∪ W := by
    intro z hz
    by_cases b : z ∈ W
    · exact mem_union_right _ b
    exact mem_union_left _ (mem_compl.mpr (fun d => mem_compl.mp hz (mem_sdiff.mpr ⟨d,b⟩)))
  have a := (card_le_card c).trans (card_union_le _ _)
  have z : 10*(((U \ W)ᶜ).card:ℝ) ≤ n :=
    by exact_mod_cast (by have := h.full;omega : 10*((U \ W)ᶜ).card ≤ n)
  have y := (labels n).congr (fun y _ => edges_split B₀ P₀ (U \ W) y w)
  rw [Law.mean_add] at y
  have b := h.edges w e
  unfold volumeAt at b
  linarith only [b,y,edges_excluded l P₀ (U \ W)ᶜ w,
    mul_le_mul_of_nonneg_right z q,mul_nonneg q (Nat.cast_nonneg (α:=ℝ) n)]

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildAdd
/-! Adding an output neighbourhood increases the size by a fixed fraction. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

lemma Core.pin (h : Core S R p B₀ P₀ U) (q : 0 ≤ p) (l : Regular B₀ p)
    (m : 50*W.card ≤ n) (s : W ⊆ U) :
    ∃ y, (W.card:ℝ)*((1/2)*(p*n)) ≤ ∑ w ∈ W, edgesTo B₀ P₀ (U \ W) y w := by
  let f (y) := ∑ w ∈ W, edgesTo B₀ P₀ (U \ W) y w
  obtain ⟨y,_,d⟩ := exists_max_image univ f univ_nonempty
  refine ⟨y,le_trans ?_ ((labels n).cap f _ d)⟩
  unfold f
  rw [Law.linear_sum _ W (fun w y => edgesTo B₀ P₀ (U \ W) y w),←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ e => h.outside q l m (s e)

lemma total_bound (h : Regular B₀ p) (P : Listing n a) (W V : Finset (Fin n)) (y : Fin n) :
    ∑ w ∈ W, edgesTo B₀ P V y w ≤ ((V ∩ outputs B₀ (put y P) W).card:ℝ)*(2*p*n) := by
  unfold edgesTo
  rw [sum_comm]
  let f (z) := ∑ w ∈ W, bit (arc B₀ (put y P) w z)
  have a : ∑ z ∈ V ∩ outputs B₀ (put y P) W, f z = ∑ z ∈ V, f z := by
    apply sum_subset inter_subset_left
    intro z hz e
    apply sum_eq_zero
    intro w hw
    exact bit_no (fun d => e (mem_inter.mpr ⟨hz,mem_outputs.mpr ⟨w,hw,d⟩⟩))
  rw [←a,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z _
  refine le_trans ?_ (h.col_cap (put y P) z)
  unfold f
  rw [bit_sum]
  exact Nat.cast_le.mpr (card_le_card (fun w hw => mem_col.mpr (mem_filter.mp hw).2))

lemma Core.add (h : Core S R p B₀ P₀ U) (q : 0 < p) (l : Regular B₀ p)
    (m : 50*W.card ≤ n) (s : W ⊆ U) :
    ∃ y, W.card ≤ 4*((U \ W) ∩ outputs B₀ (put y P₀) W).card := by
  obtain ⟨y,d⟩ := h.pin q.le l m s
  have e := d.trans (total_bound l P₀ W (U \ W) y)
  have u : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨y,?_⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply le_of_mul_le_mul_right _ (mul_pos q u)
  linarith only [e]

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildSeed
/-! The invariant and pin budget for the low-degree construction. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

structure Seed (S : Finset (A n)) (R : ℝ) (P : Listing n a)
    (U T W : Finset (Fin n)) : Prop where
  pins : univ.image P ⊆ T
  fee : (T.card:ℝ) ≤ (a:ℝ)+1+10*log (W.card:ℝ)
  inside : W ⊆ U
  size : 10*W.card ≤ n
  nonempty : W.Nonempty
  saved : Preserved S R T W

variable [NeZero n]

lemma Core.seed (h : Core S R p B₀ P₀ U) (hn : 10 ≤ n) :
    ∃ T W, Seed S R P₀ U T W := by
  have b : U.Nonempty := by
    have c := card_add_card_compl U
    rw [Fintype.card_fin] at c
    exact Finset.card_pos.mp (by have := h.full;omega)
  obtain ⟨x,hx⟩ := b
  refine ⟨insert x (univ.image P₀),{x},subset_insert _ _,?_,singleton_subset_iff.mpr hx,
    by simpa using hn,singleton_nonempty _,?_⟩
  · rw [card_singleton,Nat.cast_one,log_one,mul_zero,add_zero]
    have e := card_insert_le x (univ.image P₀)
    have u : (univ.image P₀).card ≤ a := card_image_le.trans_eq (by simp)
    exact_mod_cast (by omega : (insert x (univ.image P₀)).card ≤ a+1)
  intro w _ m z hz
  rw [mem_singleton] at hz ⊢
  subst z
  exact m _ (mem_insert_self _ _)

omit [NeZero n] in
lemma more_log (c : W.Nonempty) (d : 5*W.card ≤ 4*Z.card) :
    10*log (W.card:ℝ) + 1 ≤ 10*log (Z.card:ℝ) := by
  have p : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr c)
  have e : (5/4:ℝ)*W.card ≤ Z.card :=
    by linarith only [show 5*(W.card:ℝ) ≤ 4*Z.card by exact_mod_cast d]
  have b := log_le_log (by positivity) e
  rw [log_mul (by norm_num) p.ne'] at b
  have a := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/4)
  norm_num at a
  linarith only [a,b]

lemma low_size (h : 1/2 ≤ p*n) (d : (W.card:ℝ)*p < 1/100) :
    50*W.card ≤ n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have b : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) W.card),
    mul_le_mul_of_nonneg_right d.le b.le]

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildGrow
/-! One more pin grows the invariant set by a factor at least five quarters. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

lemma Seed.grow (s₀ : Seed S R P₀ U T W) (h : Window S R r k j ν)
    (l : Layers S r j p B₀ C₀ D₀) (a₀ : Core S R p C₀ P₀ U)
    (low : (W.card:ℝ)*p < 1/100) :
    ∃ T' Z, Seed S R P₀ U T' Z ∧ W.card < Z.card := by
  have d := low_size (degree_min h l.pos l.main) low
  obtain ⟨y,b⟩ := a₀.add l.pos l.main d s₀.inside
  let Q := put y P₀
  let A₀ := (U \ W) ∩ outputs C₀ Q W
  let T' := insert y T
  have e : univ.image P₀ ⊆ T' := s₀.pins.trans (subset_insert _ _)
  have q : univ.image Q ⊆ T' := by
    rw [put_image];exact insert_subset (mem_insert_self _ _) e
  have w := stable_more s₀.saved (subset_insert y T)
  obtain ⟨V,z,kp,u⟩ := close h T' A₀
  have v : V ⊆ U :=
    u.subset (inter_subset_left.trans sdiff_subset) (stable_more a₀.stable e)
  have m : V ⊆ outputs D₀ Q W :=
    close_outputs (zero_le_one.trans h.toArena.rad) l.b q w u inter_subset_right
  let Z := W ∪ V
  have r : 5*W.card ≤ 4*Z.card := by
    have a : Disjoint W A₀ := disjoint_left.mpr
      (fun _ i o => (mem_sdiff.mp (mem_inter.mp o).1).2 i)
    have f : (W ∪ A₀).card ≤ Z.card := card_le_card (union_subset_union (Subset.refl _) z)
    rw [card_union_of_disjoint a] at f
    change W.card ≤ 4*A₀.card at b
    omega
  have g : W.card < Z.card := by have := Finset.card_pos.mpr s₀.nonempty;omega
  refine ⟨T',Z,⟨e,?_,union_subset s₀.inside v,?_,
    s₀.nonempty.mono subset_union_left,?_⟩,g⟩
  · have j₀ : (T'.card:ℝ) ≤ T.card+1 := by exact_mod_cast card_insert_le y T
    linarith only [s₀.fee,j₀,more_log s₀.nonempty r]
  · have c := (Nat.cast_le (α:=ℝ)).mpr (card_union_le W V)
    rw [Nat.cast_add] at c
    have f := ((Nat.cast_le (α:=ℝ)).mpr (card_le_card m)).trans (output_cap l.outer Q W)
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    unfold Z
    linarith only [c,f,mul_le_mul_of_nonneg_right low.le h.toLarge.pos.le,
      show 50*(W.card:ℝ) ≤ n by exact_mod_cast d,h.toLarge.pos]
  intro g hg pin i hi
  rcases mem_union.mp hi with o|o
  · exact mem_union_left _ (w _ hg pin _ o)
  exact mem_union_right _ (kp _ hg pin _ o)

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildSmall
/-! Reaching reciprocal density by growth for small degrees. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable [NeZero n]

lemma Seed.stop (h : Window S R r k j ν) (l : Layers S r j p B₀ C₀ D₀)
    (a₀ : Core S R p C₀ P₀ U) {T W : Finset (Fin n)} (s₀ : Seed S R P₀ U T W) :
    ∃ T' Z, Seed S R P₀ U T' Z ∧ 1/100 ≤ (Z.card:ℝ)*p := by
  by_cases e : 1/100 ≤ (W.card:ℝ)*p
  · exact ⟨_,_,s₀,e⟩
  obtain ⟨T',Z,b,d⟩ := s₀.grow h l a₀ (lt_of_not_ge e)
  have z : Z.card ≤ n := by simpa using card_le_univ Z
  exact Seed.stop h l a₀ b
termination_by n-W.card

theorem small_degree (h : Window S R r k j ν) (ht : a+3 ≤ first n)
    (l : Layers S r j p B₀ C₀ D₀) (d : p*n ≤ exp (2*width j)) :
    ∃ T W, Reciprocal S R j p T W := by
  obtain ⟨P,U,c⟩ := core_exists h l
  obtain ⟨T,W,b⟩ := c.seed (by have := h.size;omega)
  obtain ⟨T',Z,s₀,m⟩ := Seed.stop h l c b
  have a₀ : (Z.card:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using card_le_univ Z)
  refine ⟨T',Z,s₀.saved,?_,s₀.size,?_,?_⟩
  · have v := log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr s₀.nonempty)) a₀
    have y := first_bound h.toLarge (show a ≤ first n by omega)
    linarith only [s₀.fee,y,v,h.toLarge.L]
  · apply le_trans _ m
    rw [←log_le_log_iff (exp_pos _) (by norm_num),log_exp,log_div (by norm_num)
      (by norm_num),log_one]
    linarith only [width_low j,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
  calc
    _ ≤ p*n := by linarith only [mul_le_mul_of_nonneg_right a₀ l.pos.le]
    _ ≤ _ := d.trans (exp_le_exp.mpr (by linarith only [width_low j]))

end Babai.Alt.Slot.Build
end
