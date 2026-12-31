import Reduction.Probability

noncomputable section -- Babai.CellProb
/-! Elementary operations for finite experiments and a way of
assembling probability inequalities over the cells of a statistic. -/

open Real Finset
namespace Babai
open Classical
variable {T U I : Type*} {B : Finset T} {D : Finset U} {ν : Law B} {μ : Law D} {r s : ℝ}

namespace Law

def push (ν : Law B) (f : T → U) (h : ∀ x ∈ B, f x ∈ D) : Law D where
  mean :=
    { toFun := fun g => ν.mean (fun x => g (f x))
      map_add' := by intro g k;simp only [Pi.add_apply,ν.mean_add]
      map_smul' := by intro c g;simp only [Pi.smul_apply,smul_eq_mul,ν.scale,RingHom.id_apply] }
  cap g c hg := ν.cap _ _ fun x hx => hg _ (h x hx)

def imageLaw (ν : Law B) (f : T → U) : Law (B.image f) :=
  ν.push f (fun _ hx => mem_image_of_mem _ hx)

lemma prob_push (ν : Law B) (f : T → U) (h : ∀ x ∈ B, f x ∈ D) (p : U → Prop) :
    (ν.push f h).prob p = ν.prob (fun x => p (f x)) := rfl

lemma prob_image (ν : Law B) (f : T → U) (p : U → Prop) :
    (ν.imageLaw f).prob p = ν.prob (fun x => p (f x)) := rfl

lemma prob_cells (ν : Law B) (f : T → I) (P : T → Prop) {J : Finset I}
    (cover : ∀ x ∈ B, f x ∈ J) :
    ν.prob P = ∑ i ∈ J, ν.prob (fun x => f x = i ∧ P x) := by
  unfold prob
  rw [←ν.linear_sum J (fun i x => bit (f x = i ∧ P x))]
  apply ν.congr
  intro x hx
  rw [sum_eq_single_of_mem (f x) (cover x hx)]
  · simp
  exact fun i _ hi => bit_no fun c => hi c.1.symm

lemma by_cells (ν : Law B) {P Q : T → Prop} (f : T → I)
    (h : ∀ x ∈ B, ν.prob (fun y => f y = f x ∧ P y) ≤
       r*ν.prob (fun y => f y = f x ∧ Q y)) :
    ν.prob P ≤ r*ν.prob Q := by
  have a (x) (hx : x ∈ B) : f x ∈ B.image f := mem_image_of_mem _ hx
  rw [ν.prob_cells f P a,ν.prob_cells f Q a,mul_sum]
  apply sum_le_sum
  intro _ hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact h x hx

lemma zero_prob (ν : Law B) {P : T → Prop} (h : ∀ x ∈ B, ¬P x) : ν.prob P = 0 :=
  (ν.congr (g:=fun _ => 0) (fun x hx => bit_no (h x hx))).trans (ν.const 0)

lemma partition (ν : Law B) (P Q : T → Prop) :
    ν.prob (fun t => P t ∧ Q t) + ν.prob (fun t => P t ∧ ¬ Q t) = ν.prob P := by
  rw [prob,prob,←ν.mean_add]
  apply ν.congr
  intro x _
  by_cases h : Q x <;> simp [h]

end Law
end Babai
end

noncomputable section -- Babai.RandomTape
/-! Independent permutation choices. Conjugating a single colour
preserves the comparison experiment away from the prescribed labels. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

abbrev Tape (n b : ℕ) := Fin b → Sym n

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

def change (i : Fin b) (v : Sym n) (Y : Tape n b) : Tape n b :=
  Function.update Y i (v * Y i * v⁻¹)

@[simp] lemma at_colour : change i v Y i = v * Y i * v⁻¹ := by simp [change]

lemma elsewhere (h : c ≠ i) : change i v Y c = Y c := by simp [change,h]

@[simp] lemma undo : change i v⁻¹ (change i v Y) = Y := by
  funext c
  by_cases h : c = i
  · subst c;simp [mul_assoc]
  simp [elsewhere h]

def Symmetric (P : Finset (Fin n)) (ν : Law B) :=
  ∀ i v, (∀ x ∈ P, v x = x) → ∀ C : Tape n b → Prop,
    ν.prob (fun Y => C (change i v Y)) = ν.prob C

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

def produce (V : T → Sym n) (t : Fin b → T) : Tape n b := V ∘ t

def tapes (κ : Law F) (V : T → Sym n) (b : ℕ) :=
  (κ.iid b).imageLaw (produce V)

lemma tapes_prob (κ : Law F) (V : T → Sym n) (b : ℕ) (C : Tape n b → Prop) :
    (tapes κ V b).prob C = (κ.iid b).prob (fun t => C (produce V t)) := rfl

lemma tapes_joint (κ : Law F) (V : T → Sym n) (Q : Fin b → Sym n → Prop) :
    (tapes κ V b).prob (fun Y => ∀ i, Q i (Y i)) =
      ∏ i, κ.prob (fun t => Q i (V t)) :=
  κ.iid_prob (fun i t => Q i (V t))

lemma tape_atom (h : SymmetricOff P κ V) (i : Fin b) (v : Sym n) (hv : ∀ x ∈ P, v x = x)
    (Y : Tape n b) :
    (tapes κ V b).prob (fun Z => change i v Z = Y) = (tapes κ V b).prob (fun Z => Z = Y) := by
  let Q := fun (j : Fin b) (w : Sym n) => (if j = i then v*w*v⁻¹ else w) = Y j
  have a (Z : Tape n b) : change i v Z = Y ↔ ∀ j, Q j (Z j) := by
    rw [funext_iff]
    exact forall_congr' fun j => by by_cases e : j = i <;> simp [Q,e,change]
  simp_rw [a]
  conv_rhs => arg 2;ext Z;rw [funext_iff]
  rw [tapes_joint κ V Q,tapes_joint κ V (fun j w => w = Y j)]
  refine prod_congr rfl fun j _ => ?_
  by_cases e : j = i
  · subst j
    simp only [Q,↓reduceIte]
    exact h v hv (fun w => bit (w = Y i))
  simp only [Q,e,↓reduceIte]

theorem tapes_symmetric (h : SymmetricOff P κ V) (b : ℕ) :
    Symmetric P (tapes κ V b) := by
  intro i v hv C
  let ν := tapes κ V b
  have a (f : Tape n b → Tape n b) :
      ν.prob (fun Z => C (f Z)) =
        ∑ Y, (if C Y then ν.prob (fun Z => f Z = Y) else 0) := by
    rw [ν.prob_cells f _ (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun Y _ => ?_
    split
    · rename_i p
      exact ν.prob_congr fun Z _ => by simp;intro e;rwa [e]
    rename_i p
    exact ν.zero_prob fun Z _ a => p (a.1 ▸ a.2)
  exact (a (change i v)).trans ((sum_congr rfl fun Y _ =>
    if_ctx_congr Iff.rfl (fun _ => tape_atom h i v hv Y) (fun _ => rfl)).trans (a id).symm)

end Babai.Alt.Paths
end

noncomputable section -- Babai.Exposed
/-! Conditioning only on exposed arrows leaves conjugation symmetry
on every unused label in that colour. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

def Fixes (W : Finset (Fin n)) (v : Sym n) := ∀ x ∈ W, v x = x

lemma Fixes.inv (h : Fixes W v) : Fixes W v⁻¹ :=
  fun x hx => v.symm_apply_eq.mpr (h x hx).symm

lemma Fixes.mono (h : Fixes W v) (a : U ⊆ W) : Fixes U v := fun _ hx => h _ (a hx)

lemma swap_fixes (hx : x ∉ W) (hy : y ∉ W) : Fixes W (Equiv.swap x y) :=
  fun z hz => Equiv.swap_apply_of_ne_of_ne (by rintro rfl;contradiction)
    (by rintro rfl;contradiction)

def Stable (ν : Law B) (i : Fin b) (W : Finset (Fin n)) (C : Tape n b → Prop) :=
  ∀ v, Fixes W v → ∀ H : Sym n → Prop,
    ν.prob (fun Y => C Y ∧ H (v*Y i*v⁻¹)) = ν.prob (fun Y => C Y ∧ H (Y i))

lemma stable_of_cell (s : Symmetric P ν) (a : P ⊆ W)
    (h : ∀ Y v, C Y → Fixes W v → C (change i v Y)) : Stable ν i W C := by
  intro v hv H
  refine Eq.trans ?_ (s i v (hv.mono a) (fun Y => C Y ∧ H (Y i)))
  apply ν.prob_congr
  intro Y _
  rw [at_colour]
  exact and_congr_left fun _ => ⟨fun c => h Y v c hv,fun c => by
    simpa using h _ _ c hv.inv⟩

lemma Stable.mono (s : Stable ν i W C) (a : W ⊆ U) : Stable ν i U C :=
  fun v hv => s v (hv.mono a)

lemma Stable.test (s : Stable ν i W C) :
    Stable ν i (insert x (insert y W)) (fun Y => C Y ∧ Y i x = y) := by
  intro v hv H
  have hx := hv x (by simp)
  have hy := hv y (by simp)
  have e := s v (hv.mono (by intro _ h;simp [h])) (fun u => u x = y ∧ H u)
  have a : v⁻¹ x = x := hv.inv x (by simp)
  have b (w : Sym n) : (v*w*v⁻¹) x = y ↔ w x = y := by
    rw [Equiv.Perm.mul_apply,a,Equiv.Perm.mul_apply,←hy,v.injective.eq_iff,hy]
  simp only [b,←and_assoc] at e
  exact e

def mass (ν : Law B) (i : Fin b) (C : Tape n b → Prop) (x y : Fin n) :=
  ν.prob (fun Y => C Y ∧ Y i x = y)

def flow (ν : Law B) (i : Fin b) (C : Tape n b → Prop) (x : Fin n) :=
  ν.prob (fun Y => C Y ∧ Y i x ≠ x)

lemma Stable.rotate (s : Stable ν i W C) (hv : Fixes W v) :
    mass ν i C (v x) (v y) = mass ν i C x y := by
  refine Eq.trans (s v hv (fun w => w (v x) = v y)).symm ?_
  apply ν.prob_congr
  intro Y _
  simp

lemma Stable.flow_eq (s : Stable ν i W C) (hx : x ∉ W) (hy : y ∉ W) :
    flow ν i C x = flow ν i C y := by
  let v := Equiv.swap x y
  refine Eq.trans ?_ (s v (swap_fixes hx hy) (fun w => w y ≠ y))
  apply ν.prob_congr
  intro Y _
  conv_rhs => rw [←show v x = y from Equiv.swap_apply_left _ _]
  simp

end Babai.Alt.Paths
end

noncomputable section -- Babai.FreshHit
/-! The endpoint bound needs one fresh label. When the target is
fresh the sharper bound retains the probability of a move. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

lemma one_label {f : Tape n b → Fin n} (a : ∀ y ∉ W, ν.prob (fun Y => C Y ∧ f Y = y) = p)
    (P : Tape n b → Prop) (h : ∀ Y, C Y → f Y ∉ W → P Y) :
    ((n:ℝ)-W.card)*p ≤ ν.prob P := by
  have e := ν.prob_cells f P (fun _ _ => mem_univ _)
  rw [e]
  have hw : W.card ≤ n := by simpa using card_le_univ W
  have c : ((n:ℝ)-W.card)*p = ∑ _ ∈ Wᶜ, p := by
    rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub hw]
  rw [c]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ Wᶜ)
    (fun _ _ _ => ν.prob_nonneg _))
  refine sum_le_sum fun y hy => ?_
  rw [←a y (mem_compl.mp hy)]
  exact ν.prob_mono fun Y _ q => ⟨q.2,h Y q.1 (by rw [q.2];exact mem_compl.mp hy)⟩

lemma Stable.target (s : Stable ν i W C) (hy : y ∉ W) (ne : x ≠ y) :
    ((n:ℝ)-W.card-1)*mass ν i C x y ≤ flow ν i C x := by
  have a (z : Fin n) (hz : z ∉ insert x W) :
      ν.prob (fun Y => C Y ∧ Y i x = z) = mass ν i C x y := by
    have h := swap_fixes (show y ∉ insert x W by simp [ne.symm,hy]) hz
    have e := s.rotate (x:=x) (y:=y) (h.mono (subset_insert x W))
    rwa [h x (mem_insert_self _ _),Equiv.swap_apply_left] at e
  have c := one_label a (fun Y => C Y ∧ Y i x ≠ x)
    (fun _ hc e => ⟨hc,fun h => e (mem_insert.mpr (.inl h))⟩)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (ν.prob_nonneg _)) c
  have h : ((insert x W).card:ℝ) ≤ W.card+1 := by exact_mod_cast card_insert_le x W
  linarith

lemma flow_le : flow ν i C x ≤ ν.prob C := ν.prob_mono fun _ _ h => h.1

lemma Stable.source (s : Stable ν i W C) (hx : x ∉ W) (ne : x ≠ y) :
    ((n:ℝ)-W.card-1)*mass ν i C x y ≤ ν.prob C := by
  have a (z : Fin n) (hz : z ∉ insert y W) :
      ν.prob (fun Y => C Y ∧ (Y i)⁻¹ y = z) = mass ν i C x y := by
    have h := swap_fixes (show x ∉ insert y W by simp [ne,hx]) hz
    have e := s.rotate (x:=x) (y:=y) (h.mono (subset_insert y W))
    rw [h y (mem_insert_self _ _),Equiv.swap_apply_left] at e
    refine Eq.trans ?_ e
    exact ν.prob_congr (fun Y _ => and_congr_right fun _ =>
      (Y i).symm_apply_eq.trans eq_comm)
  have c := one_label a C (fun _ h _ => h)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (ν.prob_nonneg _)) c
  have h : ((insert y W).card:ℝ) ≤ W.card+1 := by exact_mod_cast card_insert_le y W
  linarith

lemma Stable.into_set (s : Stable ν i W C) (hx : x ∉ W) (a : 1 ≤ M*((n:ℝ)-W.card-1))
    (hp : 0 ≤ M) (Q : Finset (Fin n)) :
    ν.prob (fun Y => C Y ∧ Y i x ≠ x ∧ Y i x ∈ Q) ≤
      Q.card * (M*ν.prob C) := by
  apply ν.union_bound Q (fun z Y => C Y ∧ Y i x = z ∧ x ≠ z)
    (fun Y _ h => ⟨_,h.2.2,h.1,rfl,h.2.1.symm⟩)
  intro z _
  by_cases ne : x = z
  · rw [ν.zero_prob (fun _ _ h => h.2.2 ne)]
    exact mul_nonneg hp (ν.prob_nonneg _)
  refine (ν.prob_mono (Q:=fun Y => C Y ∧ Y i x = z) fun _ _ h => ⟨h.1,h.2.1⟩).trans ?_
  have u := le_mul_of_one_le_left (show 0 ≤ mass ν i C x z from ν.prob_nonneg _) a
  rw [mul_assoc] at u
  exact u.trans (mul_le_mul_of_nonneg_left (s.source hx ne) hp)

end Babai.Alt.Paths
end

noncomputable section -- Babai.MoveRate
/-! The probability of a move at a fresh source is close to the
prescribed fraction of moved labels. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

structure Model (ν : Law B) (P : Finset (Fin n)) (N p : ℝ) : Prop where
  symmetric : Symmetric P ν
  fixes : ∀ Y ∈ B, ∀ i, Fixes P (Y i)
  moves : ∀ Y ∈ B, ∀ i, ((Y i).support.card:ℝ) = N*p
  size : N = (n:ℝ)-P.card
  pos : 0 < N
  nonneg : 0 ≤ p
  one : p ≤ 1

lemma Model.total (h : Model ν P N p) (i : Fin b) (C : Tape n b → Prop) :
    ∑ x, flow ν i C x = N*p*ν.prob C := by
  simp only [flow,Law.prob]
  rw [← ν.linear_sum _ (fun x Y => bit (C Y ∧ Y i x ≠ x)),←ν.scale]
  apply ν.congr
  intro Y hY
  by_cases hc : C Y
  · rw [← h.moves Y hY i,bit_yes hc,mul_one,
      show (Y i).support = univ.filter (fun x => Y i x ≠ x) by ext;simp,←bit_sum]
    simp [hc]
  simp [hc]

lemma Model.flow_bounds (h : Model ν P N p) (s : Stable ν i W C)
    (a : P ⊆ W) (hx : x ∉ W) :
    ((n:ℝ)-W.card)*flow ν i C x ≤ N*p*ν.prob C ∧
      N*p*ν.prob C ≤ ((n:ℝ)-W.card)*flow ν i C x + ((W.card:ℝ)-P.card)*ν.prob C := by
  have hw : W.card ≤ n := by simpa using card_le_univ W
  have e : ∑ y ∈ Wᶜ, flow ν i C y = ((n:ℝ)-W.card)*flow ν i C x := by
    rw [sum_congr rfl (fun y (hy : y ∈ Wᶜ) => s.flow_eq (mem_compl.mp hy) hx),
      sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub hw]
  have c : ∑ y ∈ W, flow ν i C y ≤ ((W.card:ℝ)-P.card)*ν.prob C := by
    rw [← sum_sdiff a]
    have d : ∑ y ∈ P, flow ν i C y = 0 := by
      apply sum_eq_zero
      intro y hy
      exact ν.zero_prob (fun Y hY q => q.2 (h.fixes Y hY i y hy))
    rw [d,add_zero,←Nat.cast_sub (card_le_card a),←card_sdiff_of_subset a,←nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ _ => flow_le
  have l := sum_nonneg (s:=W) fun y _ => show 0 ≤ flow ν i C y from ν.prob_nonneg _
  rw [←h.total i C,←sum_add_sum_compl W,e]
  constructor <;> linarith

structure Room (m : ℕ) (N e : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ 1
  room : 10*((m:ℝ)+1) ≤ e*N

def single (N e : ℝ) := (1+e)/N

lemma Room.free (r : Room m N e) (np : 0 < N) (hw : W.card ≤ P.card+m)
    (h : N = (n:ℝ)-P.card) :
    1 ≤ single N e * ((n:ℝ)-W.card-1) := by
  have w : (W.card:ℝ) ≤ P.card+m := by exact_mod_cast hw
  rw [single,div_mul_eq_mul_div,le_div_iff₀ np]
  have u : N-((m:ℝ)+1) ≤ (n:ℝ)-W.card-1 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by have := r.pos;positivity))
  linarith only [r.room,mul_le_mul_of_nonneg_right r.small
    (by positivity : (0:ℝ) ≤ m+1),Nat.cast_nonneg (α:=ℝ) m]

end Babai.Alt.Paths
end

noncomputable section -- Babai.MoveAccuracy
/-! Two one-step estimates. The lower bound retains only moves
outside a prescribed short list. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

lemma Room.light (u : Room m N e) (np : 0 < N) (a : Q.card ≤ m) :
    Q.card*single N e ≤ e/2 := by
  have b : (Q.card:ℝ) ≤ m := Nat.cast_le.mpr a
  rw [single,←mul_div_assoc,div_le_iff₀ np]
  linarith only [b,u.room,mul_le_mul_of_nonneg_left u.small
    (Nat.cast_nonneg Q.card),Nat.cast_nonneg (α:=ℝ) m]

lemma Room.prob (u : Room m N e) (np : 0 < N) : 0 ≤ single N e :=
  div_nonneg (by linarith [u.pos]) np.le

lemma Model.flow (h : Model ν P N p) (u : Room m N e)
    (s : Stable ν i W C) (a : P ⊆ W) (hw : W.card ≤ P.card+m) (hx : x ∉ W) :
    (p-e/2)*ν.prob C ≤ Paths.flow ν i C x ∧ Paths.flow ν i C x ≤ (p+e/2)*ν.prob C := by
  have h₁ : N-((n:ℝ)-W.card) ≤ m := by
    have b : (W.card:ℝ) ≤ P.card+m := by exact_mod_cast hw
    linarith only [b,h.size]
  have h₂ : N-((n:ℝ)-W.card) ≥ 0 := by
    linarith only [h.size,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card a)]
  have a₀ : 0 ≤ Paths.flow ν i C x := ν.prob_nonneg _
  obtain ⟨l,r⟩ := h.flow_bounds s a hx
  have e₀ : N-((n:ℝ)-W.card) ≤ N*(e/2) := by
    linarith only [u.room,h₁,Nat.cast_nonneg (α:=ℝ) m]
  have t := mul_le_mul_of_nonneg_right e₀ (ν.prob_nonneg C)
  constructor
  · apply le_of_mul_le_mul_left _ h.pos
    rw [h.size] at r t ⊢
    linarith only [r,t,mul_nonneg (show 0 ≤ (n:ℝ)-P.card-((n:ℝ)-W.card) by
      rw [←h.size];exact h₂) a₀]
  apply le_of_mul_le_mul_left _ h.pos
  have r' := mul_le_mul_of_nonneg_left (flow_le (ν:=ν) (i:=i) (C:=C) (x:=x)) h₂
  linarith only [l,r',t]

lemma Model.leave (h : Model ν P N p) (u : Room m N e)
    (s : Stable ν i W C) (a : P ⊆ W) (hw : W.card ≤ P.card+m) (hx : x ∉ W)
    (hq : Q.card ≤ m) :
    (p-e)*ν.prob C ≤ ν.prob (fun Y => C Y ∧ Y i x ∉ Q) := by
  have small := s.into_set hx (u.free h.pos hw h.size) (u.prob h.pos) Q
  rw [←mul_assoc] at small
  have b := small.trans (mul_le_mul_of_nonneg_right (u.light h.pos hq) (ν.prob_nonneg _))
  have c : Paths.flow ν i C x ≤ ν.prob (fun Y => C Y ∧ Y i x ≠ x ∧ Y i x ∈ Q) +
      ν.prob (fun Y => C Y ∧ Y i x ∉ Q) := by
    apply ν.split_le
    intro Y _ e
    rcases Classical.em (Y i x ∈ Q) with q|q
    · exact .inl ⟨e.1,e.2,q⟩
    exact .inr ⟨e.1,q⟩
  linarith only [(h.flow u s a hw hx).1,b,c]

lemma Model.hit (h : Model ν P N p) (u : Room m N e)
    (s : Stable ν i W C) (hw : W.card ≤ P.card+m) (hy : y ∉ W) (ne : x ≠ y) :
    mass ν i C x y ≤ single N e * Paths.flow ν i C x := by
  apply le_trans (le_mul_of_one_le_left
    (by exact ν.prob_nonneg _ : 0 ≤ mass ν i C x y) (u.free h.pos hw h.size))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.target hy ne) (u.prob h.pos)

end Babai.Alt.Paths
end

noncomputable section -- Babai.Paths
/-! A word is stored last move first, so cancellation, truncation and
extension all use the head. The state can be one label or an ordered
tuple. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

def labels (X : Tuples n d) := univ.image X

@[simp] lemma labels_mem {i : Fin d} : X i ∈ labels X :=
  mem_image_of_mem _ (mem_univ _)

@[simp] lemma labels_card (X : Tuples n d) : (labels X).card = d := by
  rw [labels,card_image_of_injective _ X.injective,card_univ,Fintype.card_fin]

def act (Y : Tape n b) : List (Fin b) → Sym n
  | [] => 1
  | i::l => Y i * act Y l

def dest (X : Tuples n d) (Y : Tape n b) (l : List (Fin b)) := act Y l • X

@[simp] lemma start : dest X Y [] = X := one_smul (Sym n) X

lemma step : dest X Y (i::l) = Y i • dest X Y l := mul_smul _ _ _

lemma step_at (a : Fin d) : dest X Y (i::l) a = Y i (dest X Y l a) := rfl

def trace (X : Tuples n d) (Y : Tape n b) : List (Fin b) → List (Tuples n d)
  | [] => []
  | i::l => dest X Y (i::l) :: trace X Y l

def used (X : Tuples n d) (Y : Tape n b) : List (Fin b) → Finset (Fin n)
  | [] => labels X
  | i::l => labels (dest X Y (i::l)) ∪ used X Y l

def clean (X : Tuples n d) (Y : Tape n b) : List (Fin b) → Prop
  | [] => True
  | i::l => clean X Y l ∧ Disjoint (labels (dest X Y (i::l))) (used X Y l)

def seen (X : Tuples n d) (Y : Tape n b) (c : Fin b) :
    List (Fin b) → Finset (Fin n)
  | [] => ∅
  | i::l => if c = i then labels (dest X Y (i::l)) ∪ used X Y l else seen X Y c l

lemma last_in : labels (dest X Y l) ⊆ used X Y l := by
  cases l with
  | nil => simp [used]
  | cons => exact subset_union_left

lemma first_in : labels X ⊆ used X Y l := by
  induction l with
  | nil => exact Subset.rfl
  | cons _ _ ih => exact ih.trans subset_union_right

lemma seen_in : seen X Y c l ⊆ used X Y l := by
  induction l with
  | nil => simp [seen]
  | cons _ _ ih =>
    rw [seen]
    split
    · exact Subset.rfl
    exact ih.trans subset_union_right

lemma use_bound : (used X Y l).card ≤ (l.length+1)*d := by
  induction l with
  | nil => simp [used]
  | cons i l ih =>
    refine (card_union_le _ _).trans ?_
    rw [labels_card,List.length_cons,add_mul,one_mul]
    omega

lemma fresh (a : clean X Y l) (h : ∀ j r, l = j::r → i ≠ j) :
    Disjoint (labels (dest X Y l)) (seen X Y i l) := by
  cases l with
  | nil => simp [seen]
  | cons j r =>
    rw [seen,ite_eq_right (h _ _ rfl)]
    exact (show clean X Y r ∧ _ from a).2.mono_right seen_in

lemma outside (h : Model ν P N p) (hy : Y ∈ B) (a : Disjoint (labels X) P) :
    Disjoint (labels (dest X Y l)) P := by
  induction l with
  | nil => simpa
  | cons i l ih =>
    apply disjoint_left.mpr
    intro y e q
    obtain ⟨t,_,rfl⟩ := mem_image.mp e
    rw [step_at] at q
    have b := h.fixes Y hy i _ q
    exact disjoint_left.mp ih (labels_mem (i:=t)) ((Y i).injective b ▸ q)

end Babai.Alt.Paths
end

noncomputable section -- Babai.PathCells
/-! Trace cells and the stabilizers acting on them. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

def Cell (X : Tuples n d) (l : List (Fin b)) (Y Z : Tape n b) :=
  trace X Z l = trace X Y l

lemma Cell.eq (h : Cell X l Y Z) : dest X Z l = dest X Y l := by
  cases l with
  | nil => simp
  | cons => exact (List.cons.inj h).1

lemma Cell.tail (h : Cell X (i::l) Y Z) : Cell X l Y Z := (List.cons.inj h).2

lemma Cell.used_eq (h : Cell X l Y Z) : used X Z l = used X Y l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [used,used,h.eq,ih h.tail]

lemma Cell.seen_eq (h : Cell X l Y Z) : seen X Z c l = seen X Y c l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [seen,seen,h.eq,h.tail.used_eq,ih h.tail]

lemma Cell.clean_iff (h : Cell X l Y Z) : clean X Z l ↔ clean X Y l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [clean,clean,h.eq,h.tail.used_eq,ih h.tail]

lemma change_cell (e : Fixes (seen X Y c l) v) :
    Cell X l Y (change c v Y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have a : seen X Y c l ⊆ seen X Y c (i::l) := by
      rw [seen]
      split
      · exact seen_in.trans subset_union_right
      exact Subset.rfl
    have t := ih (e.mono a)
    apply List.cons.injEq _ _ _ _ |>.mpr
    refine ⟨?_,t⟩
    rw [step,t.eq]
    by_cases q : c = i
    · subst c
      rw [at_colour,seen,ite_eq_left rfl] at *
      apply Function.Embedding.ext
      intro j
      change v (Y i (v⁻¹ (dest X Y l j))) = dest X Y (i::l) j
      rw [e.inv _ (mem_union_right _ (last_in labels_mem))]
      exact e _ (mem_union_left _ labels_mem)
    rw [elsewhere (Ne.symm q),step]

lemma cell_stable (h : Model ν P N p) (X : Tuples n d) (l : List (Fin b))
    (Y : Tape n b) (i : Fin b) :
    Stable ν i (P ∪ seen X Y i l) (Cell X l Y) := by
  apply stable_of_cell h.symmetric subset_union_left
  intro Z v b c
  exact (change_cell (c.mono (by rw [b.seen_eq];exact subset_union_right))).trans b

def Both (X : Tuples n d) (l l' : List (Fin b)) (Y Z : Tape n b) :=
  Cell X l Y Z ∧ Cell X l' Y Z

lemma both_stable (h : Model ν P N p) (X : Tuples n d) (l l' : List (Fin b))
    (Y : Tape n b) (i : Fin b) :
    Stable ν i (P ∪ (seen X Y i l ∪ seen X Y i l')) (Both X l l' Y) := by
  apply stable_of_cell h.symmetric subset_union_left
  intro Z v b c
  obtain ⟨a,d⟩ := b
  have s : Fixes (seen X Z i l) v := c.mono (by
    rw [a.seen_eq];exact subset_union_left.trans subset_union_right)
  have t : Fixes (seen X Z i l') v := c.mono (by
    rw [d.seen_eq];exact subset_union_right.trans subset_union_right)
  exact ⟨Eq.trans (change_cell s) a,Eq.trans (change_cell t) d⟩

end Babai.Alt.Paths
end

noncomputable section -- Babai.ValidPath
/-! The probability of a clean path. Only the source needs to be fresh,
and a repeated vertex is enough to reject the path. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}

abbrev Legal (l : List (Fin b)) := l.IsChain (· ≠ ·)

lemma Legal.different (h : Legal (i::l)) : ∀ j r, l = j::r → i ≠ j := by
  rintro j r rfl
  exact h.rel

def live (ν : Law B) (X : Tuples n d) (l : List (Fin b)) :=
  ν.prob (fun Y => clean X Y l)

lemma live_unit : live ν X [] = 1 := by
  unfold live Law.prob
  simp [clean,Law.const]

lemma live_nn : 0 ≤ live ν X l := ν.prob_nonneg _
lemma live_le : live ν X l ≤ 1 := ν.prob_le_one _

lemma Model.hit_used (h : Model ν P N p) (u : Room m N e) (a : Disjoint (labels X) P)
    (len : (l.length+1)*d ≤ m) (good : Legal (i::l)) (j : Fin d) :
    ν.prob (fun Y => clean X Y l ∧ dest X Y (i::l) j ∈ used X Y l) ≤
      (1-p+e)*live ν X l := by
  have pos : 0 ≤ 1-p+e := by linarith [h.one,u.pos]
  apply ν.by_cells (fun Y => trace X Y l)
  intro Y hy
  let C := Cell X l Y
  by_cases cy : clean X Y l
  · have st := cell_stable h X l Y i
    have hx : dest X Y l j ∉ P ∪ seen X Y i l := by
      rw [mem_union]
      exact not_or.mpr ⟨disjoint_left.mp (outside h hy a) labels_mem,
        disjoint_left.mp (fresh cy good.different) labels_mem⟩
    have s : (used X Y l).card ≤ m := use_bound.trans len
    have z := h.leave u st subset_union_left
      ((card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card seen_in).trans s) _))
      hx s
    have d := ν.partition C (fun Z => Z i (dest X Y l j) ∈ used X Y l)
    have eq : ν.prob (fun Z => trace X Z l = trace X Y l ∧ clean X Z l) = ν.prob C :=
      ν.prob_congr (fun _ _ => ⟨fun q => q.1,fun q => ⟨q,(Cell.clean_iff q).mpr cy⟩⟩)
    rw [eq]
    have l₁ : ν.prob (fun Z => trace X Z l = trace X Y l ∧ clean X Z l ∧
        dest X Z (i::l) j ∈ used X Z l) ≤
        ν.prob (fun Z => C Z ∧ Z i (dest X Y l j) ∈ used X Y l) := by
      apply ν.prob_mono
      intro Z _ b
      have e : Cell X l Y Z := b.1
      refine ⟨e,?_⟩
      rw [← e.eq,←e.used_eq]
      exact b.2.2
    linarith only [l₁,z,d]
  rw [ν.zero_prob (fun _ _ b => cy ((Cell.clean_iff b.1).mp b.2.1))]
  exact mul_nonneg pos (ν.prob_nonneg _)

lemma Model.live_step (h : Model ν P N p) (u : Room m N e) (a : Disjoint (labels X) P)
    (len : (l.length+1)*d ≤ m) (good : Legal (i::l)) :
    (1-d*(1-p+e))*live ν X l ≤ live ν X (i::l) := by
  let A (Y : Tape n b) := clean X Y l
  let E (Y : Tape n b) := Disjoint (labels (dest X Y (i::l))) (used X Y l)
  have c := ν.union_bound univ
    (fun j Y => clean X Y l ∧ dest X Y (i::l) j ∈ used X Y l)
    (P:=fun Y => A Y ∧ ¬ E Y)
    (fun Y _ q => by
      obtain ⟨x,hx,e⟩ := not_disjoint_iff.mp q.2
      obtain ⟨j,t,rfl⟩ := mem_image.mp hx
      exact ⟨j,t,q.1,e⟩)
    (fun j _ => h.hit_used u a len good j)
  rw [card_univ,Fintype.card_fin] at c
  have z : live ν X (i::l) + ν.prob (fun Y => A Y ∧ ¬E Y) = live ν X l :=
    ν.partition A E
  linarith only [z,c]

end Babai.Alt.Paths
end

noncomputable section -- Babai.TupleHit
/-! Fresh target estimate for an entire tuple, without any restriction
on how its sources may have appeared in another history. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}

lemma Model.live_power (h : Model ν P N p) (u : Room m N e) (a : Disjoint (labels X) P)
    (len : l.length*d ≤ m) (good : Legal l) (ge : 0 ≤ 1-d*(1-p+e)) :
    (1-d*(1-p+e))^l.length ≤ live ν X l := by
  induction l with
  | nil => simp [live_unit]
  | cons i l ih =>
    have t : Legal l := good.tail
    rw [List.length_cons,pow_succ']
    have s : l.length*d ≤ m := (Nat.mul_le_mul_right d (Nat.le_succ l.length)).trans len
    exact (mul_le_mul_of_nonneg_left (ih s t) ge).trans (h.live_step u a len good)

lemma Model.live_linear (h : Model ν P N p) (u : Room m N e) (a : Disjoint (labels X) P)
    (len : l.length*d ≤ m) (good : Legal l) (ge : 0 ≤ 1-d*(1-p+e)) :
    1-l.length*(d*(1-p+e)) ≤ live ν X l := by
  rw [sub_eq_add_neg,←mul_neg]
  exact (one_add_mul_le_pow (by linarith) _).trans (h.live_power u a len good ge)

lemma Model.subtuple (h : Model ν P N p) (u : Room m N e)
    (X R : Tuples n d) (hx : Disjoint (labels X) (labels R)) 
    (J : Finset (Fin d)) (hr : ∀ j ∈ J, R j ∉ W) (s : Stable ν i W C) (hw : W.card + 2*J.card ≤ P.card+m) :
    ν.prob (fun Y => C Y ∧ ∀ j ∈ J, Y i (X j) = R j) ≤
      (single N e)^J.card * ν.prob C := by
  induction J using Finset.induction_on generalizing W C with
  | empty =>
    simp only [card_empty,pow_zero,one_mul]
    exact ν.prob_mono fun _ _ a => a.1
  | @insert j J hj ih =>
    rw [card_insert_of_notMem hj] at hw ⊢
    let T := insert (X j) (insert (R j) W)
    let A (Y : Tape n b) := C Y ∧ Y i (X j) = R j
    have upper : T.card + 2*J.card ≤ P.card+m := by
      have t := card_insert_le (X j) (insert (R j) W)
      have r := card_insert_le (R j) W
      unfold T;omega
    have hit := (h.hit u s (by omega) (hr j (mem_insert_self _ _))
      (x:=X j) (by intro c; exact disjoint_left.mp hx labels_mem (by rw [c];exact labels_mem))).trans
        (mul_le_mul_of_nonneg_left flow_le (u.prob h.pos))
    have d := ih (C:=A) (W:=T) ?_ (s.test) upper
    · refine (ν.prob_mono (Q:=fun Y => A Y ∧ ∀ k ∈ J, Y i (X k) = R k) ?_).trans ?_
      · intro Y _ q
        exact ⟨⟨q.1,q.2 j (mem_insert_self _ _)⟩,fun k hk => q.2 _ (mem_insert_of_mem hk)⟩
      rw [pow_succ,mul_assoc]
      exact d.trans (mul_le_mul_of_nonneg_left hit (pow_nonneg (u.prob h.pos) _))
    intro k hk
    simp only [T,mem_insert]
    refine not_or.mpr ⟨?_,not_or.mpr ⟨?_,hr k (mem_insert_of_mem hk)⟩⟩
    · intro eq
      exact disjoint_left.mp hx (labels_mem (i:=j)) (by rw [←eq];exact labels_mem)
    exact fun eq => hj (R.injective eq ▸ hk)

lemma Model.tuple (h : Model ν P N p) (u : Room m N e)
    (s : Stable ν i W C) (hw : W.card + 2*d ≤ P.card+m)
    (hx : Disjoint (labels X) (labels R)) (hr : Disjoint (labels R) W) :
    ν.prob (fun Y => C Y ∧ Y i • X = R) ≤ (single N e)^d * ν.prob C := by
  have a := h.subtuple u X R hx univ (fun j _ => disjoint_left.mp hr labels_mem) s
    (by rwa [card_univ,Fintype.card_fin])
  rw [card_univ,Fintype.card_fin] at a
  exact le_trans (ν.prob_mono fun _ _ e => ⟨e.1,fun j _ => DFunLike.congr_fun e.2 j⟩) a

end Babai.Alt.Paths
end

noncomputable section -- Babai.TwoTraces
/-! Comparing two transcripts, testing success only on cells where
it is possible. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {B D : Finset (Tape n b)} {ν : Law B} {μ : Law D} {Y Z : Tape n b}
  {C H : Tape n b → Prop} {σ : Sym n} {l l' : List (Fin b)}
  {X R : Tuples n d}

variable {T : Type*} {F : Finset T} {V : T → Sym n} {κ : Law F}

variable {L : ℕ}

def fits (m d : ℕ) (l l' : List (Fin b)) := (l.length+l'.length+4)*d ≤ m

lemma fits.mono {u v : List (Fin b)} (h : fits m d l l')
    (a : u.length ≤ l.length) (c : v.length ≤ l'.length) : fits m d u v :=
  (Nat.mul_le_mul_right _ (by omega : u.length+v.length+4 ≤ l.length+l'.length+4)).trans h

lemma fits.swap (h : fits m d l l') : fits m d l' l := by
  unfold fits
  rw [Nat.add_comm l'.length]
  exact h

lemma fits.bound (a : fits m d l l') :
    (P ∪ (seen X Y i l ∪ seen X Y i l')).card + 2*d ≤ P.card + m := by
  have t (q : List (Fin b)) : (seen X Y i q).card ≤ (q.length+1)*d :=
    (card_le_card seen_in).trans use_bound
  have e := (card_union_le P (seen X Y i l ∪ seen X Y i l')).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add (t l) (t l'))) _)
  unfold fits at a
  nlinarith

lemma Both.refl (X : Tuples n d) (l l' : List (Fin b)) (Y : Tape n b) :
    Both X l l' Y Y := ⟨rfl,rfl⟩

lemma from_cells {A D : Tape n b → Prop} (ν : Law B) (X : Tuples n d)
    (l l' : List (Fin b)) (hp : 0 ≤ p)
    (a : ∀ Y ∈ B, A Y → ∀ Z, Both X l l' Y Z → D Z)
    (h : ∀ Y ∈ B, A Y →
      ν.prob (fun Z => Both X l l' Y Z ∧ A Z) ≤ p*ν.prob (Both X l l' Y)) :
    ν.prob A ≤ p*ν.prob D := by
  let F := fun Y => (trace X Y l,trace X Y l')
  have e (Y Z) : F Z = F Y ↔ Both X l l' Y Z := Prod.mk.injEq _ _ _ _ |>.to_iff
  apply ν.by_cells F
  intro V _
  by_cases f : ∃ Y ∈ B, F Y = F V ∧ A Y
  · obtain ⟨Y,hy,he,d⟩ := f
    simp_rw [←he,e]
    refine (h Y hy d).trans (mul_le_mul_of_nonneg_left ?_ hp)
    exact ν.prob_mono fun Z _ c => ⟨c,a Y hy d Z c⟩
  rw [ν.zero_prob fun Y hy k => f ⟨Y,hy,k⟩]
  exact mul_nonneg hp (ν.prob_nonneg _)

def Together (X : Tuples n d) (l l' : List (Fin b)) (Y : Tape n b) :=
  clean X Y l ∧ clean X Y l'

def Meet (X : Tuples n d) (l l' : List (Fin b)) (Y : Tape n b) :=
  Together X l l' Y ∧ dest X Y l = dest X Y l'

lemma Together.cell (e : Both X l l' Y Z) (h : Together X l l' Y) :
    Together X l l' Z :=
  ⟨e.1.clean_iff.mpr h.1,e.2.clean_iff.mpr h.2⟩

lemma Meet.overlap (h : Meet X (i::l) l' Y) :
    Disjoint (labels (dest X Y l')) (used X Y l) := by
  rw [←h.2]
  exact (show clean X Y l ∧ _ from h.1.1).2

lemma Meet.reduce (h : Meet X (i::l) (i::l') Y) : Meet X l l' Y := by
  have e := h.2
  rw [step,step] at e
  exact ⟨⟨(show _ ∧ _ from h.1.1).1,(show _ ∧ _ from h.1.2).1⟩,MulAction.injective (Y i) e⟩

lemma Meet.switch (h : Meet X l l' Y) : Meet X l' l Y := ⟨h.1.symm,h.2.symm⟩

end Babai.Alt.Paths
end
