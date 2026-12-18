import Reduction.Restriction

noncomputable section -- Babai.OrbChoice
/-! Realizing a large endpoint set using a fixed number of actual
short permutations fixing the prescribed labels. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths Arrows
variable {h : Finset (Fin n) → A n}

variable {H K : Type*} {F : Finset H} {F' : Finset K} {κ : Law F} {κ' : Law F'}
  {V : H → Sym n} {V' : K → Sym n} {c : Fin (n+1)}

open Blocks
variable {X : Tuples n 1}

lemma bank_pos : 0 < bank := by decide
attribute [local irreducible] bank

abbrev trials (n : ℕ) := depth n + depth n

theorem Close.reach (a : Size n q) (size : (n:ℝ) ≤ 5*N) (e : N = (n:ℝ)-P.card)
    (l : Close κ V κ' V' (trials n) (tolerance n (trials n)))
    (fixed : ∀ w ∈ F', Fixes P (V' w)) (move : ∀ w ∈ F', n < 4*(V' w).support.card)
    (symm : SymmetricOff P κ' V') (hx : Disjoint (labels X) P) :
    ∃ w ∈ pool F (bank+bank), 98/100*N <
      ((endpoints X (depth n) (produce V w)).card:ℝ) := by
  obtain ⟨c,w,z,comp⟩ := l.transport a
  have np : 0 < N := by linarith only [a.large.pos,size]
  obtain ⟨lo,hi⟩ := count_range fixed move e np z
  have t : Paths.Model (tapes (κ'.givenEvent z) V' (bank+bank)) P N (c.val/N) := by
    apply tape_model (cond_sym symm z) (fun w hw => fixed w (mem_filter.mp hw).1) _
      e np (by positivity) hi
    intro y hy
    rw [mul_div_cancel₀ _ np.ne']
    exact Nat.cast_inj.mpr (mem_filter.mp hy).2
  have u := bank_budget a size (show N ≤ n by rw [e];simp) lo hi
  obtain ⟨y,hy,eq⟩ := one_reach t (bank_room a size) comp u bank_pos
    (Nat.cast_pos.mp a.large.pos) hx le_rfl le_rfl
  exact ⟨y,pool_mem.mpr (fun i => (mem_filter.mp (pool_mem.mp hy i)).1),eq⟩

def LongOrbit (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :=
  ∃ (X : Tuples n 1) (W : Fin (bank+bank) → A n),
    Disjoint (labels X) P ∧ (∀ i, W i ∈ ball S (4*r) ∧ Fixes P (W i).val) ∧
    98/100*((n:ℝ)-P.card) <
      ((endpoints X (depth n) (produce Subtype.val W)).card:ℝ)

lemma start_off (h : P.card < n) : ∃ X : Tuples n 1, Disjoint (labels X) P := by
  have e : Pᶜ.Nonempty := by rw [←card_pos,card_compl,Fintype.card_fin];omega
  obtain ⟨x,hx⟩ := e
  let X : Tuples n 1 := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨X,disjoint_left.mpr ?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_compl.mp hx

lemma careful.orbit (a : Size n q) (hr : 0 ≤ r) (f : Fixers S (2*r) u h)
    (e : (above u P).Nonempty) (size : (n:ℝ) ≤ 5*((n:ℝ)-P.card))
    {μ : Law (ball S r)}
    (c : careful μ h u (trials n) (tolerance n (trials n)) P) :
    LongOrbit S r P := by
  obtain ⟨X,hx⟩ := start_off (P:=P) (Nat.cast_lt (α:=ℝ) |>.mp
    (by linarith only [size,a.large.pos]))
  have t (D : Finset (Fin n)) (hD : D ∈ above u P) (v : Sym n) :
      Fixes P (readout h D v) :=
    fun x h => readout_fixes f (above_mem.mp hD).1 v ((above_mem.mp hD).2 h)
  obtain ⟨w,hw,l⟩ := (c.close e).reach a size rfl
    (fun z hz => t _ (mem_product.mp hz).1 _)
    (fun z hz => readout_moves f (above_mem.mp (mem_product.mp hz).1).1 _)
    (invariant e h) hx
  have s (i) := mem_product.mp (pool_mem.mp hw i)
  choose W wh we using (fun i => readout_word f
    (above_mem.mp (s i).1).1 hr (by positivity) (s i).2)
  have a' : produce Subtype.val W = produce (realTurn h) w := funext we
  refine ⟨X,W,hx,fun i => ⟨ball_mono (by linarith) (wh i),?_⟩,by rwa [a']⟩
  rw [we]
  exact t _ (s i).1 _

end Babai.Alt.Finish
end

noncomputable section -- Babai.Setwise
/-! Count setwise and pointwise stabilizers in short balls. We use
all words, including those with coincident restrictions. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths

def setwise (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :=
  (ball S (2*r)).filter fun w => rename w.val P = P

def pointwise (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :=
  (ball S (8*r)).filter fun w => Fixes P w.val

lemma setwise_pos (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :
    0 < ((setwise S r P).card:ℝ) := by
  apply Nat.cast_pos.mpr
  apply card_pos.mpr
  exact ⟨1,mem_filter.mpr ⟨one_ball _ _,by ext x;simpa using renamed_mem (1 : Sym n) P x⟩⟩

lemma pointwise_pos (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :
    0 < ((pointwise S r P).card:ℝ) := by
  apply Nat.cast_pos.mpr
  exact card_pos.mpr ⟨1,mem_filter.mpr ⟨one_ball _ _,fun _ _ => rfl⟩⟩

lemma setwise_le (hr : 0 ≤ r) (P : Finset (Fin n)) :
    (ball S r).card ≤ n.choose P.card * (setwise S r P).card := by
  let f := fun v : A n => rename v.val P
  have h (D : Finset (Fin n)) : ∃ w ∈ ball S r, D ∈ (ball S r).image f → f w = D := by
    by_cases hd : D ∈ (ball S r).image f
    · obtain ⟨w,hw,e⟩ := mem_image.mp hd
      exact ⟨w,hw,fun _ => e⟩
    exact ⟨1,one_ball _ _,fun b => (hd b).elim⟩
  choose w hw we using h
  rw [show n.choose P.card = (layer (Fin n) P.card).card by rw [layer_size,Fintype.card_fin],
    ←card_product]
  apply card_le_card_of_injOn (fun v => (f v,(w (f v))⁻¹*v))
  · intro v hv
    refine mem_product.mpr ⟨layer_mem.mpr (renamed_card _ _),mem_filter.mpr ⟨?_,?_⟩⟩
    · rw [two_mul];exact mem_ball_mul hr hr (mem_ball_inv (hw _)) hv
    change rename ((w (f v)).val⁻¹ * v.val) P = P
    rw [rename_mul,← show rename (w (f v)).val P = rename v.val P from
      we _ (mem_image_of_mem f hv),rename_inv]
  intro v _ z _ eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  rw [a] at b
  exact mul_left_cancel b

lemma pointwise_le (hr : 0 ≤ r) (P : Finset (Fin n)) :
    ((ball S r).image (viewAt P)).card * (pointwise S r P).card ≤ (ball S (9*r)).card := by
  have h (y : ↥P → Fin n) : ∃ w ∈ ball S r,
      y ∈ (ball S r).image (viewAt P) → viewAt P w = y := by
    by_cases hy : y ∈ (ball S r).image (viewAt P)
    · obtain ⟨w,hw,e⟩ := mem_image.mp hy
      exact ⟨w,hw,fun _ => e⟩
    exact ⟨1,one_ball _ _,fun b => (hy b).elim⟩
  choose w hw we using h
  have seen {y : ↥P → Fin n} {g : A n}
      (a : (y,g) ∈ (ball S r).image (viewAt P) ×ˢ pointwise S r P) :
      viewAt P (w y*g) = y := by
    obtain ⟨hy,hg⟩ := mem_product.mp a
    refine Eq.trans ?_ (we _ hy)
    apply Law.seen_eq.mpr
    intro x hx
    change (w y).val (g.val x) = (w y).val x
    rw [(mem_filter.mp hg).2 x hx]
  rw [←card_product]
  apply card_le_card_of_injOn (fun u => w u.1*u.2)
  · rintro ⟨y,g⟩ hg
    rw [show 9*r = r+8*r by ring]
    exact mem_ball_mul hr (by positivity) (hw _) (mem_filter.mp (mem_product.mp hg).2).1
  rintro ⟨y,g⟩ hy ⟨z,v⟩ hz e
  have d : y = z := (seen hy).symm.trans ((congrArg (viewAt P) e).trans (seen hz))
  subst z
  exact Prod.ext rfl (mul_left_cancel (show w y*g = w y*v from e))

end Babai.Alt.Finish
end

noncomputable section -- Babai.EndpointFix
/-! Commuting with each of the chosen permutations propagates a
single fixed label along all words in their indices. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin (b+b) → A n} {X : Tuples n 1}

lemma kept (fix : ∀ i, Fixes P (W i).val) (hx : Disjoint (labels X) P)
    (l : List (Fin (b+b))) : dest X (produce Subtype.val W) l 0 ∉ P := by
  induction l with
  | nil => rw [Paths.start];exact disjoint_left.mp hx labels_mem
  | cons i l ih =>
    rw [step_at]
    intro a
    exact ih (((W i).val.injective (fix i _ a)) ▸ a)

lemma passed (c : ∀ i, g*W i = W i*g) (hx : g.val (X 0) = X 0) (l : List (Fin (b+b))) :
    g.val (dest X (produce Subtype.val W) l 0) = dest X (produce Subtype.val W) l 0 := by
  induction l with
  | nil => rwa [Paths.start]
  | cons i l ih =>
    rw [step_at]
    change (g*W i).val _ = _
    rw [c]
    change (W i).val (g.val _) = _
    rw [ih]
    rfl

lemma common_fixed (fix : ∀ i, Fixes P (W i).val) (hx : Disjoint (labels X) P)
    (c : ∀ i, g*W i = W i*g) (hx' : g.val (X 0) = X 0)
    (sub : D ⊆ P) (fd : Fixes D g.val) (L : ℕ) :
    (endpoints X L (produce Subtype.val W)).card+D.card ≤ (fixed g).card := by
  let E := endpoints X L (produce Subtype.val W)
  let f := fun Y : Tuples n 1 => Y 0
  have inj : Function.Injective f := by
    intro Y Z h
    exact Function.Embedding.ext fun i => by rw [Subsingleton.elim i 0];exact h
  have e (x) (h : x ∈ E.image f) : x ∉ P ∧ x ∈ fixed g := by
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp h
    obtain ⟨l,_,rfl⟩ := mem_image.mp hY
    exact ⟨kept fix hx l,mem_fixed.mpr (passed c hx' l)⟩
  have d : Disjoint (E.image f) D :=
    disjoint_left.mpr fun x h h' => (e x h).1 (sub h')
  rw [←card_image_of_injective E inj,←card_union_of_disjoint d]
  exact card_le_card (union_subset (fun x h => (e x h).2)
    (fun x h => mem_fixed.mpr (fd x h)))

lemma no_collision (hr : 0 ≤ r) (far : Far S r)
    (fix : ∀ i, Fixes P (W i).val) (hx : Disjoint (labels X) P)
    (large : 98/100*((n:ℝ)-P.card) < ((endpoints X L (produce Subtype.val W)).card:ℝ))
    (sub : D ⊆ P) (few : (P.card:ℝ)-D.card ≤ (n:ℝ)/5)
    (hv : v ∈ setwise S r P) (hw : w ∈ setwise S r P)
    (c : ∀ i, v⁻¹*W i*v = w⁻¹*W i*w)
    (eq : v.val.symm (X 0) = w.val.symm (X 0))
    (same : ∀ x ∈ D, v.val.symm x = w.val.symm x) : v = w := by
  by_contra ne
  have e {x : Fin n} (a : v.val.symm x = w.val.symm x) : (v*w⁻¹).val x = x := by
    change v.val (w.val.symm x) = x
    rw [←a,Equiv.apply_symm_apply]
  have h := common_fixed fix hx (fun i => commute_of_same_conjugate (c i)) (e eq)
    sub (fun x h => e (same _ h)) L
  have g : v*w⁻¹ ∈ ball S (4*r) := by
    rw [show 4*r = 2*r+2*r by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_filter.mp hv).1
      (mem_ball_inv (mem_filter.mp hw).1)
  have u := (Nat.cast_le (α:=ℝ) |>.mpr h).trans (far.few g (mt mul_inv_eq_one.mp ne))
  rw [Nat.cast_add] at u
  linarith only [u,few,large,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) P.card]

end Babai.Alt.Finish
end

noncomputable section -- Babai.Multiplicity
/-! Encoding a short setwise stabilizer element by its conjugate list,
one preimage and at most |P|−floor(n/5) further preimages. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

def extras (n t : ℕ) := t-n/5

lemma mark_size (P : Finset (Fin n)) :
    ∃ D ⊆ P, D.card = extras n P.card ∧ (P.card:ℝ)-D.card ≤ (n:ℝ)/5 := by
  obtain ⟨D,hD⟩ := powersetCard_nonempty.mpr (show extras n P.card ≤ P.card by
    unfold extras;omega)
  obtain ⟨sub,c⟩ := mem_powersetCard.mp hD
  refine ⟨D,sub,c,?_⟩
  have q : 5*(P.card:ℝ) ≤ (n:ℝ)+5*D.card := by
    exact_mod_cast (show 5*P.card ≤ n+5*D.card by unfold extras at c;omega)
  linarith only [q]

lemma back_mem (hr : 0 ≤ r) (hv : v ∈ setwise S r P)
    (hw : w ∈ ball S (4*r)) (f : Fixes P w.val) :
    Blocks.back v w ∈ pointwise S r P := by
  obtain ⟨hv,a⟩ := mem_filter.mp hv
  apply mem_filter.mpr
  refine ⟨ball_mono (by linarith) (Blocks.back_length (by positivity) (by positivity) hv hw),?_⟩
  intro x hx
  exact Blocks.back_at.mpr (f _ (a ▸ (renamed_mem v.val P x).mpr hx))

def marks (S : Finset (A n)) (r : ℝ) (P D : Finset (Fin n)) (m : ℕ) :=
  pool (pointwise S r P) m ×ˢ (univ : Finset (Fin n)) ×ˢ (univ : Finset (↥D → Fin n))

lemma marks_card (S : Finset (A n)) (r : ℝ) (P D : Finset (Fin n)) (m : ℕ) :
    (marks S r P D m).card = (pointwise S r P).card^m*n^(D.card+1) := by
  simp only [marks,card_product,card_univ,pool_card,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,pow_succ']

def lettering (D : Finset (Fin n)) (W : Fin b → A n) (X : Tuples n 1) (v : A n) :=
  (fun i => Blocks.back v (W i),v.val.symm (X 0),fun x : ↥D => v.val.symm x)

theorem LongOrbit.count (hr : 0 ≤ r) (far : Far S r) (o : LongOrbit S r P) :
    (setwise S r P).card ≤ (pointwise S r P).card^(bank+bank)*n^(extras n P.card+1) := by
  obtain ⟨X,W,hx,ok,big⟩ := o
  obtain ⟨D,sub,eq,few⟩ := mark_size P
  rw [←eq,←marks_card]
  apply card_le_card_of_injOn (lettering D W X)
  · intro v hv
    exact mem_product.mpr ⟨pool_mem.mpr (fun i => back_mem hr hv (ok i).1 (ok i).2),
      mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
  intro v hv w hw e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨u,l⟩ := Prod.mk.inj b
  exact no_collision hr far (fun i => (ok i).2) hx big sub few hv hw
    (fun i => congrFun a i) u (fun x h => congrFun l ⟨x,h⟩)

end Babai.Alt.Finish
end

noncomputable section -- Babai.RecoverBound
/-! Logarithmic form of the multiplicity obstruction to slow growth. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

lemma LongOrbit.debt (hn : 1 ≤ n) (hr : 0 ≤ r) (far : Far S r) (o : LongOrbit S r P) :
    volume S r ≤ log (n.choose P.card:ℝ) +
      ((extras n P.card:ℝ)+1)*log (n:ℝ) +
      ((bank+bank:ℕ):ℝ)*(volume S (9*r)-width (ball S r) P) := by
  have h : P.card ≤ n := by simpa using card_le_univ P
  have h1 := Vtlean.NonVN.card_pos S r
  have s := setwise_pos S r P
  have f := pointwise_pos S r P
  have b : 0 < (n.choose P.card:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have i : 0 < (((ball S r).image (viewAt P)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (image_nonempty.mpr ⟨1,one_ball _ _⟩))
  have u := log_le_log h1 (Nat.cast_le.mpr (setwise_le (S:=S) hr P))
  rw [Nat.cast_mul,Real.log_mul b.ne' s.ne'] at u
  have v := log_le_log s (Nat.cast_le.mpr (o.count hr far))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_add (extras _ _),Nat.cast_one] at v
  have g := Nat.cast_le (α:=ℝ) |>.mpr (pointwise_le (S:=S) hr P)
  rw [Nat.cast_mul] at g
  have z := log_le_log (mul_pos i f) g
  rw [Real.log_mul i.ne' f.ne'] at z
  unfold volume width
  linarith only [u,v,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) (bank+bank))]

lemma choose_both {α : Type*} {F : Finset α} (κ : Law F) {A B : α → Prop}
    (a : κ.prob (fun x => ¬A x) ≤ 1/2) (b : κ.prob (fun x => ¬B x) ≤ 1/4) :
    ∃ x ∈ F, A x ∧ B x := by
  apply κ.choose_ok
  refine lt_of_le_of_lt ((κ.split_le ?_).trans (add_le_add a b)) (by norm_num)
  intro x _ h
  exact not_and_or.mp h

end Babai.Alt.Finish
end

noncomputable section -- Babai.TerminalGain
/-! The complete terminal growth argument with the numerical
conditions on the integer and real parameters separated out. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

def bill (n t : ℕ) := log (n.choose t:ℝ) + ((extras n t:ℝ)+1)*log (n:ℝ)

structure Control (n k t u d m j : ℕ) (ε p s γ E : ℝ) : Prop where
  indices : Nest.Range n k t u d
  degree : d+2*trials n ≤ k
  low : d ≤ k-1
  right : 0 ≤ s
  prec : (n:ℝ)^2*Nest.rate n k t u d ≤ 1/2*(n:ℝ)⁻¹
  enough : (n:ℝ)/6 ≤ (n:ℝ)-t-1
  yes : 1000+2*(j:ℝ) ≤ (m+1:ℝ)*(p-(n:ℝ)⁻¹)
  no : (n:ℝ)*(2^(m+1)*(6*exp s/n+(n:ℝ)⁻¹)^j) ≤ 1/100
  price : m*((1+γ)*E)+u*log (n:ℝ)+2*log (n:ℝ) ≤ ((m:ℝ)+1)*E
  pos : 0 < E
  small : 0 < ε
  success : (1-3*ε)*E ≤ t*(s*(1-p))
  up : (n:ℝ)^(3*trials n+2)*Nest.rate n k t u d ≤ 1/4*tolerance n (trials n)
  openSpace : (n:ℝ) ≤ 5*((n:ℝ)-t)
  fewer : u*log (n:ℝ) < E
  margin : bill n t + ((bank+bank:ℕ):ℝ)*((γ+6*ε)*E) < E

lemma Far.fixing (a : Far S r) (hn : 0 < n) (hr : 0 ≤ r) (e : u*log (n:ℝ) < volume S r) :
    ∃ h, Fixers S (2*r) u h := by
  have all (P : Finset (Fin n)) :
      ∃ g : A n, P.card = u → g ∈ ball S (2*r) ∧ (∀ x ∈ P, g.val x = x) ∧
        n < 4*(moved g).card := by
    by_cases b : P.card = u
    · obtain ⟨g,hg,d,f⟩ := nontrivial_fixer hn hr b e
      exact ⟨g,fun _ => ⟨hg,f,a _ (ball_mono (by linarith) hg) d⟩⟩
    exact ⟨1,fun c => (b c).elim⟩
  choose h hh using all
  exact ⟨h,fun P v => (hh P v).1,fun P v => (hh P v).2.1,fun P v => (hh P v).2.2⟩

lemma grow_mono (S : Finset (A n)) (hr : r ≤ s) : volume S r ≤ volume S s :=
  log_le_log (Vtlean.NonVN.card_pos _ _) (Nat.cast_le.mpr (card_le_card (ball_mono hr)))

theorem terminal_gain (h : Control n k t u d m j ε p s γ (volume S r))
    (a : Blocks.Size n q) (hr : 0 ≤ r) (far : Far S r)
    (level : Level S r k) : (1+γ)*volume S r < volume S (9*r) := by
  by_contra! slow
  obtain ⟨_,μ,law⟩ := level
  have np := Nat.cast_pos.mp a.large.pos
  have e := (grow_mono S (by linarith : 4*r ≤ 9*r)).trans slow
  have g := mean_width h.indices h.low law hr far h.right h.prec h.enough h.yes h.no
    ((add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left e
      (Nat.cast_nonneg (α:=ℝ) m)) _) _).trans h.price)
  obtain ⟨f,hf⟩ := far.fixing np hr h.fewer
  have z := many_careful h.indices h.degree law (by unfold tolerance;positivity) h.up f
  have b := (h.indices.ab.trans h.indices.bn).le
  obtain ⟨P,hP,wide,ok⟩ := choose_both (Law.uniform (layer_ready b))
    (many_wide b h.small h.pos (h.success.trans g)) z
  have c := layer_mem.mp hP
  have o := ok.orbit a hr hf (above_ready (c.le.trans h.indices.ab.le) h.indices.bn.le)
    (by rw [c];exact h.openSpace)
  have v := o.debt np hr far
  rw [c] at v
  apply h.margin.not_ge
  refine v.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  linarith only [slow,wide]

end Babai.Alt.Finish
end

noncomputable section -- Babai.Zone
/-! A single explicit lower threshold for log n depending on δ.
The gain is a fixed multiple of δ cubed. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

def expense (δ : ℝ) := δ / (1000 * ((bank+bank:ℕ):ℝ))
def gain (ε : ℝ) := ε^3 / 10^7

structure Zone (n : ℕ) (δ ε : ℝ) : Prop where
  large : Large n
  positive : 0 < δ
  bound : δ ≤ 1/4
  price : ε = expense δ
  depth : 10^8 ≤ ε^2*log (n:ℝ)

lemma expense_pos (hd : 0 < δ) : 0 < expense δ :=
  div_pos hd (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.add_pos_left bank_pos _)))

lemma eventually_zone (hd : 0 < δ) (hb : δ ≤ 1/4) :
    ∃ N : ℕ, ∀ n ≥ N, Zone n δ (expense δ) := by
  obtain ⟨a,ha⟩ := eventually_large
  refine ⟨max a ⌈exp (10^8/(expense δ)^2)⌉₊,fun n hn => ?_⟩
  obtain ⟨h,g⟩ := max_le_iff.mp hn
  have l := ha n h
  refine ⟨l,hd,hb,rfl,?_⟩
  rw [mul_comm,←div_le_iff₀ (pow_pos (expense_pos hd) 2),Real.le_log_iff_exp_le l.pos]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr g)

namespace Zone
variable (h : Zone n δ ε)
include h

lemma ep : 0 < ε := h.price.symm ▸ expense_pos h.positive

lemma paid : 1000*((bank+bank:ℕ):ℝ)*ε = δ := by
  have p : 0 < ((bank+bank:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left bank_pos _)
  rw [h.price,expense,mul_div_cancel₀ _ (by positivity)]

lemma cheap : 1000*ε ≤ δ := by
  rw [←h.paid]
  have c : 1 ≤ ((bank+bank:ℕ):ℝ) := Nat.one_le_cast.mpr (Nat.add_pos_left bank_pos _)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) c) h.ep.le

lemma small : ε ≤ 1/1000 := by linarith only [h.cheap,h.bound]
lemma one : ε ≤ 1 := by linarith only [h.small]
lemma sq_le : ε^2 ≤ ε := by rw [sq];exact mul_le_of_le_one_right h.ep.le h.one
lemma scale : 10^8 ≤ ε*log (n:ℝ) :=
  h.depth.trans (mul_le_mul_of_nonneg_right h.sq_le h.large.plus.le)

lemma gain_pos : 0 < gain ε := by have := h.ep;unfold gain;positivity

lemma gain_le : gain ε ≤ ε := by
  unfold gain
  have c := (mul_le_mul_of_nonneg_right h.sq_le h.ep.le).trans_eq (sq ε).symm
  linarith only [c,h.sq_le,h.ep]

lemma tiny : (n:ℝ)⁻¹ ≤ ε/4 := by
  rw [inv_le_iff_one_le_mul₀ h.large.pos]
  linarith only [h.scale,mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos h.large.pos) h.ep.le,h.ep]

end Zone
end Babai.Alt.Finish
end

noncomputable section -- Babai.BallRange
/-! Range of log-volumes for a hard ball. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

lemma Far.cap (a : Far S r) (hn : Large n) (hr : 0 ≤ r) :
    volume S r ≤ 76/100*n*log (n:ℝ) := by
  let i := n-n/4
  have k : 4*i ≤ 3*n+4 := by unfold i;omega
  have t : (i:ℝ) ≤ 76/100*n := by
    have u : 4*(i:ℝ) ≤ 3*n+4 := by exact_mod_cast k
    linarith only [u,show 10000 ≤ (n:ℝ) by exact_mod_cast hn.size]
  apply le_trans _ (mul_le_mul_of_nonneg_right t hn.plus.le)
  by_contra! z
  obtain ⟨P,hP⟩ := layer_ready (show i ≤ n by unfold i;omega)
  obtain ⟨w,hw,ne,f⟩ := nontrivial_fixer (Nat.cast_pos.mp hn.pos) hr (layer_mem.mp hP) z
  have p : i ≤ (fixed w).card := (layer_mem.mp hP).ge.trans
    (card_le_card (fun _ h => mem_fixed.mpr (f _ h)))
  have v := a w (ball_mono (by linarith) hw) ne
  have g := fixed_count w
  unfold i at p
  omega

structure Band (n : ℕ) (δ ε E : ℝ) : Prop extends Zone n δ ε where
  lower : (n:ℝ)^δ ≤ E
  upper : E ≤ 76/100*n*log (n:ℝ)

namespace Band
variable (h : Band n δ ε E)
include h

lemma pos : 0 < E := (rpow_pos_of_pos h.large.pos _).trans_le h.lower

lemma square : 100*log (n:ℝ) ≤ (n:ℝ)^(δ/2) := by
  have l := h.large.plus
  have v := h.ep
  have a : (ε*log (n:ℝ))^2 ≤ exp (2*(ε*log (n:ℝ))) := by
    rw [two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (ε*log (n:ℝ))]) 2
  rw [rpow_def_of_pos h.large.pos]
  apply le_trans _ (a.trans (exp_le_exp.mpr ?_))
  · linarith only [mul_le_mul_of_nonneg_right h.depth l.le,l]
  linarith only [mul_le_mul_of_nonneg_right h.cheap l.le,mul_pos v l]

lemma twice : (n:ℝ)^(δ/2)*(n:ℝ)^(δ/2) ≤ E := by
  rw [←rpow_add h.large.pos,add_halves]
  exact h.lower

lemma extra : 100*log (n:ℝ) ≤ ε*E := by
  have e : (100*log (n:ℝ))^2 ≤ E := (pow_le_pow_left₀ (mul_nonneg (by norm_num) h.large.plus.le) h.square 2).trans
    (by rw [sq];exact h.twice)
  linarith only [mul_le_mul_of_nonneg_left e h.ep.le,
    mul_le_mul_of_nonneg_right h.scale h.large.plus.le,h.large.plus]

lemma cap : E ≤ n*log (n:ℝ) := by
  linarith only [h.upper,mul_pos h.large.pos h.large.plus]

lemma shrunk : (1-ε)*E ≥ E/2 :=
  by linarith only [mul_le_mul_of_nonneg_right h.small h.pos.le,h.pos]

end Band
end Babai.Alt.Finish
end

noncomputable section -- Babai.TwoSizes
/-! The two rounded cardinalities t < u, with slack at both ends. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

def cut (n : ℕ) (ε E : ℝ) := ⌊(1-ε)*E/log (n:ℝ)⌋₊

structure Sizes (n t u : ℕ) (ε E : ℝ) : Prop where
  lo : (1-ε)*E-log (n:ℝ) ≤ t*log (n:ℝ)
  hi : t*log (n:ℝ) ≤ (1-ε)*E
  big : (1-ε/2)*E-log (n:ℝ) ≤ u*log (n:ℝ)
  top : u*log (n:ℝ) ≤ (1-ε/2)*E

lemma Band.sizes (h : Band n δ ε E) :
    Sizes n (cut n ε E) (cut n (ε/2) E) ε E := by
  have e (v : ℝ) (a : v ≤ 1) :
      (1-v)*E-log (n:ℝ) ≤ cut n v E*log (n:ℝ) ∧
      cut n v E*log (n:ℝ) ≤ (1-v)*E := by
    have l := h.large.plus
    unfold cut
    constructor
    · linarith only [(div_lt_iff₀ l).mp (Nat.lt_floor_add_one ((1-v)*E/log (n:ℝ)))]
    exact (le_div_iff₀ l).mp (Nat.floor_le
      (div_nonneg (mul_nonneg (sub_nonneg.mpr a) h.pos.le) l.le))
  exact ⟨(e ε h.one).1,(e ε h.one).2,(e _ (by linarith only [h.one])).1,
    (e _ (by linarith only [h.one])).2⟩

namespace Band
variable (h : Band n δ ε E) (a : Sizes n t u ε E)
include h a

lemma top : u*log (n:ℝ) < E := by linarith only [a.top,mul_pos h.ep h.pos]

lemma cut_lower : E/2 ≤ t*log (n:ℝ) := by
  linarith only [a.lo,h.extra,mul_le_mul_of_nonneg_right h.small h.pos.le,h.pos]

lemma cut_big : (n:ℝ)^(δ/2) ≤ t := by
  apply le_of_mul_le_mul_right _ h.large.plus
  apply le_trans _ (h.cut_lower a)
  have z := rpow_pos_of_pos h.large.pos (δ/2)
  linarith only [mul_le_mul_of_nonneg_left h.square z.le,h.twice,mul_pos z h.large.plus]

lemma cut_pos : 0 < t :=
  Nat.cast_pos.mp ((rpow_pos_of_pos h.large.pos _).trans_le (h.cut_big a))

lemma above_cut : t < u := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  apply lt_of_mul_lt_mul_right _ h.large.plus.le
  linarith only [a.hi,a.big,h.extra,h.large.plus]

lemma cap_set : (u:ℝ) ≤ 76/100*n :=
  le_of_mul_le_mul_right ((h.top a).le.trans h.upper) h.large.plus

lemma small_set : u < n := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  linarith only [h.cap_set a,h.large.pos]

lemma ratio : (t:ℝ)/u ≤ 1-ε/4 := by
  have b := h.above_cut a
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < u))]
  apply le_of_mul_le_mul_right _ h.large.plus
  linarith only [a.hi,a.big,h.extra,h.large.plus,mul_le_mul_of_nonneg_left
    (h.top a).le h.ep.le]

lemma space : (n:ℝ)/6 ≤ (n:ℝ)-t-1 ∧ (n:ℝ) ≤ 5*((n:ℝ)-t) := by
  have x : (t:ℝ) < u := Nat.cast_lt.mpr (h.above_cut a)
  constructor <;> linarith only [x,h.cap_set a,show (10000:ℝ) ≤ n by exact_mod_cast h.large.size]

lemma mean : (1-3*ε)*E ≤ t*((1-ε/2)*log (n:ℝ)*(1-ε/2)) := by
  have y : 0 ≤ (t:ℝ)*log (n:ℝ) := mul_nonneg (Nat.cast_nonneg _) h.large.plus.le
  have z := mul_le_mul_of_nonneg_left a.hi h.ep.le
  linarith only [a.lo,h.extra,z,mul_nonneg (sq_nonneg ε) y,
    mul_nonneg (sq_nonneg ε) h.pos.le,h.large.plus]

end Band
end Babai.Alt.Finish
end

noncomputable section -- Babai.ChooseBill
/-! The price of the unordered image and the extra preimages.
A factorial estimate suffices for the former when t is small. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

lemma choose_price (ht : 0 < t) (hn : t ≤ n) :
    log (n.choose t:ℝ) ≤ t*(1+log (n:ℝ)-log (t:ℝ)) := by
  have fp : 0 < (t.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have tp := (Nat.cast_pos (α:=ℝ)).mpr ht
  have np := (Nat.cast_pos (α:=ℝ)).mpr (ht.trans_le hn)
  have b := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos hn) : 0 < (n.choose t:ℝ))
    (Nat.choose_le_pow_div t n)
  have c := Real.log_le_log (div_pos (pow_pos tp t) fp)
    (Real.pow_div_factorial_le_exp _ tp.le t)
  rw [Real.log_div (by positivity) fp.ne',Real.log_pow] at b
  rw [Real.log_div (by positivity) fp.ne',Real.log_pow,log_exp] at c
  linarith only [b,c]

lemma choose_big (hn : t ≤ n) : log (n.choose t:ℝ) ≤ n := by
  have h : (n.choose t:ℝ) ≤ 2^n := by exact_mod_cast Nat.choose_le_two_pow n t
  have b := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos hn)) h
  rw [Real.log_pow] at b
  linarith only [b,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (Nat.cast_nonneg (α:=ℝ) n)]

namespace Band
variable (h : Band n δ ε E) (a : Sizes n t u ε E)
include h a

lemma cut_choose : log (n.choose t:ℝ) ≤ (1-δ/3)*E := by
  have v := (h.above_cut a).trans (h.small_set a)
  have c := Real.log_le_log (rpow_pos_of_pos h.large.pos _) (h.cut_big a)
  rw [Real.log_rpow h.large.pos] at c
  have d : 1+log (n:ℝ)-log (t:ℝ) ≤ (1-δ/3)*log (n:ℝ) := by
    linarith only [h.scale,mul_le_mul_of_nonneg_right h.cheap h.large.plus.le,c]
  apply (choose_price (h.cut_pos a) v.le).trans
  apply (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a.hi.trans (by linarith only [mul_pos h.ep h.pos]))
    (by linarith only [h.bound])

lemma extra_bound (e : extras n t ≠ 0) :
    ((extras n t:ℝ)+1)*log (n:ℝ) ≤ E-(n:ℝ)/5*log (n:ℝ)+2*log (n:ℝ) := by
  have v : 5*(extras n t:ℝ)+(n:ℝ) ≤ 5*(t:ℝ)+5 := by
    exact_mod_cast (show 5*extras n t+n ≤ 5*t+5 by unfold extras at *;omega)
  linarith only [mul_le_mul_of_nonneg_right v h.large.plus.le,a.hi,mul_pos h.ep h.pos]

lemma bill_bound : bill n t ≤ (1-δ/4)*E := by
  unfold bill
  by_cases e : extras n t = 0
  · rw [e,Nat.cast_zero]
    linarith only [h.cut_choose a,h.extra,mul_le_mul_of_nonneg_right h.cheap h.pos.le,
      h.large.plus]
  have q := choose_big ((h.above_cut a).trans (h.small_set a)).le
  linarith only [q,h.extra_bound a e,h.cap,mul_le_mul_of_nonneg_right h.bound h.pos.le,
    mul_le_mul_of_nonneg_left h.large.L h.large.pos.le,
    mul_le_mul_of_nonneg_right (show (10000:ℝ) ≤ n by exact_mod_cast h.large.size)
      h.large.plus.le,h.large.pos,h.large.plus]

lemma margin : bill n t + ((bank+bank:ℕ):ℝ)*((gain ε+6*ε)*E) < E := by
  have d := mul_le_mul_of_nonneg_left h.gain_le (Nat.cast_nonneg (α:=ℝ) (bank+bank))
  linarith only [mul_le_mul_of_nonneg_right d h.pos.le,congrArg (fun v => v*E) h.paid,
    h.bill_bound a,mul_pos h.positive h.pos]

end Band
end Babai.Alt.Finish
end

noncomputable section -- Babai.Votes
/-! The number of independent words and the number of required
shortlist hits. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

def copies (ε : ℝ) := ⌈10000/ε^2⌉₊
def quorum (ε : ℝ) := ⌈8/ε⌉₊
def line (n : ℕ) (ε : ℝ) := (1-ε/2)*log (n:ℝ)

namespace Zone
variable (h : Zone n δ ε)
include h

lemma copies_low : 10000 ≤ (copies ε:ℝ)*ε^2 :=
  (div_le_iff₀ (pow_pos h.ep 2)).mp (Nat.le_ceil _)

lemma copies_high : (copies ε:ℝ)*ε^2 ≤ 10001 := by
  have e : (copies ε:ℝ) < 10000/ε^2+1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [(lt_div_iff₀ (pow_pos h.ep 2)).mp (show (copies ε:ℝ)-1 < 10000/ε^2
    by linarith only [e]),h.one,h.sq_le]

lemma copies_fit : (copies ε:ℝ)+1 ≤ log (n:ℝ)/4 := by
  apply le_of_mul_le_mul_right _ (pow_pos h.ep 2)
  linarith only [h.copies_high,h.depth,h.sq_le,h.one]

lemma quorum_low : 8 ≤ (quorum ε:ℝ)*ε := (div_le_iff₀ h.ep).mp (Nat.le_ceil _)

lemma quorum_high : (quorum ε:ℝ)*ε ≤ 9 := by
  have e : (quorum ε:ℝ) < 8/ε+1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num) h.ep.le)
  linarith only [(lt_div_iff₀ h.ep).mp (show (quorum ε:ℝ)-1 < 8/ε
    by linarith only [e]),h.one]

lemma votes : 1000+2*(quorum ε:ℝ) ≤ ((copies ε:ℝ)+1)*(ε/2-(n:ℝ)⁻¹) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show ε/4 ≤ ε/2-(n:ℝ)⁻¹ by linarith only [h.tiny]) (by positivity))
  apply le_of_mul_le_mul_right _ h.ep
  linarith only [h.copies_low,h.quorum_high,h.one,sq_nonneg ε]

lemma line_pos : 0 ≤ line n ε :=
  mul_nonneg (by linarith only [h.one]) h.large.plus.le

lemma wrong : 6*exp (line n ε)/n+(n:ℝ)⁻¹ ≤ exp (-(ε*log (n:ℝ)/4)) := by
  have np := h.large.pos
  have b := Real.one_le_exp_iff.mpr h.line_pos
  rw [←one_div,←add_div,div_le_iff₀ np]
  have v : 7 ≤ exp (ε*log (n:ℝ)/4) :=
    le_trans (by linarith only [h.scale]) (add_one_le_exp _)
  have q : exp (-(ε*log (n:ℝ)/4)) * (n:ℝ) = exp (ε*log (n:ℝ)/4)*exp (line n ε) := by
    conv_lhs => rhs;rw [←exp_log np]
    rw [←exp_add,←exp_add,line]
    congr 1
    ring
  rw [q]
  linarith only [b,mul_le_mul_of_nonneg_right v (exp_pos (line n ε)).le]

lemma outvoted :
    (n:ℝ)*(2^(copies ε+1)*(6*exp (line n ε)/n+(n:ℝ)⁻¹)^quorum ε) ≤ 1/100 := by
  have np := h.large.pos
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h.wrong (quorum ε)) (by positivity :
      (0:ℝ) ≤ 2^(copies ε+1))) np.le)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul np.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp,Nat.cast_add,Nat.cast_one,
    one_div,Real.log_inv]
  have u : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h.large.L,h.copies_fit,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100),
    mul_le_mul_of_nonneg_left u (show 0 ≤ (copies ε:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right h.quorum_low h.large.plus.le]

end Zone
end Babai.Alt.Finish
end

noncomputable section -- Babai.TrialPower
/-! A cubic degree suffices in the two nested comparisons. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

def degree (n : ℕ) := ⌈log (n:ℝ)^3⌉₊
def saving (n : ℕ) := 4*trials n+11

lemma trials_le (h : Large n) : (trials n:ℝ) ≤ 2*log (n:ℝ) := by
  rw [trials,Nat.cast_add,two_mul]
  exact add_le_add (depth_le h.L) (depth_le h.L)

lemma cubic (h : Large n) : degree n + saving n + 5 ≤ start n := by
  have l := h.plus
  have d : (degree n:ℝ) < log (n:ℝ)^3 + 1 := Nat.ceil_lt_add_one (by positivity)
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil (log (n:ℝ)^4))
  unfold saving
  push_cast
  have b := le_self_pow₀ (by linarith only [h.L] : 1 ≤ log (n:ℝ)) (by decide : 3 ≠ (0:ℕ))
  linarith only [d,depth_le h.L,b,h.L,mul_le_mul_of_nonneg_right h.L
    (show 0 ≤ log (n:ℝ)^3 by positivity)]

lemma cubic_pos (h : Large n) : 1 ≤ degree n :=
  Nat.one_le_cast (α:=ℝ) |>.mp ((one_le_pow₀ (n:=3)
    (by linarith only [h.L] : 1 ≤ log (n:ℝ))).trans (Nat.le_ceil _))

lemma Zone.power (h : Zone n δ ε) (a : (t:ℝ)/u ≤ 1-ε/4) :
    ((t:ℝ)/u)^degree n ≤ ((n:ℝ)^(2*(saving n+5)))⁻¹ := by
  have d : (t:ℝ)/u ≤ exp (-(ε/4)) :=
    a.trans (by linarith only [add_one_le_exp (-(ε/4))])
  apply le_trans (pow_le_pow_left₀ (by positivity) d _)
  rw [← Real.exp_nat_mul,← Real.log_le_log_iff (by positivity)
    (inv_pos.mpr (pow_pos h.large.pos _)),Real.log_exp,Real.log_inv,Real.log_pow,saving]
  push_cast
  have q : log (n:ℝ)^3 ≤ (degree n:ℝ) := Nat.le_ceil _
  linarith only [mul_le_mul_of_nonneg_right q h.ep.le,
    mul_le_mul_of_nonneg_right h.scale (sq_nonneg (log (n:ℝ))),
    mul_le_mul_of_nonneg_right (depth_le h.large.L) h.large.plus.le,
    mul_le_mul_of_nonneg_right h.large.L h.large.plus.le,h.large.plus]

lemma trial_budget (hn : Large n) (a : r ≤ 2*((n:ℝ)^saving n)⁻¹) :
    (n:ℝ)^2*r ≤ 1/2*(n:ℝ)⁻¹ ∧
    (n:ℝ)^(3*trials n+2)*r ≤ 1/4*tolerance n (trials n) := by
  have np := hn.pos
  have v : 8 ≤ (n:ℝ) := by linarith only [hn.one,show (10000:ℝ) ≤ n by exact_mod_cast hn.size]
  constructor
  · apply (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
    have u := pow_le_pow_right₀ hn.one.le (by unfold saving;omega : 4 ≤ saving n)
    field_simp
    linarith only [u,mul_le_mul_of_nonneg_right v (show 0 ≤ (n:ℝ)^3 by positivity),
      show 0 ≤ (n:ℝ)^3 by positivity]
  apply (mul_le_mul_of_nonneg_left a (show 0 ≤ (n:ℝ)^(3*trials n+2) by positivity)).trans
  rw [tolerance,show saving n = (3*trials n+2)+(trials n+8)+1 by unfold saving;omega,
    pow_succ _ ((3*trials n+2)+(trials n+8)),pow_add _ (3*trials n+2)]
  field_simp
  linarith only [v]

end Babai.Alt.Finish
end

noncomputable section -- Babai.PayTerminal
/-! All numerical requirements for the terminal increase. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

namespace Band
variable (h : Band n δ ε E) (a : Sizes n t u ε E)
include h a

lemma cost : (copies ε:ℝ)*((1+gain ε)*E) + u*log (n:ℝ)+2*log (n:ℝ) ≤
    ((copies ε:ℝ)+1)*E := by
  have e : (copies ε:ℝ)*gain ε ≤ ε/10 := by
    unfold gain
    linarith only [mul_le_mul_of_nonneg_right h.copies_high h.ep.le,h.ep]
  linarith only [h.extra,mul_le_mul_of_nonneg_right e h.pos.le,a.top,h.large.plus]

lemma control : Control n (start n) t u (degree n) (copies ε) (quorum ε)
    ε (ε/2) (line n ε) (gain ε) E := by
  have g := cubic h.large
  have v := h.large.size
  have b := Nest.rate_bound (k:=start n) (m:=saving n) (by omega)
    (by omega) (h.power (h.ratio a))
  obtain ⟨c,z⟩ := trial_budget h.large b
  unfold saving at g
  exact ⟨⟨by omega,h.large.room le_rfl,h.cut_pos a,h.above_cut a,h.small_set a,
    cubic_pos h.large⟩,by omega,by omega,h.line_pos,c,(h.space a).1,h.votes,h.outvoted,
    h.cost a,h.pos,h.ep,h.mean a,z,(h.space a).2,h.top a,h.margin a⟩

end Band

theorem increase (h : Zone n δ ε) (hr : 0 ≤ r) (far : Far S r)
    (lev : Level S r (start n)) (lower : (n:ℝ)^δ ≤ volume S r) :
    (1+gain ε)*volume S r < volume S (9*r) := by
  have b : Band n δ ε (volume S r) := ⟨h,lower,far.cap h.large hr⟩
  obtain ⟨q,a⟩ := Blocks.size_of_large h.large
  exact terminal_gain (b.control b.sizes) a hr far lev

end Babai.Alt.Finish
end

noncomputable section -- Babai.VolumeExit
open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths
attribute [local irreducible] bank
variable {W : Fin b → A n} {X : Tuples n 1}

def exponent (ε : ℝ) := 33 + Radius.cost (1+gain ε) 9

lemma not_far (hn : Large n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (a : ¬Far S r) : diam S ≤ (n:ℝ)^33*r := by
  unfold Far at a
  push Not at a
  obtain ⟨w,hw,ne,sz⟩ := a
  apply (small_support hn.size gen (by linarith) hw ne sz).trans
  have b : 4 ≤ (n:ℝ) := by linarith only [show (10000:ℝ) ≤ n by exact_mod_cast hn.size]
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ (n:ℝ)^32*r by positivity)]

theorem terminal (h : Zone n δ ε) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (lev : Level S r (start n)) (lower : (n:ℝ)^δ ≤ volume S r) :
    diam S ≤ (n:ℝ)^exponent ε*r := by
  rw [exponent,Real.rpow_add h.large.pos]
  have u : (n:ℝ)^(33:ℝ) = (n:ℝ)^33 := by norm_num
  rw [u]
  refine Radius.polynomial (good:=fun x => r ≤ x) (P:=volume S) (r:=id) (by norm_num)
    (by linarith only [h.gain_pos]) (by positivity) h.large.pos
    (by linarith only [h.large.L]) (fun x hx => zero_le_one.trans (hr.trans hx))
    ?_ r le_rfl ((one_le_rpow h.large.one.le h.positive.le).trans lower)
  intro x hx
  by_cases far : Far S x
  · have xp : 0 ≤ x := zero_le_one.trans (hr.trans hx)
    have b := increase h xp far (lev.radius hx) (lower.trans (grow_mono S hx))
    refine Or.inr ⟨?_,9*x,hx.trans (by linarith),le_rfl,b.le⟩
    have k : 1 ≤ (n:ℝ) := h.large.one.le
    linarith only [far.cap h.large xp,mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos h.large.pos) h.large.pos.le,h.large.pos,
      pow_le_pow_right₀ k (by decide : 2 ≤ 3),sq_nonneg (n:ℝ)]
  exact Or.inl (not_far h.large gen (hr.trans hx) far)

end Babai.Alt.Finish

namespace Babai.Alt
open Finish

theorem volume_exit (δ : ℝ) (hd : 0 < δ) (hb : δ ≤ 1/4) :
    ∃ n₀, VolumeExit δ (Finish.exponent (expense δ)) n₀ := by
  obtain ⟨N,h⟩ := eventually_zone hd hb
  exact ⟨N,fun n hn _ hs _ => terminal (h n hn) hs⟩

theorem fixed_exit : ∃ b n₀, FixedExit b n₀ := by
  obtain ⟨n₀,v⟩ := volume_exit (1/1000) (by norm_num) (by norm_num)
  exact ⟨_,fixed_of_volume v⟩

end Babai.Alt
end
