import Reduction.Records

noncomputable section -- Babai.PhaseChange
/-! A next orbit and sufficiently many labels at which to pin the prefix. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

lemma Base.phase (u : Base S s q B F g x) (t : Size n q) (hs : 0 ≤ s) :
    Phase S ((n:ℝ)^13*s) q (orb (gen B) x) F := by
  obtain ⟨μ,k⟩ := double_kernel t u.trans u.dense
  refine ⟨u.dense,_,μ,g,k,subball_short (by have := t.large.size;omega) hs u.short,
    fun _ m _ hx => u.fixed.gen (subball_mem m) hx,?_,?_,?_,u.active,u.bound⟩
  · exact ball_mono (le_mul_of_one_le_left hs (one_le_pow₀ t.large.one.le)) (u.short u.member)
  · exact fun _ e => mem_fixed.mpr (u.fixed _ u.member _ e)
  exact fun _ e => stays (Subgroup.subset_closure u.member) e

lemma start_phase (t : Size n q) (level : Level S r (start n)) (hr : r ≤ R)
    (hg : g ∈ ball S R) (lo : q^970 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    Phase S R q univ ∅ := by
  obtain ⟨h,μ,a⟩ := level
  refine ⟨?_,_,μ,g,t.exact_kernel a h (by have := t.large.start_low;omega),ball_mono hr,
    fun _ _ _ e => False.elim (notMem_empty _ e),hg,empty_subset _,fun _ _ => mem_univ _,
    ?_,hi⟩
  · unfold DenseSet
    rw [card_univ,Fintype.card_fin]
    have p := t.pos
    linarith only [mul_pos (inv_pos.mpr (pow_pos p 6)) t.large.pos]
  rw [univ_inter]
  exact (pow_le_pow_right₀ t.one (by decide)).trans lo

lemma pin_in (D : Finset (Fin n)) (h : b ≤ D.card) :
    ∃ X : Tuples n b, labels X ⊆ D := by
  have c : b ≤ Fintype.card (↥D) := by rwa [Fintype.card_coe]
  let z : Fin b ↪ ↥D := (Fin.castLEEmb c).trans (Fintype.equivFin ↥D).symm.toEmbedding
  refine ⟨inLabels b D z,?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact (z i).property

theorem prepare (t : Size n q) (orig : Phase S r q W F) (p : 0 ≤ r) (h : r ≤ R)
    (f : q^730 ≤ (F.card:ℝ)) (a : Phase S R q D P) (sub : P ⊆ F)
    (e : Reserve q F D k) (bq : (b:ℝ) ≤ q) (mk : m < k) :
    ∃ (D' : Finset (Fin n)) (X : Tuples n b), labels X ⊆ D ∧
      P ∪ labels X ⊆ F ∧ Phase S (7*R) q D' (P ∪ labels X) ∧ Reserve q F D' m := by
  obtain ⟨_,B,μ,g,u,hb,z,w,i,j,l,c⟩ := a
  have gain := u.enough t (inter_subset_right (s₁:=F)) (inter_subset_left (s₂:=fixed g))
    (e.many t f) l (by decide : 14 ≤ 680) (by decide)
  have loss := few_lost t u orig.1 j c f
  obtain ⟨v,hv,y,mv⟩ := μ.avoid_two gain loss (by norm_num)
  have big := not_not.mp y
  obtain ⟨X,hX⟩ := pin_in _ (Nat.cast_le (α:=ℝ) |>.mp
    ((bq.trans (le_self_pow₀ t.one (by decide))).trans big))
  have rx := p.trans h
  let Y := back v g
  have yr : Y ∈ ball S (3*R) := by
    rw [show 3*R = R+2*R by ring];exact back_length rx rx (hb hv) w
  have sf : labels X ⊆ F := fun _ hx => (mem_inter.mp (mem_intersect.mp (hX hx)).1).1
  have zf : P ∪ labels X ⊆ F := union_subset sub sf
  refine ⟨Many.back W Y.val,X,fun _ hx => (mem_inter.mp (mem_intersect.mp (hX hx)).1).2,
    zf,?_,e.next mk (not_not.mp mv)⟩
  rw [show 7*R = R+2*(3*R) by ring]
  apply orig.shift h p yr (by positivity)
  intro x hx
  have fixedY : x ∈ fixed Y := by
    rw [back_fixed]
    rcases mem_union.mp hx with a|b
    · rw [z _ hv _ a];exact i a
    exact (mem_inter.mp (mem_intersect.mp (hX b)).2).2
  rw [Many.back_mem,mem_fixed.mp fixedY]
  exact zf hx

end Babai.Alt.Blocks
end

noncomputable section -- Babai.BranchLaw
/-! Conditioning on a nonempty event and then choosing a separate law
in every resulting branch, using finite sums only. -/

open Real Finset
namespace Babai.Law
open Classical
variable {T U : Type*} {B : Finset T} {D : Finset U} (μ : Law B) {P : T → Prop}
    [DecidablePred P] {a b : ℝ}

def givenEvent (h : 0 < μ.prob P) : Law (B.filter P) where
  mean :=
    { toFun := fun f => (μ.prob P)⁻¹ * μ.mean (fun x => bit (P x)*f x)
      map_add' := by intro f g; simp only [Pi.add_apply,mul_add,μ.mean_add]
      map_smul' := by
        intro c f
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ c,μ.scale] }
  cap f c e := by
    change (μ.prob P)⁻¹ * μ.mean (fun x => bit (P x)*f x) ≤ c
    rw [inv_mul_le_iff₀ h,mul_comm (μ.prob P),prob,←μ.scale]
    apply μ.mono
    intro x hx
    by_cases a : P x
    · simpa [a] using e x (mem_filter.mpr ⟨hx,a⟩)
    simp [a]

lemma cond_prob (h : 0 < μ.prob P) (Q : T → Prop) :
    (μ.givenEvent h).prob Q = (μ.prob P)⁻¹ * μ.prob (fun x => P x ∧ Q x) := by
  unfold prob
  simp only [bit_and]
  rfl

lemma cond_cap (h : 0 < μ.prob P) {Q : T → Prop}
    (e : μ.prob (fun x => P x ∧ Q x) ≤ μ.prob P*a) :
    (μ.givenEvent h).prob Q ≤ a := by rw [cond_prob,inv_mul_le_iff₀ h];exact e

lemma cond_double (h : 0 < μ.prob P) (p : 1/2 ≤ μ.prob P) (Q : T → Prop) :
    (μ.givenEvent h).prob Q ≤ 2*μ.prob Q := by
  refine μ.cond_cap h ((μ.prob_mono (fun _ _ h => h.2)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right p (μ.prob_nonneg Q)]

def bind (f : T → Law D) : Law D where
  mean :=
    { toFun := fun g => μ.mean (fun x => (f x).mean g)
      map_add' := by intro g h;simp only [map_add,μ.mean_add]
      map_smul' := by intro c g;simp only [map_smul,RingHom.id_apply,smul_eq_mul,μ.scale] }
  cap g c h := μ.cap _ _ fun x _ => (f x).cap _ c h

lemma bind_prob (f : T → Law D) (p : U → Prop) :
    (μ.bind f).prob p = μ.mean (fun x => (f x).prob p) := rfl

include μ in
lemma choose_branch {Y : Type*} {R : T → Y → Prop} (e : ∀ x ∈ B, ∃ y, R x y) :
    ∃ f : T → Y, ∀ x ∈ B, R x (f x) := by
  obtain ⟨z,hz⟩ := μ.nonempty
  choose f a using e
  refine ⟨fun x => if h : x ∈ B then f x h else f z hz,fun x hx => ?_⟩
  simpa [hx] using a x hx

end Babai.Law
end

noncomputable section -- Babai.RouteOne
/-! One prescribed letter, with a simultaneous bound for any extra input. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {X Y : Tuples n k} {I J Z : Tuples n b} {T T' : Tuples n m}

def target (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) (X Y : Tuples n k) :=
  (ball S r).filter fun g => P ⊆ fixed g ∧ g • X = Y

lemma target_mem : g ∈ target S r P X Y ↔ g ∈ ball S r ∧ P ⊆ fixed g ∧ g • X = Y :=
  mem_filter

def price (q : ℝ) (k : ℕ) (W : Finset (Fin n)) := 10*(k:ℝ)^4*((q^6)⁻¹ + W.card/n)

def Spare (μ : Law B) (D : Finset (Fin n)) (q : ℝ) (X : Tuples n k) : Prop :=
  ∀ x ∈ D, (∀ i, x ≠ X i) → ∀ W : Finset (Fin n),
    μ.prob (fun v => v.val x ∈ W) ≤ price q k W

def Routes (S : Finset (A n)) (R q : ℝ) (D P : Finset (Fin n)) (k : ℕ) :=
  ∀ X Y : Tuples n k, inside X D → inside Y D →
    ∃ μ : Law (target S ((k:ℝ)^8*R) P X Y), Spare μ D q X

lemma Kernel.trim (u : Kernel μ D q) (t : Size n q) (hx : x ∈ D) (hy : y ∈ D) :
    0 < μ.prob (fun g => g.val x = y) ∧
    ∀ z ∈ D, z ≠ x → ∀ W : Finset (Fin n),
      μ.prob (fun g => g.val x = y ∧ g.val z ∈ W) ≤ μ.prob (fun g => g.val x = y)*price q 1 W := by
  have p := t.pos
  have np := t.large.pos
  have dp : 0 < (D.card:ℝ) := by linarith [u.large]
  have l : 1/2 / (D.card:ℝ) ≤ μ.prob (fun g => g.val x = y) :=
    le_trans (div_le_div_of_nonneg_right (by linarith only [t.tiny (by decide : 0 < 14)]) dp.le)
      (u.lower _ hx _ hy)
  refine ⟨lt_of_lt_of_le (by positivity) l,fun z hz ne W => ?_⟩
  refine (μ.union_bound W (fun a g => g.val x = y ∧ g.val z = a)
    (fun g _ d => ⟨_,d.2,d.1,rfl⟩) (fun _ _ => u.pair x hx z hz ne.symm y _)).trans ?_
  have e : (1+(q^14)⁻¹)/(D.card:ℝ)^2 ≤ 2/(D.card:ℝ)^2 :=
    div_le_div_of_nonneg_right (by linarith only [t.small 14]) (by positivity)
  have d : 8*(W.card/(n:ℝ)) ≤ price q 1 W := by
    rw [price,Nat.cast_one,one_pow]
    linarith only [show 0 ≤ W.card/(n:ℝ) by positivity,show 0 ≤ (q^6)⁻¹ by positivity]
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans (le_trans ?_
    (mul_le_mul l d (by positivity) (μ.prob_nonneg _)))
  field_simp
  linarith only [mul_le_mul_of_nonneg_left u.large (Nat.cast_nonneg (α:=ℝ) W.card)]

lemma route_one (t : Size n q) (a : Phase S R q D P) : Routes S R q D P 1 := by
  obtain ⟨_,B,μ,_,u,hb,f,_⟩ := a
  intro X Y hx hy
  obtain ⟨p,c⟩ := u.trim t (hx 0) (hy 0)
  have sub : B.filter (fun v => v.val (X 0) = Y 0) ⊆ target S ((1:ℕ)^8*R) P X Y := by
    intro v hv
    obtain ⟨b,e⟩ := mem_filter.mp hv
    refine target_mem.mpr ⟨by simpa using hb b,fun z hz => mem_fixed.mpr (f _ b _ hz),
      Function.Embedding.ext fun i => ?_⟩
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact e
  refine ⟨(μ.givenEvent p).enlarge sub,?_⟩
  intro z hz ne W
  exact μ.cond_cap p (c z hz (ne 0) W)

end Babai.Alt.Blocks
end

noncomputable section -- Babai.SafeTail
/-! A prefix match conditioned on every remaining entry reaching
the new active orbit. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {X Y : Tuples n k} {I J Z : Tuples n b} {T T' : Tuples n m}

lemma split_tuple {A : Tuples n (b+m)} (e : cut b m A = (I,T)) (a : inside A D) :
    inside I D ∧ inside T D ∧ Apart I T ∧
    ∀ x, (∀ i, x ≠ A i) → (∀ i, x ≠ I i) ∧ (∀ i, x ≠ T i) := by
  obtain ⟨rfl,rfl⟩ := (Prod.mk.injEq _ _ _ _).mp
    (show ((cut b m A).1,(cut b m A).2) = (I,T) from e)
  refine ⟨fun i => a (Fin.castAdd m i),fun i => a (Fin.natAdd b i),
    fun i j => A.injective.ne ?_,fun _ f =>
      ⟨fun i => f (Fin.castAdd m i),fun i => f (Fin.natAdd b i)⟩⟩
  intro g
  have h : (i:ℕ) = b+j := congrArg Fin.val g
  omega

lemma price_lost (t : Size n q) (d : DenseSet D q) (b : ℕ) :
    price q b Dᶜ ≤ 20*(b:ℝ)^4*(q^6)⁻¹ := by
  have a := (div_le_iff₀ t.large.pos).mpr d.lost
  unfold price
  linarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (b:ℝ)^4)]

lemma price_total (t : Size n q) (d : DenseSet D q) (l : (b:ℝ) ≤ q) (h : (m:ℝ) ≤ q) :
    m*price q b Dᶜ ≤ 1/2 := by
  have p := t.pos
  have a := (mul_le_mul_of_nonneg_left (price_lost t d b) (Nat.cast_nonneg (α:=ℝ) m)).trans
    (show m*(20*(b:ℝ)^4*(q^6)⁻¹) ≤ q*(20*q^4*(q^6)⁻¹) by gcongr)
  apply a.trans
  field_simp
  linarith only [t.big]

def safe (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) (I Z : Tuples n b)
    (T : Tuples n m) (W : Finset (Fin n)) :=
  (target S r P I Z).filter (fun v => inside (v • T) W)

lemma safe_mem : v ∈ safe S r P I Z T W ↔ v ∈ target S r P I Z ∧ inside (v • T) W :=
  mem_filter

lemma Spare.tails (h : Spare μ D q I) (t : Size n q) (d : DenseSet W q)
    (l : (b:ℝ) ≤ q) (m' : (m:ℝ) ≤ q) (a : inside T D) (e : Apart I T) :
    1/2 ≤ μ.prob (fun v => inside (v • T) W) := by
  have u : μ.prob (fun v => ¬inside (v • T) W) ≤ 1/2 := by
    refine le_trans ?_ (price_total t d l m')
    have z := μ.union_bound (P:=fun v => ¬inside (v • T) W)
      univ (fun i v => v.val (T i) ∈ Wᶜ) (fun v _ h => by
        unfold inside at h
        push Not at h
        obtain ⟨i,hi⟩ := h
        exact ⟨i,mem_univ _,mem_compl.mpr hi⟩)
      (fun i _ => h _ (a i) (fun j => (e j i).symm) Wᶜ)
    rwa [card_univ,Fintype.card_fin] at z
  rw [μ.complement] at u
  linarith

lemma Routes.safe_tail (h : Routes S R q D P b) (t : Size n q) (d : DenseSet W q)
    (l : (b:ℝ) ≤ q) (m' : (m:ℝ) ≤ q)
    (a : inside I D) (c : inside Z D) (f : inside T D) (e : Apart I T) :
    ∃ μ : Law (safe S ((b:ℝ)^8*R) P I Z T W),
      ∀ x ∈ D, (∀ i, x ≠ I i) → μ.prob (fun v => v.val x ∉ W) ≤ 2*price q b Wᶜ := by
  obtain ⟨μ,w⟩ := h I Z a c
  have p := w.tails t d l m' f e
  have u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) p
  refine ⟨μ.givenEvent u,fun x hx off => ?_⟩
  apply (μ.cond_double u p _).trans
  exact mul_le_mul_of_nonneg_left ((μ.prob_mono fun _ _ h => mem_compl.mpr h).trans
    (w _ hx off Wᶜ)) (by norm_num)

end Babai.Alt.Blocks
end

noncomputable section -- Babai.GlueWords
/-! Combining prefix and suffix transport and paying for the three words. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {X Y : Tuples n k} {I J Z : Tuples n b} {T T' : Tuples n m}

variable {X₀ Y₀ : Tuples n (b+m)} {u : A n}

def glue (u w h : A n) := w⁻¹ * h * u

lemma target_glue (e : cut b m X₀ = (I,T)) (f : cut b m Y₀ = (J,T'))
    (hu : u ∈ target S r P I Z) (hw : w ∈ target S r P J Z)
    (hh : h ∈ target S s (P ∪ labels Z) (u • T) (w • T')) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    glue u w h ∈ target S (r+s+r) P X₀ Y₀ := by
  obtain ⟨a,c,d⟩ := target_mem.mp hu
  obtain ⟨a',c',d'⟩ := target_mem.mp hw
  obtain ⟨j,k,l⟩ := target_mem.mp hh
  refine target_mem.mpr ⟨mem_ball_mul (add_nonneg hr hs) hr
    (mem_ball_mul hr hs (mem_ball_inv a') j) a,?_,?_⟩
  · intro x hx
    rw [mem_fixed]
    change w.val.symm (h.val (u.val x)) = x
    rw [mem_fixed.mp (c hx),mem_fixed.mp (k (mem_union_left _ hx)),Equiv.symm_apply_eq,
      mem_fixed.mp (c' hx)]
  have hz : h • Z = Z :=
    Function.Embedding.ext fun _ => mem_fixed.mp (k (mem_union_right _ labels_mem))
  apply cut_inj b m
  rw [cut_action,e,f,glue,Prod.smul_mk,Prod.mk.injEq]
  constructor
  · change w⁻¹ • h • u • I = J
    rw [d,hz]
    exact inv_smul_eq_iff.mpr d'.symm
  change w⁻¹ • h • u • T = T'
  exact inv_smul_eq_iff.mpr l

lemma glue_length (hr : 0 ≤ R) (bk : 3*b ≤ 2*k) (mk : 3*m ≤ 2*k) :
    (b:ℝ)^8*R+(m:ℝ)^8*(7*R)+(b:ℝ)^8*R ≤ (k:ℝ)^8*R := by
  have a : 3*(b:ℝ) ≤ 2*k := by exact_mod_cast bk
  have c : 3*(m:ℝ) ≤ 2*k := by exact_mod_cast mk
  have d := pow_le_pow_left₀ (by positivity) a 8
  have e := pow_le_pow_left₀ (by positivity) c 8
  linarith only [mul_le_mul_of_nonneg_right d hr,mul_le_mul_of_nonneg_right e hr,
    mul_nonneg (show 0 ≤ (k:ℝ)^8 by positivity) hr]

lemma glue_price (t : Size n q) (d : DenseSet D q) (bk : 3*b ≤ 2*k) (mk : 3*m ≤ 2*k)
    (W : Finset (Fin n)) :
    2*price q b Dᶜ + price q m W ≤ price q k W := by
  have a : 3*(b:ℝ) ≤ 2*k := by exact_mod_cast bk
  have c : 3*(m:ℝ) ≤ 2*k := by exact_mod_cast mk
  have e : 4*(b:ℝ)^4 + (m:ℝ)^4 ≤ (k:ℝ)^4 := by
    linarith only [pow_le_pow_left₀ (by positivity) a 4,pow_le_pow_left₀ (by positivity) c 4,
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 4]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (price_lost t d b)
    (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  have p := t.pos
  unfold price
  linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (q^6)⁻¹),
    mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ W.card/(n:ℝ)),
    show 0 ≤ (b:ℝ)^4*(W.card/n) by positivity]

end Babai.Alt.Blocks
end

noncomputable section -- Babai.TailBranch
/-! For fixed choices of the two prefix words, choose the law for
routing the tails. Only the first prefix word is random in the outer law. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {X Y : Tuples n k} {I J Z : Tuples n b} {T T' : Tuples n m}

variable {X₀ Y₀ : Tuples n (b+m)} {u : A n}

lemma prob_glue (sp : Spare μ Q q (u • T)) (w : A n) (hx : ∀ i, x ≠ T i)
    (W : Finset (Fin n)) :
    μ.prob (fun h => (glue u w h).val x ∈ W) ≤ bit (u.val x ∉ Q) + price q m W := by
  by_cases h : u.val x ∈ Q
  · have f := sp _ h (fun i => u.val.injective.ne (hx i)) (Many.back W w.val.symm)
    simp only [Many.back_mem,price,Many.back_card] at f
    rw [bit_no (not_not.mpr h),zero_add]
    exact f
  rw [bit_yes h]
  apply (μ.prob_le_one _).trans
  unfold price
  exact le_add_of_nonneg_right (by positivity)

lemma tail_branch (e : cut b m X₀ = (I,T)) (f : cut b m Y₀ = (J,T'))
    (hu : u ∈ safe S ((b:ℝ)^8*R) P I Z T Q) (hw : w ∈ safe S ((b:ℝ)^8*R) P J Z T' Q)
    (hr : 0 ≤ R) (bk : 3*b ≤ 2*(b+m)) (mk : 3*m ≤ 2*(b+m))
    (l : Routes S (7*R) q Q (P ∪ labels Z) m) :
    ∃ ν : Law (target S (((b+m:ℕ):ℝ)^8*R) P X₀ Y₀),
      ∀ x, (∀ i, x ≠ T i) → ∀ W : Finset (Fin n),
        ν.prob (fun g => g.val x ∈ W) ≤ bit (u.val x ∉ Q) + price q m W := by
  obtain ⟨a,b⟩ := safe_mem.mp hu
  obtain ⟨c,d⟩ := safe_mem.mp hw
  obtain ⟨μ,sp⟩ := l _ _ b d
  refine ⟨μ.push (glue u w) ?_,fun x hx W => prob_glue sp w hx W⟩
  intro h hh
  obtain ⟨z,y⟩ := target_mem.mp (target_glue e f a c hh (by positivity) (by positivity))
  exact target_mem.mpr ⟨ball_mono (glue_length hr bk mk) z,y⟩

lemma routes_join (t : Size n q) (hr : 0 ≤ R) (d : DenseSet Q q)
    (bk : 3*b ≤ 2*(b+m)) (mk : 3*m ≤ 2*(b+m)) (kq : ((b+m:ℕ):ℝ) ≤ q)
    (l : Routes S R q D P b) (l' : Routes S (7*R) q Q (P ∪ labels Z) m)
    (z : labels Z ⊆ D) :
    Routes S R q D P (b+m) := by
  intro X Y hx hy
  obtain ⟨I,T,e⟩ : ∃ X' T, cut b m X = (X',T) := ⟨_,_,rfl⟩
  obtain ⟨J,T',f⟩ : ∃ X' T, cut b m Y = (X',T) := ⟨_,_,rfl⟩
  obtain ⟨a,c,p,off⟩ := split_tuple e hx
  obtain ⟨a',c',p',_⟩ := split_tuple f hy
  have bq := le_trans (Nat.cast_le (α:=ℝ) |>.mpr (by omega : b ≤ b+m)) kq
  have mq := le_trans (Nat.cast_le (α:=ℝ) |>.mpr (by omega : m ≤ b+m)) kq
  have zd : inside Z D := fun _ => z labels_mem
  obtain ⟨μ,u⟩ := l.safe_tail t d bq mq a zd c p
  obtain ⟨ν,_⟩ := l.safe_tail t d bq mq a' zd c' p'
  obtain ⟨w,hw⟩ := ν.nonempty
  obtain ⟨v,hv⟩ := μ.choose_branch (fun _ hu => tail_branch e f hu hw hr bk mk l')
  refine ⟨μ.bind v,?_⟩
  intro x hxd h W
  obtain ⟨i,j⟩ := off x h
  rw [Law.bind_prob]
  apply le_trans (μ.mono (fun y hy => hv y hy x j W))
  rw [μ.mean_add,μ.const]
  exact (add_le_add (u x hxd i) le_rfl).trans (glue_price t d bk mk W)

end Babai.Alt.Blocks
end

noncomputable section -- Babai.Routing
/-! Balanced recursion on the number of entries. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {X Y : Tuples n k} {I J Z : Tuples n b} {T T' : Tuples n m}

theorem routing (t : Size n q) (orig : Phase S r q W F) (p : 0 ≤ r)
    (f : q^730 ≤ (F.card:ℝ)) (h : r ≤ R) (a : Phase S R q D P) (sub : P ⊆ F)
    (e : Reserve q F D k) (hk : 1 ≤ k) (kq : (k:ℝ) ≤ q) :
    Routes S R q D P k := by
  induction k using Nat.strong_induction_on generalizing R D P with
  | h k ih =>
    by_cases one : k = 1
    · subst k;exact route_one t a
    obtain ⟨b,m,rfl,bl,ml,bk,mk⟩ : ∃ b m : ℕ, k = b+m ∧ 1 ≤ b ∧ 1 ≤ m ∧
        3*b ≤ 2*(b+m) ∧ 3*m ≤ 2*(b+m) := ⟨k/2,k-k/2,by omega,by omega,by omega,by omega,by omega⟩
    have bv : b < b+m := by omega
    have mv : m < b+m := by omega
    have bq := (Nat.cast_le.mpr bv.le).trans kq
    have mq := (Nat.cast_le.mpr mv.le).trans kq
    obtain ⟨Q,Z,z,s,d,x⟩ := prepare t orig p h f a sub e bq mv
    exact routes_join t (p.trans h) d.1 bk mk kq
      (ih b bv h a sub (e.mono bv.le) bl bq) (ih m mv (by linarith) d s x ml mq) z

lemma Routes.volume (a : Routes S R q univ ∅ k) (hn : k+8 ≤ n) :
    2*(k:ℝ) ≤ volume S ((k:ℝ)^8*R) := by
  let x : Tuples n k := Fin.castLEEmb (by omega)
  have h : univ ⊆ reachable S x ((k:ℝ)^8*R) := by
    intro y _
    obtain ⟨μ,_⟩ := a x y (fun _ => mem_univ _) (fun _ => mem_univ _)
    obtain ⟨g,hg⟩ := μ.nonempty
    obtain ⟨w,_,d⟩ := target_mem.mp hg
    exact mem_reachable.mpr ⟨g,w,d⟩
  have u := (card_le_card h).trans (show (reachable S x ((k:ℝ)^8*R)).card ≤
    (ball S ((k:ℝ)^8*R)).card from @card_image_le _ _ _ _ (fun _ _ => Classical.propDecidable _))
  rw [card_univ,tuple_card] at u
  have b : ((3:ℝ)^2)^k ≤ (ball S ((k:ℝ)^8*R)).card := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 3^2 ≤ n+1-k) k).trans
      ((Nat.pow_sub_le_descFactorial n k).trans u)
  have v := log_le_log (by positivity) b
  rw [log_pow,log_pow,Nat.cast_ofNat] at v
  apply le_trans _ v
  linarith only [mul_le_mul_of_nonneg_left log_three (Nat.cast_nonneg (α:=ℝ) k)]

lemma Size.floor (t : Size n q) :
    1 ≤ ⌊q⌋₊ ∧ ⌊q⌋₊+8 ≤ n ∧ (⌊q⌋₊:ℝ) ≤ q ∧ (n:ℝ)^(1/1000:ℝ) ≤ 2*⌊q⌋₊ := by
  have a := Nat.floor_le t.pos.le
  have b := Nat.lt_floor_add_one q
  have h : 1 ≤ (⌊q⌋₊:ℝ) := by linarith only [b,t.big]
  have u : (⌊q⌋₊:ℝ)+8 ≤ n := by
    linarith only [a,t.total,t.step (by decide : 1 < 1000),t.big]
  refine ⟨by exact_mod_cast h,by exact_mod_cast u,a,?_⟩
  rw [←t.total,←rpow_natCast_mul t.pos.le]
  norm_num
  linarith only [b,h]

end Babai.Alt.Blocks
end

noncomputable section -- Babai.FixedVolume
/-! From a short word with many fixed letters and a starting law
to polynomial volume, at a polynomial increase in radius. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

lemma scale_bounds (t : Size n q) (hr : 0 ≤ r) (h : k ≤ n) :
    let R := (n:ℝ)^13 * ((n:ℝ)^8*r+4*r)
    (n:ℝ)^8*r ≤ R ∧ r ≤ R ∧ (k:ℝ)^8*R ≤ (n:ℝ)^30*r := by
  have a := t.large.one.le
  have b : r ≤ (n:ℝ)^8*r := le_mul_of_one_le_left hr (one_le_pow₀ a)
  have c : (n:ℝ)^8*r ≤ (n:ℝ)^13 * ((n:ℝ)^8*r+4*r) :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ a))
  refine ⟨c,b.trans c,?_⟩
  have d : (n:ℝ)^8*r+4*r ≤ (n:ℝ)^9*r := by
    linarith only [b,mul_le_mul_of_nonneg_right (by linarith [t.card] : 5 ≤ (n:ℝ))
      (by positivity : 0 ≤ (n:ℝ)^8*r)]
  exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 8)
    (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (n:ℝ)^13)) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem from_middle (t : Size n q) (hr : 0 ≤ r) (level : Level S r (start n))
    (hg : g ∈ ball S ((n:ℝ)^8*r))
    (lo : q^970 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^30*r) := by
  obtain ⟨B,F,h,x,d⟩ := double_data t hr (by positivity) level hg lo hi
  have a := d.phase t (by positivity)
  obtain ⟨one,k,small,big⟩ := t.floor
  obtain ⟨p,u,l⟩ := scale_bounds t hr (by omega : ⌊q⌋₊ ≤ n)
  have c := start_phase t level u (ball_mono p hg) lo hi
  have e := routing t a (by positivity) d.many le_rfl c (empty_subset _)
    (reserve_full t small) one small
  exact big.trans ((e.volume k).trans (volume_le (ball_mono l)))

end Babai.Alt.Blocks

open Real Vtlean.NonVN
namespace Babai.Alt
open Blocks
variable {n : ℕ} {S : Finset (A n)} {r : ℝ}

theorem fixed_volume (t : Large n) (hS : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (level : Level S r (start n)) (bad : ¬Separated S r) :
    diam S ≤ (n:ℝ)^40*r ∨ (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^30*r) := by
  obtain ⟨q,size⟩ := size_of_large t
  rcases middle_fixed size hS hr level bad with d|⟨g,hg,lo,hi⟩
  · exact Or.inl d
  exact Or.inr (from_middle size (by linarith) level hg lo hi)

end Babai.Alt
end

noncomputable section -- Babai.Resample
/-! Exchanging one training coordinate with a new independent label. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
variable {D : Finset X} {m : ℕ}

def trade (i : Fin m) (t : (G × (Fin m → X)) × X) :=
  ((t.1.1,Function.update t.1.2 i t.2),t.1.2 i)

lemma trade_twice (i : Fin m) : Function.Involutive (trade (G:=G) (X:=X) i) := by
  intro t
  simp [trade]

lemma trade_mem (i : Fin m) {t : (G × (Fin m → X)) × X}
    (ht : t ∈ (B ×ˢ pool D m) ×ˢ D) : trade i t ∈ (B ×ˢ pool D m) ×ˢ D := by
  obtain ⟨h,hd⟩ := mem_product.mp ht
  obtain ⟨hb,hp⟩ := mem_product.mp h
  refine mem_product.mpr ⟨mem_product.mpr ⟨hb,pool_mem.mpr ?_⟩,pool_mem.mp hp i⟩
  intro j
  by_cases hj : j = i
  · subst j;simpa [trade] using hd
  simpa [trade,hj] using pool_mem.mp hp j

lemma fresh (hb : B.Nonempty) (hd : D.Nonempty) (i : Fin m)
    (f : G × (Fin m → X) → ℝ) :
    (uniform (hb.product (pool_ready hd m))).mean (fun t =>
      (uniform hd).mean fun x => f (t.1,Function.update t.2 i x)) =
        (uniform (hb.product (pool_ready hd m))).mean f := by
  have a := reindex_uniform ((hb.product (pool_ready hd m)).product hd)
    (trade i) (fun _ => trade_mem i) (trade_twice i).injective.injOn
    (fun t => f t.1)
  simp only [uniform_pair (hb.product (pool_ready hd m)) hd] at a
  simp only [trade,const] at a
  exact a

end Law
end Babai
end

noncomputable section -- Babai.Masks
/-! One permutation at initialization controls all subsequent radii.
This is the fixed-threshold form of the common family proposition. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {m N t q K : ℕ} {R : ℝ}

namespace Family
variable (f : Family w N m)
include f

lemma few_short (hN : n^(2*10^11) ≤ N) (sc : Scales n m t q)
    (ht : 2 ≤ t) (tn : t ≤ n) (lt : log (n:ℝ)/100 ≤ log (t:ℝ))
    (uq : (q:ℝ) ≤ 2*log (n:ℝ)) : 100*(shortCycles w t).card ≤ n := by
  have b := f.short_count ht tn (by norm_num : 0 < 10^11) hN
  have p : 0 < log (t:ℝ) := Real.log_pos (by exact_mod_cast ht)
  have hi : (t:ℝ)*m ≤ 101*(q:ℝ)*n := by exact_mod_cast sc.above
  have lo : (10000:ℝ)*m ≤ n := by exact_mod_cast sc.rare
  have ql : (q:ℝ) ≤ 200*log (t:ℝ) := by linarith
  have bound : (4800*(t:ℝ) / log (t:ℝ))*m ≤ 100000000*n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    linarith only [hi,mul_le_mul_of_nonneg_right ql (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p.le]
  rw [add_mul] at b
  push_cast at b
  exact_mod_cast (show (100:ℝ)*(shortCycles w t).card ≤ n by
    linarith only [lo,b,bound,Nat.cast_nonneg (α:=ℝ) n])

set_option exponentiation.threshold 1000000 in
lemma masked (hN : n^(2*10^11) ≤ N) (hn : 0 < n) (hL : 10^8 ≤ log (n:ℝ))
    (hr : 0 ≤ r) (hB : ShortPowers S r w N) (h : Level S r (start n))
    (sep : Separated S (14*r)) : ThinCentralizer S w r := by
  obtain ⟨a,ha,ha',he⟩ := f.witness
  have mm := (sep _ (ball_mono (by linarith : r ≤ 14*r) (hB a ha ha'))
    (f.nontriv a ha ha')).le
  rw [he] at mm
  obtain ⟨t,q,sc,ht,tn,hq,lt,uq⟩ := mask_scales hn hL f.root_le mm
  obtain ⟨μ,hm⟩ := h.sample sc hq
  have small := f.few_short hN sc ht tn lt uq
  have cap : n^1000000 ≤ N :=
    by
      apply le_trans _ hN
      exact Nat.pow_le_pow_right hn (by decide : 1000000 ≤ 2*10^11)
  exact f.thin hB hr (sep.isolated hn hL) cap small hm (Finset.Subset.refl _)

end Family

structure Common (S : Finset (A n)) (R : ℝ) (K : ℕ) (w : A n) (m : ℕ) : Prop where
  family : Family w (n^K) m
  powers : ShortPowers S R w (n^K)
  root : √(n:ℝ) ≤ (m:ℝ)
  images : ∀ r ≥ R, Separated S (36*r) → ∀ {t : ℕ} (T : Fin t → Fin n)
    {d : ℕ}, 0 < d → d ≤ n →
    ((listImages S (2*r) T (colour w d)).card:ℝ) ≤ 2 * exp (2*(volume S (36*r) - volume S r))
  increment : ∀ r ≥ R, Separated S (36*r) → ∀ {k : ℕ}, 1 ≤ k →
    (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) → Level S r k →
    volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r)

/-- The exponent K may be fixed once at 10^12, independently of all other data. -/
theorem common_powers (hK : 10^12 ≤ K) (hn : 0 < n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ R) (h : Level S R (start n)) :
    ∃ w m, Common S ((n:ℝ)^(K+10)*R) K w m := by
  have hk : 1 ≤ K := by omega
  have large : 10^8 ≤ log (n:ℝ) := by
    have k' : (10:ℝ)^12 ≤ K := by exact_mod_cast hK
    linarith
  have cap : n^(2*10^11) ≤ n^K := Nat.pow_le_pow_right hn (by omega)
  have init : R ≤ (n:ℝ)^(K+10)*R :=
    le_mul_of_one_le_left hr (one_le_pow₀ (Nat.one_le_cast.mpr hn))
  obtain ⟨w,m,f,pow⟩ := choose_family hk hn hL hr h
  refine ⟨w,m,f,pow,f.root_le,?_,?_⟩
  · intro r hs sep t T d hd hd'
    have r0 := hr.trans (init.trans hs)
    have ht := f.masked cap hn large (by positivity : 0 ≤ 2*r)
      (pow.mono (by linarith)) (h.radius (by linarith)) (sep.mono (by linarith))
    exact f.images (pow.mono hs) r0 ((sep.mono (by linarith)).isolated hn large) ht T hd hd'
  intro r hs sep k hk' small lev
  have r0 := hr.trans (init.trans hs)
  have ht := f.masked cap hn large r0 (pow.mono hs) (h.radius (init.trans hs))
    (sep.mono (by linarith))
  exact f.increment (pow.mono hs) r0 ((sep.mono (by linarith)).isolated hn large)
    ht (by linarith) hk' small lev

end Babai.Alt
end

noncomputable section -- Babai.Gates
open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {R : ℝ} {p : Parameters} {K m : ℕ}

/-- Local data retained for the level jump. -/
structure Rich (S : Finset (A n)) (r : ℝ) (K : ℕ) (w : A n) (m : ℕ) : Prop where
  family : Family w (n^K) m
  powers : ShortPowers S r w (n^K)
  root : √(n:ℝ) ≤ (m:ℝ)
  separated : Separated S (36*r)
  images : ∀ {t : ℕ} (T : Fin t → Fin n) {d : ℕ}, 0 < d → d ≤ n →
    ((listImages S (2*r) T (colour w d)).card:ℝ) ≤ 2 * exp (2*(volume S (36*r) - volume S r))

lemma Common.rich (c : Common S R K w m) (hr : R ≤ r) (sep : Separated S (36*r)) :
    Rich S r K w m :=
  ⟨c.family,c.powers.mono hr,c.root,sep,fun T => c.images r hr sep T⟩

/-- The hypotheses that are still needed after the initial law is available. -/
structure Gates (p : Parameters) (S : Finset (A n)) (R : ℝ) (K : ℕ) : Prop where
  large : 3 ≤ n
  scale : 8*((K:ℝ)+10) ≤ log (n:ℝ)
  rounding : 2 ≤ p.ζ * start n
  base : 1 ≤ R
  initial : Level S R (start n)
  terminal : ∀ r ≥ R, Level S r (start n) → (n:ℝ)^p.δ ≤ volume S r →
    diam S ≤ (n:ℝ)^p.finish * r
  fixed : ∀ r ≥ R, (n:ℝ)^p.finish * r < diam S → Separated S (36*r)
  promote : ∀ r ≥ R, ∀ k ≥ start n, Level S r k → (k:ℝ) < (n:ℝ)^p.δ →
    ∀ w m, Rich S r K w m → p.C*k*log (n:ℝ) ≤ volume S r →
    volume S (36*r) - volume S r ≤ p.c*volume S r →
    Level S (p.C*r) (p.nextLevel k)

theorem Gates.window (g : Gates p S R K) (hK : 10^12 ≤ K) :
    Window p S ((n:ℝ)^(K+10)*R) := by
  have hn : 1 ≤ n := by linarith [g.large]
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hR := zero_le_one.trans g.base
  have hle : R ≤ (n:ℝ)^(K+10)*R := le_mul_of_one_le_left hR (one_le_pow₀ hn')
  obtain ⟨w,m,c⟩ := common_powers hK hn g.scale hR g.initial
  refine ⟨g.large,g.rounding,g.base.trans hle,g.initial.radius hle,
    fun r hr => g.terminal r (hle.trans hr),?_,?_⟩
  · intro r hr k hk hl small hard
    have pos : 1 ≤ start n := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro z
      have hz := g.rounding
      rw [z,Nat.cast_zero,mul_zero] at hz
      norm_num at hz
    exact c.increment r hr (g.fixed r (hle.trans hr) hard) (pos.trans hk)
      (small.le.trans (rpow_le_rpow_of_exponent_le hn' p.d1)) hl
  intro r hr k hk hl small hard
  exact g.promote r (hle.trans hr) k hk hl small w m
    (c.rich hr (g.fixed r (hle.trans hr) hard))

end Babai.Alt
end
