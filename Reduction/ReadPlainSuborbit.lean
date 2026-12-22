import Reduction.ReadPlain
import Reduction.Extraction

/-! Section 5, Lemma 5.8, including (5.7), and the restart estimate.
We work with the given permutations on the whole set. An invariant subset
of size at most half serves as the smaller orbit in the pruning argument.
When this subset is small, one further choice saves one tenth of log f.
Otherwise it becomes the next live set. -/
open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Reading.Plain.Suborbit
open Boot (compress bulk labels labels_mem mem_labels log_multiply log_product log_desc)

variable {n k b : ℕ} {Y Z B S : Finset (Perms n)} {F O T P Q U : Finset (Fin n)}
    {β Δ r s A₀ : ℝ} {a g v : Perms n}

/- Restriction counts for arbitrary permutations, with fibres indexed by
the actual images of the chosen letters. -/
def key (T : Finset (Fin n)) (v : Perms n) : T → Fin n := fun x => v x
def rank (T : Finset (Fin n)) (Y : Finset (Perms n)) := (Y.image (key T)).card

lemma key_eq : key T g = key T v ↔ ∀ x ∈ T, g x = v x :=
  ⟨fun h _ hx => congrFun h ⟨_,hx⟩,fun h => funext fun x => h _ x.2⟩

lemma rank_pos (T : Finset (Fin n)) (h : Y.Nonempty) : 0 < rank T Y :=
  card_pos.mpr (h.image _)

lemma rank_bound (h : ∀ v ∈ Y, ∀ x ∈ T, v x ∈ F) : rank T Y ≤ F.card^T.card := by
  let Z := (univ : Finset (T → F)).image (fun f x => (f x).val)
  have hZ : Y.image (key T) ⊆ Z := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨(fun x => ⟨v x,h v hv _ x.2⟩),mem_univ _,rfl⟩
  refine (card_le_card hZ).trans (card_image_le.trans ?_)
  simp

lemma rank_mono (h : T ⊆ U) : rank T Y ≤ rank U Y :=
  compress (fun _ _ _ _ e => key_eq.mpr (fun _ hx => key_eq.mp e _ (h hx)))

lemma rank_union (T U : Finset (Fin n)) (Y : Finset (Perms n)) :
    rank (T ∪ U) Y ≤ rank T Y * rank U Y := by
  let f (v : Perms n) := (key T v,key U v)
  have sub : Y.image f ⊆ (Y.image (key T)) ×ˢ (Y.image (key U)) := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem _ hv,mem_image_of_mem _ hv⟩
  refine (compress (a:=f) ?_).trans ((card_le_card sub).trans_eq (card_product _ _))
  intro v _ w _ e
  refine key_eq.mpr fun x hx => ?_
  rcases mem_union.mp hx with a|a
  · exact key_eq.mp (congrArg Prod.fst e : key T v = key T w) x a
  exact key_eq.mp (congrArg Prod.snd e : key U v = key U w) x a

lemma rank_bulk (T : Finset (Fin n)) (h : Y.Nonempty) :
    ∃ V ⊆ Y, V.Nonempty ∧ (∀ g ∈ V, ∀ v ∈ V, ∀ x ∈ T, g x = v x) ∧
      Y.card ≤ V.card * rank T Y := by
  obtain ⟨V,s,a,b,c⟩ := bulk h (key T)
  exact ⟨V,s,a,fun g hg v hv => key_eq.mp (b g hg v hv),c⟩

lemma common_mul (hr : 0 ≤ r) (hs : 0 ≤ s) (l : Level S r k) (ht : 1 ≤ T.card)
    (hk : T.card ≤ k) (sub : Y ⊆ ball S s) (yn : Y.Nonempty)
    (he : ∀ g ∈ Y, ∀ v ∈ Y, ∀ x ∈ T, g x = v x) :
    Y.card * n.descFactorial T.card ≤ (ball S (r+s)).card := by
  obtain ⟨g,hg⟩ := yn
  let X : Tuples n T.card := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have common (v : Perms n) (hv : v ∈ Y) : v • X = g • X :=
    Function.Embedding.ext fun i => he v hv g hg _ (T.equivFin.symm i).property
  choose f hf ef using (l.restrict hk).transport ht (g • X)
  let P := Y ×ˢ (univ : Finset (Tuples n T.card))
  let F (p : Perms n × Tuples n T.card) := f p.2 * p.1
  have rem (p) (hp : p ∈ P) : F p • X = p.2 := by
    unfold F
    exact (mul_smul (f p.2) p.1 X).trans ((congrArg (fun z => f p.2 • z)
      (common _ (mem_product.mp hp).1)).trans (ef _))
  rw [←tuple_card,←card_univ,←card_product]
  apply card_le_card_of_injOn F
  · intro p hp
    exact mem_ball_mul hr hs (hf _) (sub (mem_product.mp hp).1)
  intro p hp q hq e
  have c := (rem p hp).symm.trans ((congrArg (fun v : Perms n => v • X) e).trans (rem q hq))
  refine Prod.ext (mul_left_cancel (a:=f q.2) ?_) c
  unfold F at e
  rwa [c] at e

lemma rank_mul (hr : 0 ≤ r) (hs : 0 ≤ s) (l : Level S r k) (ht : 1 ≤ T.card)
    (hk : T.card ≤ k) (sub : Y ⊆ ball S s) (yn : Y.Nonempty) :
    Y.card * n.descFactorial T.card ≤ (ball S (r+s)).card * rank T Y := by
  obtain ⟨V,p,a,b,c⟩ := rank_bulk T yn
  calc
    _ ≤ V.card * rank T Y * n.descFactorial T.card := Nat.mul_le_mul_right _ c
    _ = V.card * n.descFactorial T.card * rank T Y := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (common_mul hr hs l ht hk (p.trans sub) a b)

lemma commuters_ne (S : Finset (Perms n)) (r : ℝ) (g : Perms n) : (commuters S r g).Nonempty :=
  ⟨1,mem_commuters.mpr ⟨one_ball _ _,by simp⟩⟩

def Same (Z : Finset (Perms n)) (T : Finset (Fin n)) :=
  ∀ g ∈ Z, ∀ v ∈ Z, ∀ x ∈ T, g x = v x
def Stable (Z : Finset (Perms n)) (O : Finset (Fin n)) :=
  ∀ g ∈ Z, ∀ v ∈ Z, ∀ x ∈ O, ∃ y ∈ O, g x = v y

lemma Stable.rank_le (h : Stable Z O) (ne : Z.Nonempty) (s : T ⊆ O) :
    rank T Z ≤ O.card^T.card := by
  obtain ⟨v,hv⟩ := ne
  apply (rank_bound (F:=O.image v) ?_).trans (Nat.pow_le_pow_left card_image_le _)
  intro g hg x hx
  obtain ⟨y,hy,eq⟩ := h g hg v hv x (s hx)
  exact mem_image.mpr ⟨_,hy,eq.symm⟩

lemma Stable.sdiff (h : Stable Z O) (sub : B ⊆ Z) (fix : Same B T) : Stable B (O \ T) := by
  intro g hg v hv x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy,e⟩ := h g (sub hg) v (sub hv) x a
  refine ⟨y,mem_sdiff.mpr ⟨hy,fun c => b ?_⟩,e⟩
  exact (g.injective (e.trans (fix v hv g hg y c))) ▸ c

lemma Same.take (h : Same Z T) (sub : B ⊆ Z) : Same B T :=
  fun _ ha _ hb => h _ (sub ha) _ (sub hb)

lemma Same.union (h : Same Z T) (a : Same Z U) : Same Z (T ∪ U) :=
  fun g hg v hv x hx => (mem_union.mp hx).elim (h g hg v hv x) (a g hg v hv x)

lemma Same.one (h : Same Z T) (ne : Z.Nonempty) : rank T Z ≤ 1 := by
  obtain ⟨v,hv⟩ := ne
  apply (card_le_card (t:={key T v}) ?_).trans_eq (card_singleton _)
  intro x hx
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
  exact mem_singleton.mpr (key_eq.mpr (h g hg v hv))

structure Place (Y : Finset (Perms n)) (F : Finset (Fin n)) (k : ℕ)
    (Z : Finset (Perms n)) (T O : Finset (Fin n)) : Prop where
  sub : Z ⊆ Y
  ne : Z.Nonempty
  pins : T ⊆ F
  live : O ⊆ F
  sep : Disjoint T O
  cheap : 3*T.card ≤ k
  room : k ≤ O.card
  same : Same Z T
  stays : Stable Z O

lemma name_change (d : Stable Z O) (hg : g ∈ Z) (hv : v ∈ Z) :
    ∃ a : Equiv.Perm (Fin O.card), ∀ i, g (labels O i) = v (labels O (a i)) := by
  have h (i) : ∃ j, g (labels O i) = v (labels O j) := by
    obtain ⟨x,hx,e⟩ := d g hg v hv _ (labels_mem i)
    obtain ⟨j,rfl⟩ := mem_labels hx
    exact ⟨j,e⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i j e
    apply (labels O).injective
    apply g.injective
    rw [hf,hf,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),hf⟩

structure Input (Y : Finset (Perms n)) (F : Finset (Fin n)) (k b : ℕ) (β Δ : ℝ) : Prop where
  ne : Y.Nonempty
  maps : ∀ v ∈ Y, ∀ x ∈ F, v x ∈ F
  kp : 1 ≤ k
  bp : 1 ≤ b
  spare : 12*b ≤ k
  cost : 100*(b:ℝ)*β ≤ 1
  depth : 20*(b:ℝ)*log (F.card:ℝ) ≤ k
  fp : 0 < log (F.card:ℝ)
  room : 2*(k:ℝ) ≤ exp (9/10*log (F.card:ℝ))
  many : (1-β/2)*k*log (F.card:ℝ) ≤ log (Y.card:ℝ)
  loss : Δ ≤ β/2*k*log (F.card:ℝ)
  fibres : ∀ Z ⊆ Y, Z.Nonempty → ∀ T : Finset (Fin n), T.card = k →
    log (Z.card:ℝ) ≤ Δ + log (rank T Z:ℝ)

/-- In addition to the chosen letters and the live set, remember a count
u of cheap choices. Each halving costs fewer than b pins. -/
structure Step (Y : Finset (Perms n)) (F : Finset (Fin n)) (k b : ℕ)
    (Z : Finset (Perms n)) (T O : Finset (Fin n)) : Prop extends Place Y F k Z T O where
  liveSize : exp (9/10*log (F.card:ℝ)) ≤ (O.card:ℝ) + T.card
  paid : ∃ u : ℝ, 0 ≤ u ∧
    log (Y.card:ℝ) + u*log (F.card:ℝ)/10 ≤ log (Z.card:ℝ) + T.card*log (F.card:ℝ) ∧
    (T.card:ℝ) ≤ b*(u + 2*(log (F.card:ℝ)-log (O.card:ℝ)))

namespace Step
variable (h : Input Y F k b β Δ) (d : Step Y F k b Z T O)
include h d

lemma pin_bound : 4*T.card ≤ k := by
  obtain ⟨D,sub,c⟩ := exists_subset_card_eq ((Nat.sub_le k T.card).trans d.room)
  have a : Disjoint T D := d.sep.mono_right sub
  have tk := d.cheap
  have cc : (T ∪ D).card = k := by rw [card_union_of_disjoint a,c]; omega
  have low := h.fibres Z d.sub d.ne _ cc
  have upper : rank (T ∪ D) Z ≤ F.card^D.card := by
    have r : rank D Z ≤ F.card^D.card :=
      rank_bound (fun v hv _ hx => h.maps _ (d.sub hv) _ (d.live (sub hx)))
    exact (rank_union _ _ _).trans ((Nat.mul_le_mul (d.same.one d.ne) r).trans_eq (one_mul _))
  have l := Real.log_le_log (Nat.cast_pos.mpr (rank_pos _ d.ne)) (Nat.cast_le.mpr upper)
  rw [Nat.cast_pow,log_pow,c,Nat.cast_sub (by omega : T.card ≤ k)] at l
  obtain ⟨u,_,pu,tu⟩ := d.paid
  have bound : u ≤ 10*β*k := by
    apply le_of_mul_le_mul_right _ h.fp
    linarith only [l,low,pu,h.many,h.loss]
  have om : 0 ≤ log (O.card:ℝ) := log_nonneg (Nat.one_le_cast.mpr (h.kp.trans d.room))
  have bp := Nat.cast_nonneg (α:=ℝ) b
  have t : 4*(T.card:ℝ) ≤ k := by
    linarith only [tu, mul_le_mul_of_nonneg_left bound bp, mul_nonneg bp om,
      mul_le_mul_of_nonneg_right h.cost (Nat.cast_nonneg (α:=ℝ) k), h.depth,
      Nat.cast_nonneg (α:=ℝ) k]
  exact_mod_cast t

lemma output_size : 7/10*k*log (F.card:ℝ) ≤ log (rank O Z:ℝ) := by
  obtain ⟨D,sub,c⟩ := exists_subset_card_eq d.room
  have e := h.fibres Z d.sub d.ne D c
  have r := log_le_log (Nat.cast_pos.mpr (rank_pos D d.ne))
    (Nat.cast_le.mpr (rank_mono (Y:=Z) sub))
  obtain ⟨u,ub',paid,ub⟩ := d.paid
  have sm : 4*(T.card:ℝ) ≤ k := by exact_mod_cast pin_bound h d
  have βsmall : β ≤ 1/100 := by
    by_cases eβ : 0 ≤ β
    · have bp : 1 ≤ (b:ℝ) := Nat.one_le_cast.mpr h.bp
      linarith only [h.cost,mul_le_mul_of_nonneg_right bp eβ]
    linarith
  have kp := Nat.cast_nonneg (α:=ℝ) k
  linarith only [paid,e,r,h.many,h.loss,mul_le_mul_of_nonneg_right sm h.fp.le,
    mul_nonneg ub' h.fp.le,mul_le_mul_of_nonneg_right βsmall (mul_nonneg kp h.fp.le),
    mul_nonneg kp h.fp.le]

def Cross (Z : Finset (Perms n)) (O : Finset (Fin n)) (b : ℕ) : Prop :=
  ∀ P ⊆ O, P.card < b → ∀ Q ⊆ O \ P, Q.Nonempty → 2*Q.card ≤ O.card →
    ∃ g ∈ Z, ∃ v ∈ Z, key P g = key P v ∧ ∃ x ∈ Q, ∀ y ∈ Q, g x ≠ v y

lemma advance (notcross : ¬ Cross Z O b) :
    ∃ V T' O', Step Y F k b V T' O' ∧ O'.card < O.card := by
  unfold Cross at notcross
  push Not at notcross
  obtain ⟨P,ps,pc,Q,live,qn,half,off⟩ := notcross
  obtain ⟨V,vb,vn,vs,vc⟩ := rank_bulk P d.ne
  have fix : Same V P := vs
  have st : Stable V Q := by
    intro g hg v hv x hx
    exact off g (vb hg) v (vb hv) (key_eq.mpr (vs g hg v hv)) x hx
  have c := rank_bound (F:=F) (T:=P) (Y:=Z)
    (fun _ hv _ hx => h.maps _ (d.sub hv) _ (d.live (ps hx)))
  have base := log_multiply (Finset.card_pos.mpr d.ne) (vc.trans (Nat.mul_le_mul_left _ c))
  rw [Nat.cast_pow,log_pow] at base
  have tk := pin_bound h d
  have spare := h.spare
  have tp := d.sep.mono_right ps
  have count : (T ∪ P).card = T.card + P.card := card_union_of_disjoint tp
  have pin := union_subset d.pins (ps.trans d.live)
  have same := (d.same.take vb).union fix
  have qp : 0 < (Q.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr qn)
  have pℝ : (P.card:ℝ)+1 ≤ b := by exact_mod_cast (show P.card + 1 ≤ b from pc)
  have nn := Nat.cast_nonneg (α:=ℝ) b
  obtain ⟨u,up,paid,ub⟩ := d.paid
  by_cases small : log (Q.card:ℝ) ≤ 9/10*log (F.card:ℝ)
  · -- One extra pin saves one tenth of log f.
    obtain ⟨x,hx⟩ := qn
    obtain ⟨xo,xp⟩ := mem_sdiff.mp (live hx)
    obtain ⟨W,wv,wn,ws,wc⟩ := rank_bulk {x} vn
    have cap := st.rank_le (T:={x}) vn (singleton_subset_iff.mpr hx)
    rw [card_singleton,pow_one] at cap
    have fee := log_multiply (Finset.card_pos.mpr vn) (wc.trans (Nat.mul_le_mul_left _ cap))
    let D := insert x P
    have dc : D.card = P.card+1 := card_insert_of_notMem xp
    have ds : D ⊆ O := insert_subset_iff.mpr ⟨xo,ps⟩
    have sameD : Same W D := by
      rw [show D = {x} ∪ P by simp [D]]
      exact Same.union ws (fix.take wv)
    have sep := d.sep.mono_right ds
    have countD : (T ∪ D).card = T.card + D.card := card_union_of_disjoint sep
    have rem : (O \ D).card + D.card = O.card := by
      rw [card_sdiff_of_subset ds]; exact Nat.sub_add_cancel (card_le_card ds)
    have rem' : ((O \ D).card:ℝ) + D.card = O.card := by exact_mod_cast rem
    have big : exp (9/10*log (F.card:ℝ)) ≤ ((O \ D).card:ℝ) + (T ∪ D).card := by
      rw [countD,Nat.cast_add]
      linarith only [d.liveSize,rem']
    have room : k ≤ (O \ D).card := by
      have m : ((T ∪ D).card:ℝ) ≤ k := by
        exact_mod_cast (by omega : (T ∪ D).card ≤ k)
      apply (Nat.cast_le (α:=ℝ)).mp
      linarith only [big,h.room,m]
    have eq := log_le_log (Nat.cast_pos.mpr (h.kp.trans room))
      (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (sdiff_subset : O \ D ⊆ O)))
    refine ⟨W,T ∪ D,O \ D,⟨⟨(wv.trans vb).trans d.sub,wn,union_subset d.pins (ds.trans d.live),
      sdiff_subset.trans d.live,?_,by omega,room,(d.same.take (wv.trans vb)).union sameD,
      d.stays.sdiff (wv.trans vb) sameD⟩,big,u+1,by linarith,?_,?_⟩,by omega⟩
    · refine disjoint_left.mpr fun i hi hi' => ?_
      obtain ⟨a,b'⟩ := mem_sdiff.mp hi'
      exact (mem_union.mp hi).elim (fun e => disjoint_left.mp d.sep e a) b'
    · rw [countD,dc]
      push_cast
      linarith only [paid,base,fee,small]
    · rw [countD,dc]
      push_cast
      linarith only [ub,pℝ,mul_le_mul_of_nonneg_left eq nn]
  · -- No extra pin is needed for an actual halving.
    have big : exp (9/10*log (F.card:ℝ)) ≤ (Q.card:ℝ) := by
      exact (exp_le_exp.mpr (le_of_not_ge small)).trans_eq (exp_log qp)
    have room : k ≤ Q.card := by
      apply (Nat.cast_le (α:=ℝ)).mp
      linarith only [h.room,big,Nat.cast_nonneg (α:=ℝ) k]
    have halve := Real.log_le_log (show 0 < 2*(Q.card:ℝ) by positivity)
      (show 2*(Q.card:ℝ) ≤ O.card by exact_mod_cast half)
    rw [log_mul (by norm_num) qp.ne'] at halve
    have drop : 1/2 + log (Q.card:ℝ) ≤ log (O.card:ℝ) := by
      linarith only [half_le_log_two,halve]
    have cq := card_pos.mpr qn
    refine ⟨V,T ∪ P,Q,⟨⟨vb.trans d.sub,vn,pin,live.trans (sdiff_subset.trans d.live),?_,
      by omega,room,same,st⟩,big.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),
      u,up,?_,?_⟩,by omega⟩
    · refine disjoint_left.mpr fun x hx hq => ?_
      obtain ⟨a,b'⟩ := mem_sdiff.mp (live hq)
      exact (mem_union.mp hx).elim (fun e => disjoint_left.mp d.sep e a) b'
    · rw [count,Nat.cast_add]
      linarith only [base,paid]
    · rw [count,Nat.cast_add]
      linarith only [ub,pℝ,mul_le_mul_of_nonneg_left drop nn]

end Step

theorem prune (h : Input Y F k b β Δ) :
    ∃ Z T O, Step Y F k b Z T O ∧ Step.Cross Z O b := by
  have st : Stable Y F := by
    intro g hg v hv x hx
    have e : F.image v = F := eq_of_subset_of_card_le
      (image_subset_iff.mpr (h.maps v hv)) (card_image_of_injective _ v.injective).ge
    have m := h.maps g hg x hx
    obtain ⟨y,hy,w⟩ := mem_image.mp (show g x ∈ F.image v by rwa [e])
    exact ⟨_,hy,w.symm⟩
  have f0 : 0 < F.card := by
    by_contra! u
    have := h.fp
    simp [Nat.eq_zero_of_le_zero u] at this
  have big : exp (9/10*log (F.card:ℝ)) ≤ (F.card:ℝ) :=
    (exp_le_exp.mpr (show 9/10*log (F.card:ℝ) ≤ log (F.card:ℝ) by
      linarith only [h.fp])).trans_eq (exp_log (Nat.cast_pos.mpr f0))
  have fit : k ≤ F.card := (Nat.cast_le (α:=ℝ)).mp (by
    linarith only [h.room,big,Nat.cast_nonneg (α:=ℝ) k])
  have start : Step Y F k b Y ∅ F := by
    refine ⟨⟨Subset.rfl,h.ne,empty_subset _,Subset.rfl,by simp,by simp,fit,
      by simp [Same],st⟩,by simpa using big,0,le_rfl,by simp,by simp⟩
  let U := (univ : Finset (Finset (Fin n))).filter (fun O => ∃ Z T, Step Y F k b Z T O)
  have un : U.Nonempty := ⟨F,mem_filter.mpr ⟨mem_univ _,Y,∅,start⟩⟩
  obtain ⟨O,ho,minimal⟩ := exists_min_image U Finset.card un
  obtain ⟨Z,T,d⟩ := (mem_filter.mp ho).2
  refine ⟨Z,T,O,d,?_⟩
  by_contra bad
  obtain ⟨V,T',O',d',lt⟩ := Step.advance h d bad
  exact lt.not_ge (minimal O' (mem_filter.mpr ⟨mem_univ _,V,T',d'⟩))

/-- Restrictions of all quotients, without discarding odd permutations. -/
def induced (Z : Finset (Perms n)) (O : Finset (Fin n)) : Finset (Equiv.Perm (Fin O.card)) :=
  univ.filter fun p => ∃ g ∈ Z, ∃ v ∈ Z, ∀ i, g (labels O i) = v (labels O (p i))

lemma induced_mem {p : Equiv.Perm (Fin O.card)} :
    p ∈ induced Z O ↔ ∃ g ∈ Z, ∃ v ∈ Z, ∀ i, g (labels O i) = v (labels O (p i)) :=
  by simp only [induced,mem_filter,mem_univ,true_and]

lemma induced_count (st : Stable Z O) (ne : Z.Nonempty) :
    rank O Z ≤ (induced Z O).card := by
  obtain ⟨v,hv⟩ := ne
  have ex (g : Perms n) : ∃ a ∈ induced Z O, g ∈ Z →
      ∀ i, g (labels O i) = v (labels O (a i)) := by
    by_cases h : g ∈ Z
    · obtain ⟨a,e⟩ := name_change st h hv
      exact ⟨a,induced_mem.mpr ⟨g,h,v,hv,e⟩,fun _ => e⟩
    exact ⟨1,induced_mem.mpr ⟨v,hv,v,hv,fun _ => rfl⟩,fun hg => (h hg).elim⟩
  choose f hf ef using ex
  refine (compress (a:=f) ?_).trans (card_le_card (image_subset_iff.mpr (fun x _ => hf x)))
  intro g hg w hw eq
  refine key_eq.mpr fun x hx => ?_
  obtain ⟨i,rfl⟩ := mem_labels hx
  rw [ef _ hg,ef _ hw,eq]

lemma induced_lift (hr : 0 ≤ r) (short : Z ⊆ ball S (2*r)) :
    ∀ p ∈ induced Z O, ∃ w ∈ ball S (4*r), ∀ i, w (labels O i) = labels O (p i) := by
  intro p hp
  obtain ⟨g,hg,v,hv,e⟩ := induced_mem.mp hp
  refine ⟨v⁻¹*g,?_,?_⟩
  · rw [show 4*r = 2*r + 2*r by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (short hv)) (short hg)
  intro i
  change v.symm (g (labels O i)) = _
  rw [e,Equiv.symm_apply_apply]

lemma induced_cross (st : Stable Z O) (cross : Step.Cross Z O b) :
    ∀ P : Finset (Fin O.card), P.card < b → ∀ Q ⊆ univ \ P, Q.Nonempty →
    2*Q.card ≤ O.card → ∃ p ∈ induced Z O, (∀ i ∈ P, p i = i) ∧ ∃ x ∈ Q, p x ∉ Q := by
  intro P pc Q dis qn half
  let e := labels O
  have sub : P.map e ⊆ O := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact labels_mem _
  have live : Q.map e ⊆ O \ P.map e := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_sdiff.mpr ⟨labels_mem _,fun u => (mem_sdiff.mp (dis hy)).2 ((mem_map' e).mp u)⟩
  obtain ⟨g,hg,v,hv,eq,x,hx,off⟩ := cross _ sub (by rwa [card_map]) _ live
    qn.map (by rwa [card_map])
  obtain ⟨a,u⟩ := name_change st hg hv
  refine ⟨a,induced_mem.mpr ⟨g,hg,v,hv,u⟩,?_,?_⟩
  · intro i hi
    apply e.injective
    apply v.injective
    exact (u i).symm.trans (key_eq.mp eq _ (mem_map_of_mem e hi))
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact ⟨i,hi,fun h => off _ (mem_map_of_mem e h) (u i)⟩

/-- Charge a lost factor e^k for the falling factorial. The fixed-set
lower bound pays this directly, so no sharp factorial estimate is needed. -/
lemma from_failure (hn : Large n) (hr : 0 ≤ r) (hk : k ≤ start n)
    (lev : Level S r k) (bp : 1 ≤ b) (rate : 20*(b:ℝ)*log (n:ℝ) ≤ k)
    (price : 100*(b:ℝ)*β ≤ 1) (scale : 20 ≤ β*log (n:ℝ))
    (failure : volume S (8*r) ≤ k*log (n:ℝ) + β/100000*k*log (n:ℝ))
    (lo : 49/100*log (n:ℝ) ≤ log ((fixed a).card:ℝ))
    (hi : log ((fixed a).card:ℝ) ≤ 51/100*log (n:ℝ))
    (yieldY : (1-β/2)*k*log ((fixed a).card:ℝ) ≤ log ((commuters S (2*r) a).card:ℝ)) :
    Input (commuters S (2*r) a) (fixed a) k b β (β/2*k*log ((fixed a).card:ℝ)) := by
  have b0 := Nat.cast_nonneg (α:=ℝ) b
  have spare : 12*b ≤ k := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [b0,rate,mul_le_mul_of_nonneg_left hn.L b0]
  have kp : 1 ≤ k := by omega
  have k0 : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  have βp : 0 < β := pos_of_mul_pos_left (by linarith only [scale] :
      0 < β * log (n:ℝ)) hn.plus.le
  refine ⟨commuters_ne _ _ _,?_,kp,bp,spare,price,?_,by linarith only [lo,hn.L],?_,
    yieldY,le_rfl,?_⟩
  · intro v hv x hx
    have c := congrArg (fun z : Perms n => z x) (mem_commuters.mp hv).2
    change v (a x) = a (v x) at c
    exact mem_fixed.mpr (c.symm.trans (congrArg v (mem_fixed.mp hx)))
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hi,hn.L] :
      log ((fixed a).card:ℝ) ≤ log (n:ℝ)) (by positivity : 0 ≤ 20*(b:ℝ))).trans rate
  · have l := log_le_log k0 ((Nat.cast_le.mpr hk : (k:ℝ) ≤ start n).trans hn.start_le)
    rw [log_pow] at l
    push_cast at l
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_mul (by norm_num) k0.ne',log_exp]
    linarith only [l,log_two_le,hn.small,hn.L,lo]
  · intro Z sub ne T tc
    have kn : 2*k ≤ n := by have := hn.spare; omega
    have cmp : Z.card * n.descFactorial k ≤ (ball S (8*r)).card * rank T Z := by
      have a₁ := rank_mul hr (s:=2*r) (by positivity) lev
        (T:=T) (by omega) tc.le (fun _ hz => (mem_commuters.mp (sub hz)).1) ne
      rw [tc] at a₁
      exact a₁.trans (Nat.mul_le_mul_right _ (card_le_card (ball_mono (by linarith))))
    have sum := log_product (card_pos.mpr ne) (Nat.descFactorial_pos.mpr (by omega)) cmp
    unfold volume at failure
    linarith only [failure,sum,log_desc kp kn,mul_le_mul_of_nonneg_right scale k0.le,
      mul_le_mul_of_nonneg_left lo (show 0 ≤ β*k by positivity),k0]

lemma output_bounds (hn : Large n) (h : Input Y F k b β Δ) (d : Step Y F k b Z T O)
    (lo : 49/100*log (n:ℝ) ≤ log (F.card:ℝ))
    (hi : log (F.card:ℝ) ≤ 51/100*log (n:ℝ))
    (ab : 0 ≤ A₀) (bal : A₀*log (n:ℝ)^2 ≤ 11/10*k*log (n:ℝ)) :
    44/100*log (n:ℝ) ≤ log (O.card:ℝ) ∧
    log (O.card:ℝ) ≤ 51/100*log (n:ℝ) ∧
    A₀*log (O.card:ℝ)^2 + log 2 ≤ volume (induced Z O) 1 := by
  have op : 0 < (O.card:ℝ) := Nat.cast_pos.mpr (h.kp.trans d.room)
  have so := log_le_log op (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card d.live))
  have small := so.trans hi
  have pins : (T.card:ℝ) ≤ O.card := Nat.cast_le.mpr
    (by have := d.cheap; have := d.room; omega)
  have large : 44/100*log (n:ℝ) ≤ log (O.card:ℝ) := by
    have a : exp (9/10*log (F.card:ℝ)) ≤ 2*O.card := by
      linarith only [d.liveSize,pins]
    have e := log_le_log (exp_pos _) a
    rw [log_exp,log_mul (by norm_num) op.ne'] at e
    linarith only [e,lo,log_two_le,hn.L]
  refine ⟨large,small,?_⟩
  have pay : A₀*log (n:ℝ) ≤ 11/10*k := by
    apply le_of_mul_le_mul_right _ hn.plus
    linarith only [bal]
  have k1 : (1:ℝ) ≤ k := Nat.one_le_cast.mpr h.kp
  have ok : A₀*log (O.card:ℝ) ≤ 6/10*k := by
    linarith only [mul_le_mul_of_nonneg_left small ab,pay,k1]
  have om : 10 ≤ log (O.card:ℝ) := by linarith only [large,hn.L]
  have pm : 0 ≤ log (O.card:ℝ) := by linarith only [om]
  have kp := Nat.cast_nonneg (α:=ℝ) k
  have enough : A₀*log (O.card:ℝ)^2 + log 2 ≤ 7/10*k*log (F.card:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right ok pm,mul_le_mul_of_nonneg_left so kp,
      mul_le_mul_of_nonneg_right k1 pm,om,log_two_le]
  exact (enough.trans (Step.output_size h d)).trans
    (Real.log_le_log (Nat.cast_pos.mpr (rank_pos _ d.ne))
      (Nat.cast_le.mpr ((induced_count d.stays d.ne).trans (card_le_card (subset_ball le_rfl)))))

/-- The restricted generators retain the growth coefficient and lift at cost 4r. -/
theorem extract_suborbit (hn : Large n) (hr : 0 ≤ r) (hk : k ≤ start n)
    (lev : Level S r k) (bp : 1 ≤ b) (rate : 20*(b:ℝ)*log (n:ℝ) ≤ k)
    (price : 100*(b:ℝ)*β ≤ 1) (scale : 20 ≤ β*log (n:ℝ))
    (failure : volume S (8*r) ≤ k*log (n:ℝ) + β/100000*k*log (n:ℝ))
    (lo : 49/100*log (n:ℝ) ≤ log ((fixed a).card:ℝ))
    (hi : log ((fixed a).card:ℝ) ≤ 51/100*log (n:ℝ))
    (yieldY : (1-β/2)*k*log ((fixed a).card:ℝ) ≤ log ((commuters S (2*r) a).card:ℝ))
    (ab : 0 ≤ A₀) (startVol : A₀*log (n:ℝ)^2 ≤ volume S (8*r)) :
    ∃ m, ∃ e : Tuples n m, ∃ U : Finset (Equiv.Perm (Fin m)),
      b ≤ m ∧ 44/100*log (n:ℝ) ≤ log (m:ℝ) ∧ log (m:ℝ) ≤ 51/100*log (n:ℝ) ∧
      A₀*log (m:ℝ)^2 + log 2 ≤ volume U 1 ∧
      (∀ p ∈ U, ∃ w ∈ ball S (4*r), ∀ i, w (e i) = e (p i)) ∧
      (∀ P : Finset (Fin m), P.card < b → ∀ Q ⊆ univ \ P, Q.Nonempty →
        2*Q.card ≤ m → ∃ p ∈ U, (∀ i ∈ P, p i = i) ∧ ∃ x ∈ Q, p x ∉ Q) := by
  have h := from_failure hn hr hk lev bp rate price scale failure lo hi yieldY
  obtain ⟨Z,T,O,d,cuts⟩ := prune h
  have βp : 0 < β := pos_of_mul_pos_left (by linarith only [scale] :
      0 < β * log (n:ℝ)) hn.plus.le
  have βs : β ≤ 1 := by
    have b1 : (1:ℝ) ≤ b := Nat.one_le_cast.mpr bp
    linarith only [price,mul_le_mul_of_nonneg_right b1 βp.le]
  have kl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hn.plus.le
  have bal : A₀*log (n:ℝ)^2 ≤ 11/10*k*log (n:ℝ) := by
    linarith only [startVol,failure,mul_le_mul_of_nonneg_right βs kl,kl]
  obtain ⟨low,high,cost⟩ := output_bounds hn h d lo hi ab bal
  have short : Z ⊆ ball S (2*r) := fun _ hg => (mem_commuters.mp (d.sub hg)).1
  have space : b ≤ O.card := by have := h.spare; have := d.room; omega
  exact ⟨O.card,labels O,induced Z O,space,low,high,cost,
    induced_lift hr short,induced_cross d.stays cuts⟩

#print axioms extract_suborbit

end Babai.Alt.Reading.Plain.Suborbit
end
