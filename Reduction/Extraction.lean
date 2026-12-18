import Reduction.Transpositions.Failure

noncomputable section -- Babai.BootRich
/-! Use the short centraliser supply from the one involution in this interval. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

structure Supply (Y : Finset (A n)) (F : Finset (Fin n)) (k : ℕ) : Prop extends Stage n k where
  ne : Y.Nonempty
  maps : ∀ v ∈ Y, ∀ x ∈ F, v.val x ∈ F
  largeF : Real.log (n:ℝ) ≤ 250*Real.log (F.card:ℝ)
  smallF : 100*Real.log (F.card:ℝ) ≤ 51*Real.log (n:ℝ)
  robust : ∀ Z ⊆ Y, Z.Nonempty → ∀ T : Finset (Fin n), T.card = k →
    Real.log (Z.card:ℝ) + (1-1/10^10)*k*Real.log (F.card:ℝ) ≤
      Real.log (Y.card:ℝ)+Real.log (rank T Z:ℝ)

lemma supply_of_half (s : Stage n k) (h : Seed.Half Y F k) : Supply Y F k :=
  ⟨s,h.ne,h.maps,by linarith only [s.toLarge.plus,h.lower],h.upper,h.robust⟩

def Same (Z : Finset (A n)) (T : Finset (Fin n)) :=
  ∀ g ∈ Z, ∀ v ∈ Z, ∀ x ∈ T, g.val x = v.val x
def Stable (Z : Finset (A n)) (O : Finset (Fin n)) :=
  ∀ g ∈ Z, ∀ v ∈ Z, ∀ x ∈ O, ∃ y ∈ O, g.val x = v.val y

lemma Stable.rank_le (h : Stable Z O) (ne : Z.Nonempty) (s : T ⊆ O) :
    rank T Z ≤ O.card^T.card := by
  obtain ⟨v,hv⟩ := ne
  apply (rank_bound (F:=O.image v.val) ?_).trans (Nat.pow_le_pow_left card_image_le _)
  intro g hg x hx
  obtain ⟨y,hy,eq⟩ := h g hg v hv x (s hx)
  exact mem_image.mpr ⟨_,hy,eq.symm⟩

lemma Stable.sdiff (h : Stable Z O) (sub : B ⊆ Z) (fix : Same B T) : Stable B (O \ T) := by
  intro g hg v hv x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy,e⟩ := h g (sub hg) v (sub hv) x a
  refine ⟨y,mem_sdiff.mpr ⟨hy,fun c => b ?_⟩,e⟩
  exact (g.val.injective (e.trans (fix v hv g hg y c))) ▸ c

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

namespace Supply
variable (d : Supply Y F k)
include d

lemma logF : 10^12 ≤ log (F.card:ℝ) := by linarith only [d.log,d.largeF]
lemma logFpos : 0 < log (F.card:ℝ) := by linarith only [d.logF]
lemma space : 1000000*k < F.card :=
  d.toStage.fits (by linarith only [d.largeF,d.toLarge.plus])
lemma Fpos : 0 < (F.card:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt d.space)
lemma stable : Stable Y F := by
  intro g hg v hv x hx
  have h : F.image v.val = F := eq_of_subset_of_card_le
    (image_subset_iff.mpr (d.maps v hv)) (card_image_of_injective _ v.val.injective).ge
  have m := d.maps g hg x hx
  obtain ⟨y,hy,e⟩ := mem_image.mp (show g.val x ∈ F.image v.val by rwa [h])
  exact ⟨_,hy,e.symm⟩

end Supply

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootPlace
/-! A finite maximisation in place of a stabiliser chain. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

structure Place (Y : Finset (A n)) (F : Finset (Fin n)) (k : ℕ)
    (Z : Finset (A n)) (T O : Finset (Fin n)) : Prop where
  sub : Z ⊆ Y
  ne : Z.Nonempty
  pins : T ⊆ F
  live : O ⊆ F
  sep : Disjoint T O
  cheap : 3*T.card ≤ k
  room : k ≤ O.card
  same : Same Z T
  stays : Stable Z O

def score (F : Finset (Fin n)) (Z : Finset (A n)) (T O : Finset (Fin n)) : ℝ :=
  log (Z.card:ℝ) + (1-1/10^8)*T.card*log (F.card:ℝ) - log (F.card:ℝ)*log (O.card:ℝ)

structure Best (Y : Finset (A n)) (F : Finset (Fin n)) (k : ℕ)
    (Z : Finset (A n)) (T O : Finset (Fin n)) : Prop extends Place Y F k Z T O where
  top : ∀ B P Q, Place Y F k B P Q → score F B P Q ≤ score F Z T O

theorem best (s : Supply Y F k) : ∃ Z T O, Best Y F k Z T O := by
  let A₀ := Finset (A n) × Finset (Fin n) × Finset (Fin n)
  let V := (univ : Finset A₀).filter (fun p => Place Y F k p.1 p.2.1 p.2.2)
  let h (p : A₀) := score F p.1 p.2.1 p.2.2
  have n0 : V.Nonempty := by
    refine ⟨(Y,∅,F),mem_filter.mpr ⟨mem_univ _,?_,s.ne,empty_subset _,?_,?_,?_,?_,?_,s.stable⟩⟩
    · exact Subset.rfl
    · exact Subset.rfl
    · simp
    · simp
    · change k ≤ F.card
      have := s.space
      omega
    · intro x hx y hy z hz
      exact (notMem_empty z hz).elim
  obtain ⟨⟨Z,T,O⟩,a,b⟩ := exists_max_image V h n0
  exact ⟨Z,T,O,(mem_filter.mp a).2,fun B P Q d =>
    b (B,P,Q) (mem_filter.mpr ⟨mem_univ _,d⟩)⟩

namespace Place
variable (d : Place Y F k Z T O)
include d

lemma zpos : 0 < (Z.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr d.ne)

lemma cut_count (s : Supply Y F k) :
    log (Z.card:ℝ) + T.card*log (F.card:ℝ) ≤ log (Y.card:ℝ) + 1/10^10*k*log (F.card:ℝ) := by
  obtain ⟨D,sub,c⟩ := exists_subset_card_eq ((Nat.sub_le k T.card).trans d.room)
  have a : Disjoint T D := d.sep.mono_right sub
  have cc : (T ∪ D).card = k := by rw [card_union_of_disjoint a,c];have := d.cheap;omega
  have b := s.robust Z d.sub d.ne (T ∪ D) cc
  have h : rank (T ∪ D) Z ≤ F.card^D.card := by
    have r : rank D Z ≤ F.card^D.card :=
      rank_bound (fun v hv _ hx => s.maps _ (d.sub hv) _ (d.live (sub hx)))
    exact (rank_union _ _ _).trans ((Nat.mul_le_mul (d.same.one d.ne) r).trans_eq (one_mul _))
  have l := Real.log_le_log (Nat.cast_pos.mpr (rank_pos _ d.ne)) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,log_pow,c,Nat.cast_sub (by have := d.cheap;omega : T.card ≤ k)] at l
  linarith only [l,b]

end Place

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootBudget
/-! The maximiser has spare pins, a large live set, and many restrictions after one parity split. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

namespace Best
variable (s : Supply Y F k) (d : Best Y F k Z T O)
include s d

lemma opos : 0 < O.card := by have := d.room;have := s.toStage.kmin;omega

lemma payout :
    log (Y.card:ℝ) ≤ log (Z.card:ℝ)+(1-1/10^8)*T.card*log (F.card:ℝ) +
      1/10^15*k*log (F.card:ℝ) := by
  have e := d.top Y ∅ F ⟨Subset.rfl,s.ne,empty_subset _,Subset.rfl,by simp,by simp,
    by have := s.space;omega,by simp [Same],s.stable⟩
  unfold score at e
  rw [card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero] at e
  have p := log_nonneg (Nat.one_le_cast.mpr (d.opos s) : (1:ℝ) ≤ O.card)
  have w : log (F.card:ℝ) ≤ 1/10^15*k := by
    linarith only [s.smallF,s.toStage.lower,s.toLarge.plus]
  linarith only [e,mul_nonneg s.logFpos.le p,mul_le_mul_of_nonneg_left w s.logFpos.le]

lemma short : 4*T.card ≤ k := by
  have e := d.toPlace.cut_count s
  have a : 4*(T.card:ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ s.logFpos
    linarith only [e,d.payout s,mul_pos s.toStage.kp s.logFpos]
  exact_mod_cast a

lemma large_rank (sub : B ⊆ Z) (ne : B.Nonempty) (big : Z.card ≤ B.card*2) :
    7/10*k*log (F.card:ℝ) ≤ log (rank O B:ℝ) := by
  obtain ⟨D,hD,c⟩ := exists_subset_card_eq d.room
  have h := s.robust B (sub.trans d.sub) ne D c
  have e := log_multiply (Finset.card_pos.mpr d.ne) big
  rw [Nat.cast_ofNat] at e
  have a := Real.log_le_log (Nat.cast_pos.mpr (rank_pos D ne)) (Nat.cast_le.mpr (rank_mono hD))
  have b : 4*(T.card:ℝ) ≤ k := by exact_mod_cast d.short s
  have y : (100:ℝ) ≤ k := by linarith only [s.toStage.km]
  linarith only [h,e,a,d.payout s,s.logF,mul_le_mul_of_nonneg_right b s.logFpos.le,
    log_two_le,mul_le_mul_of_nonneg_right y s.logFpos.le,
    mul_nonneg (Nat.cast_nonneg T.card) s.logFpos.le]

lemma wide : log (n:ℝ)/500 ≤ log (O.card:ℝ) := by
  obtain ⟨D,hD,c⟩ := exists_subset_card_eq d.room
  have h := s.robust Z d.sub d.ne D c
  have e := Real.log_le_log (Nat.cast_pos.mpr (rank_pos D d.ne))
    (Nat.cast_le.mpr (d.stays.rank_le d.ne hD))
  rw [Nat.cast_pow,log_pow,c] at e
  have b : 4*(T.card:ℝ) ≤ k := by exact_mod_cast d.short s
  apply le_of_mul_le_mul_left _ s.toStage.kp
  linarith only [h,e,d.payout s,mul_le_mul_of_nonneg_right b s.logFpos.le,
    mul_le_mul_of_nonneg_left s.largeF s.toStage.kp.le,mul_pos s.toStage.kp s.logFpos,
    mul_nonneg (Nat.cast_nonneg T.card) s.logFpos.le]

lemma huge : 1000000*k < O.card := s.toStage.fits (by linarith only [d.wide s,s.toLarge.plus])

end Best

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootPrice
/-! The price of pinning labels and reducing the invariant set. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

namespace Best
variable (s : Supply Y F k) (d : Best Y F k Z T O)
include s d

lemma price (ps : P ⊆ O) (pc : P.card ≤ 1000010)
    (sub : B ⊆ Z) (ne : B.Nonempty) (fix : Same B P)
    (live : Q ⊆ O \ P) (room : k ≤ Q.card) (st : Stable B Q) :
    (1-1/10^8)*P.card*log (F.card:ℝ) + log (F.card:ℝ)*(log (O.card:ℝ)-log (Q.card:ℝ)) ≤
      log (Z.card:ℝ) - log (B.card:ℝ) := by
  have tp := d.sep.mono_right ps
  have c : (T ∪ P).card = T.card+P.card := card_union_of_disjoint tp
  have u : 10^10 ≤ k := (Nat.cast_le (α:=ℝ)).mp (by push_cast;linarith only [s.toStage.km])
  have v := d.short s
  have h : Place Y F k B (T ∪ P) Q := by
    refine ⟨sub.trans d.sub,ne,union_subset d.pins (ps.trans d.live),
      live.trans (sdiff_subset.trans d.live),?_,by omega,room,
      (d.same.take sub).union fix,st⟩
    refine disjoint_left.mpr fun x hx hq => ?_
    obtain ⟨a,b⟩ := mem_sdiff.mp (live hq)
    exact (mem_union.mp hx).elim (fun e => disjoint_left.mp d.sep e a) b
  have e := d.top B (T ∪ P) Q h
  unfold score at e
  rw [c,Nat.cast_add] at e
  linarith only [e]

lemma large_cut (ps : P ⊆ O) (pc : P.card ≤ 1000000)
    (sub : B ⊆ Z) (ne : B.Nonempty) (fix : Same B P)
    (cost : log (Z.card:ℝ) ≤ log (B.card:ℝ)+P.card*log (F.card:ℝ)+1)
    (live : Q ⊆ O \ P) (room : k ≤ Q.card) (st : Stable B Q) (half : 2*Q.card ≤ O.card) :
    False := by
  have e := d.price s ps (by omega) sub ne fix live room st
  have pp : (P.card:ℝ) ≤ 1000000 := by exact_mod_cast pc
  have a : 0 < (Q.card:ℝ) := Nat.cast_pos.mpr (by have := s.toStage.kmin;omega)
  have w := Real.log_le_log (show 0 < 2*(Q.card:ℝ) by positivity)
    (show 2*(Q.card:ℝ) ≤ O.card by exact_mod_cast half)
  rw [log_mul (by norm_num) a.ne'] at w
  linarith only [e,cost,s.logF,mul_le_mul_of_nonneg_right pp s.logFpos.le,
    mul_le_mul_of_nonneg_left w s.logFpos.le,mul_le_mul_of_nonneg_left half_le_log_two s.logFpos.le]
end Best

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootCut
/-! A maximum of the score forbids any small component after pinning. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

namespace Best
variable (s : Supply Y F k) (d : Best Y F k Z T O)
include s d

lemma small_cut (ps : P ⊆ O) (pc : P.card ≤ 1000000)
    (sub : B ⊆ Z) (ne : B.Nonempty) (fix : Same B P)
    (cost : log (Z.card:ℝ) ≤ log (B.card:ℝ)+P.card*log (F.card:ℝ)+1)
    (live : Q ⊆ O \ P) (qn : Q.Nonempty) (st : Stable B Q) (sm : Q.card < k) :
    False := by
  obtain ⟨x,hx⟩ := qn
  obtain ⟨xo,xp⟩ := mem_sdiff.mp (live hx)
  obtain ⟨V,vb,vn,vs,vc⟩ := rank_bulk {x} ne
  have cap := st.rank_le (T:={x}) ne (singleton_subset_iff.mpr hx)
  rw [card_singleton,pow_one] at cap
  have a := log_multiply (Finset.card_pos.mpr ne) (vc.trans (Nat.mul_le_mul_left _ cap))
  let D := insert x P
  have dc : D.card = P.card+1 := card_insert_of_notMem xp
  have ds : D ⊆ O := insert_subset_iff.mpr ⟨xo,ps⟩
  have same : Same V D := by
    rw [show D = {x} ∪ P by simp [D]]
    exact Same.union vs (fix.take vb)
  have p := d.huge s
  have r : k ≤ (O \ D).card := by
    rw [card_sdiff_of_subset ds]
    have := s.toStage.kmin
    omega
  have h := d.price s ds (by omega) (vb.trans sub) vn same (Subset.refl _) r
    (d.stays.sdiff (vb.trans sub) same)
  rw [dc,Nat.cast_add,Nat.cast_one] at h
  have cc : (P.card:ℝ) ≤ 1000000 := by exact_mod_cast pc
  have e := log_le_log (Nat.cast_pos.mpr (by have := s.toStage.kmin;omega : 0 < (O \ D).card))
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (sdiff_subset : O \ D ⊆ O)))
  have f := s.toStage.log_small (m:=Q.card) (Finset.card_pos.mpr ⟨_,hx⟩) (by omega)
  linarith only [a,cost,h,f,s.logF,s.largeF,mul_le_mul_of_nonneg_right cc s.logFpos.le,
    mul_le_mul_of_nonneg_left e s.logFpos.le]

def Connected (B : Finset (A n)) (O : Finset (Fin n)) : Prop :=
  ∀ P ⊆ O, P.card ≤ 1000000 → ∀ Q ⊆ O \ P, Q.Nonempty → 2*Q.card ≤ O.card →
    ∃ g ∈ B, ∃ v ∈ B, key P g = key P v ∧ ∃ x ∈ Q, ∀ y ∈ Q, g.val x ≠ v.val y

theorem connected (sub : B ⊆ Z) (ne : B.Nonempty) (big : Z.card ≤ B.card*2) :
    Connected B O := by
  intro P ps pc Q live qne half
  obtain ⟨V,vb,vn,vs,vc⟩ := rank_bulk P ne
  have c := rank_bound (F:=F) (T:=P) (Y:=B)
    (fun _ hv _ hx => s.maps _ (d.sub (sub hv)) _ (d.live (ps hx)))
  have cost : log (Z.card:ℝ) ≤ log (V.card:ℝ)+P.card*log (F.card:ℝ)+1 := by
    have l := log_multiply (Finset.card_pos.mpr d.ne) big
    rw [Nat.cast_ofNat] at l
    have h := log_multiply (Finset.card_pos.mpr ne) (vc.trans (Nat.mul_le_mul_left _ c))
    rw [Nat.cast_pow,log_pow] at h
    linarith only [l,h,log_two_le]
  by_contra! contra
  have st : Stable V Q := by
    intro g hg v hv x hx
    exact contra g (vb hg) v (vb hv) (key_eq.mpr (vs g hg v hv)) x hx
  rcases le_or_gt k Q.card with large|sm
  · exact d.large_cut s ps pc (vb.trans sub) vn vs cost live large st half
  exact d.small_cut s ps pc (vb.trans sub) vn vs cost live qne st sm

end Best

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootLift
/-! An even marking obtained by restriction and its word lengths. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

def labels (O : Finset (Fin n)) : Tuples n O.card :=
  O.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

lemma labels_mem (i : Fin O.card) : labels O i ∈ O := (O.equivFin.symm i).property

lemma mem_labels (hx : x ∈ O) : ∃ i, labels O i = x :=
  ⟨O.equivFin ⟨x,hx⟩,congrArg Subtype.val (O.equivFin.symm_apply_apply ⟨x,hx⟩)⟩

def Acts (e : Tuples n m) (g : A n) (a : A m) :=
  ∀ i, g.val (e i) = e (a.val i)

def windowSet (S : Finset (A n)) (R : ℝ) (e : Tuples n m) : Finset (A m) :=
  univ.filter fun a => ∃ g ∈ ball S R, Acts e g a

lemma mem_windowSet {e : Tuples n m} {a : A m} :
    a ∈ windowSet S R e ↔ ∃ g ∈ ball S R, Acts e g a := by simp [windowSet]

namespace Acts
variable {e : Tuples n m} {a b : A m}
lemma mul (h : Acts e g a) (d : Acts e v b) : Acts e (g*v) (a*b) := by
  intro i
  exact (congrArg g.val (d i)).trans (h _)

lemma inv (h : Acts e g a) : Acts e g⁻¹ a⁻¹ := by
  intro i
  apply g.val.injective
  change g.val (g.val.symm _) = _
  rw [Equiv.apply_symm_apply,h]
  exact (congrArg e (a.val.apply_symm_apply i)).symm

lemma pow (h : Acts e g a) (i : ℕ) : Acts e (g^i) (a^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero]; exact fun _ => rfl
  | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma identity (h : Acts e g a) (eq : g = 1) : a = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply e.injective
  rw [← h,eq]
  rfl

end Acts

theorem lift_word {e : Tuples n m} {a : A m} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (h : a ∈ ball (windowSet S R e) r) : ∃ g ∈ ball S (r*R), Acts e g a := by
  obtain ⟨w,hw,hc,rfl⟩ := (mem_ball_iff hr).mp h
  suffices ∃ g ∈ ball S (w.length*R), Acts e g w.prod by
    obtain ⟨g,hg,d⟩ := this
    exact ⟨_,ball_mono (mul_le_mul_of_nonneg_right hc hR) hg,d⟩
  clear hc h
  induction w with
  | nil => exact ⟨1,one_ball _ _,fun _ => rfl⟩
  | cons a w ih =>
    rw [List.forall_mem_cons] at hw
    obtain ⟨g,hg,d⟩ := ih hw.2
    have : ∃ v ∈ ball S R, Acts e v a := by
      rcases hw.1 with x|x
      · exact mem_windowSet.mp x
      obtain ⟨v,hv,u⟩ := mem_windowSet.mp x
      exact ⟨_,mem_ball_inv hv,by simpa only [inv_inv] using u.inv⟩
    obtain ⟨v,hv,q⟩ := this
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,List.prod_cons]
    exact ⟨_,mem_ball_mul hR (by positivity) hv hg,q.mul d⟩

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootParity
/-! Taking an even marking loses a factor at most two in the supply of restrictions. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

lemma name_change (d : Stable Z O) (hg : g ∈ Z) (hv : v ∈ Z) :
    ∃ a : Equiv.Perm (Fin O.card), ∀ i, g.val (labels O i) = v.val (labels O (a i)) := by
  have h (i) : ∃ j, g.val (labels O i) = v.val (labels O j) := by
    obtain ⟨x,hx,e⟩ := d g hg v hv _ (labels_mem i)
    obtain ⟨j,rfl⟩ := mem_labels hx
    exact ⟨j,e⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i j e
    apply (labels O).injective
    apply g.val.injective
    rw [hf,hf,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),hf⟩

def Linked (S : Finset (A n)) (R : ℝ) (O : Finset (Fin n)) (B : Finset (A n)) :=
  ∀ g ∈ B, ∀ v ∈ B, ∃ a ∈ windowSet S R (labels O),
    ∀ i, g.val (labels O i) = v.val (labels O (a.val i))

lemma parity (hr : 0 ≤ r) (sub : Z ⊆ ball S (6*r)) (ne : Z.Nonempty) (st : Stable Z O) :
    ∃ B ⊆ Z, B.Nonempty ∧ Z.card ≤ B.card*2 ∧ Linked S (12*r) O B := by
  obtain ⟨u,hu⟩ := ne
  have h (g : A n) : ∃ a : Equiv.Perm (Fin O.card), g ∈ Z →
      ∀ i, g.val (labels O i) = u.val (labels O (a i)) := by
    by_cases e : g ∈ Z
    · obtain ⟨a,w⟩ := name_change st e hu
      exact ⟨a,fun _ => w⟩
    exact ⟨1,fun hz => (e hz).elim⟩
  choose f hf using h
  obtain ⟨B,s,a,c,b⟩ := bulk (show Z.Nonempty from ⟨u,hu⟩) (fun g => Equiv.Perm.sign (f g))
  refine ⟨B,s,a,b.trans (Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq Fintype.card_units_int)),?_⟩
  intro g hg v hv
  have m : (f v)⁻¹ * f g ∈ alternatingGroup (Fin O.card) := by
    rw [Equiv.Perm.mem_alternatingGroup,map_mul,map_inv,show Equiv.Perm.sign (f g) = Equiv.Perm.sign (f v)
      from c g hg v hv,inv_mul_cancel]
  let w : A O.card := ⟨_,m⟩
  have e (i) : g.val (labels O i) = v.val (labels O (w.val i)) := by
    rw [hf g (s hg),hf v (s hv)]
    change _ = u.val (labels O (f v ((f v).symm (f g i))))
    rw [Equiv.apply_symm_apply]
  refine ⟨w,mem_windowSet.mpr ⟨v⁻¹*g,?_,?_⟩,e⟩
  · rw [show 12*r = 6*r+6*r by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (sub (s hv))) (sub (s hg))
  intro i
  change v.val.symm (g.val (labels O i)) = _
  rw [e,Equiv.symm_apply_apply]

lemma Linked.count (link : Linked S R O B) (ne : B.Nonempty) :
    rank O B ≤ (windowSet S R (labels O)).card := by
  obtain ⟨v,hv⟩ := ne
  have ex (g : A n) : ∃ a ∈ windowSet S R (labels O), g ∈ B →
      ∀ i, g.val (labels O i) = v.val (labels O (a.val i)) := by
    by_cases h : g ∈ B
    · obtain ⟨a,b,e⟩ := link g h v hv
      exact ⟨a,b,fun _ => e⟩
    exact ⟨1,mem_windowSet.mpr ⟨1,one_ball _ _,fun _ => rfl⟩,fun hg => (h hg).elim⟩
  choose f hf ef using ex
  refine (compress (a:=f) ?_).trans (card_le_card (image_subset_iff.mpr (fun x _ => hf x)))
  intro g hg w hw eq
  refine key_eq.mpr fun x hx => ?_
  obtain ⟨i,rfl⟩ := mem_labels hx
  rw [ef _ hg,ef _ hw,eq]

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootLink
/-! From a cut on the smaller marking to a cut on the original live set. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

def Cuts (S : Finset (A n)) (b : ℕ) :=
  ∀ P : Finset (Fin n), P.card ≤ b → ∀ Q : Finset (Fin n), Disjoint P Q →
    Q.Nonempty → 2*Q.card ≤ n → ∃ a ∈ S, (∀ x ∈ P, a.val x = x) ∧ ∃ x ∈ Q, a.val x ∉ Q

theorem Linked.cuts (link : Linked S R O B) (h : Best.Connected B O) :
    Cuts (windowSet S R (labels O)) 1000000 := by
  intro P pc Q d qn small
  let e := labels O
  have sub : P.map e ⊆ O := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact labels_mem _
  have live : Q.map e ⊆ O \ P.map e := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_sdiff.mpr ⟨labels_mem _,fun u => disjoint_left.mp d ((mem_map' e).mp u) hy⟩
  obtain ⟨g,hg,v,hv,eq,x,hx,off⟩ := h _ sub (by rwa [card_map]) _ live
    qn.map (by rwa [card_map])
  obtain ⟨a,ha,u⟩ := link g hg v hv
  refine ⟨a,ha,?_,?_⟩
  · intro i hi
    apply e.injective
    apply v.val.injective
    exact (u i).symm.trans (key_eq.mp eq _ (mem_map_of_mem e hi))
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact ⟨i,hi,fun c => off _ (mem_map_of_mem e c) (u i)⟩

def localBall (S : Finset (A n)) (P : Finset (Fin n)) (x : Fin n) (j : ℕ) :=
  ((ball S j).filter fun g => ∀ y ∈ P, g.val y = y).image fun g => g.val x

lemma local_mem :
    y ∈ localBall S P x j ↔ ∃ g ∈ ball S j, (∀ z ∈ P, g.val z = z) ∧ g.val x = y := by
  simp [localBall,and_assoc]

lemma point (S : Finset (A n)) (P : Finset (Fin n)) (x : Fin n) (j : ℕ) :
    x ∈ localBall S P x j := local_mem.mpr ⟨1,one_ball _ _,fun _ _ => rfl,rfl⟩

lemma avoids (hx : x ∉ P) : Disjoint P (localBall S P x j) := by
  refine disjoint_left.mpr fun y hy e => ?_
  obtain ⟨g,_,h,rfl⟩ := local_mem.mp e
  have a := g.val.injective (h _ hy)
  exact hx (a ▸ hy)

lemma local_grow (cuts : Cuts S k) (pc : P.card ≤ k) (hx : x ∉ P)
    (sm : 2*(localBall S P x j).card ≤ n) :
    (localBall S P x j).card < (localBall S P x (j+1)).card := by
  obtain ⟨a,ha,fix,y,hy,off⟩ := cuts P pc _ (avoids hx) ⟨_,point _ _ _ _⟩ sm
  refine card_lt_card ⟨?_,?_⟩
  · intro z hz
    obtain ⟨g,hg,h,rfl⟩ := local_mem.mp hz
    exact local_mem.mpr ⟨g,ball_mono (by push_cast;linarith) hg,h,rfl⟩
  intro c
  obtain ⟨g,hg,h,rfl⟩ := local_mem.mp hy
  apply off
  apply c
  refine local_mem.mpr ⟨a*g,?_,fun z hz => (congrArg a.val (h z hz)).trans (fix z hz),rfl⟩
  rw [Nat.cast_succ,add_comm]
  exact mem_ball_mul zero_le_one (by positivity) (subset_ball le_rfl ha) hg

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootTrans
/-! Cut expansion for singleton walks supplies the first fixed tuple level. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

lemma local_large (cuts : Cuts S k) (pc : P.card ≤ k) (hx : x ∉ P) :
    n < 2*(localBall S P x n).card := by
  have h (j : ℕ) : n < 2*(localBall S P x j).card ∨ j < (localBall S P x j).card := by
    induction j with
    | zero => exact .inr (Finset.card_pos.mpr ⟨_,point _ _ _ _⟩)
    | succ j ih =>
      have u : (localBall S P x j).card ≤ (localBall S P x (j+1)).card := by
        apply card_le_card
        intro z hz
        obtain ⟨g,hg,a,rfl⟩ := local_mem.mp hz
        exact local_mem.mpr ⟨g,ball_mono (by push_cast;linarith) hg,a,rfl⟩
      rcases lt_or_ge n (2*(localBall S P x j).card) with a|a
      · exact .inl (by omega)
      have e := local_grow cuts pc hx a
      omega
  have := h n
  omega

lemma local_path (cuts : Cuts S k) (pc : P.card ≤ k) (hx : x ∉ P) (hy : y ∉ P) :
    ∃ g ∈ ball S (2*(n:ℝ)), (∀ z ∈ P, g.val z = z) ∧ g.val x = y := by
  have a := local_large cuts pc hx
  have b := local_large cuts pc hy
  have c := card_le_univ (localBall S P x n ∪ localBall S P y n)
  rw [Fintype.card_fin] at c
  have u := card_union_add_card_inter (localBall S P x n) (localBall S P y n)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (localBall S P x n ∩ localBall S P y n).card by omega)
  obtain ⟨h,h'⟩ := mem_inter.mp hz
  obtain ⟨g,hg,eg,xg⟩ := local_mem.mp h
  obtain ⟨v,hv,ev,xv⟩ := local_mem.mp h'
  rw [two_mul]
  refine ⟨v⁻¹*g,mem_ball_mul (by positivity) (by positivity) (mem_ball_inv hv) hg,?_,?_⟩
  · intro z hz
    exact v.val.symm_apply_eq.mpr ((eg z hz).trans (ev z hz).symm)
  exact v.val.symm_apply_eq.mpr (xg.trans xv.symm)

lemma tuple_walk (cuts : Cuts S k) (X Y : Tuples n k) (D : Finset (Fin k)) :
    ∃ g ∈ ball S (2*(n:ℝ)*D.card), ∀ i ∈ D, g.val (X i) = Y i := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1,one_ball _ _,by simp⟩
  | @insert i D hi ih =>
    obtain ⟨v,hv,e⟩ := ih
    have c : (D.map Y).card ≤ k := by
      rw [card_map];simpa using card_le_univ D
    have h : v.val (X i) ∉ D.map Y := by
      intro hx
      obtain ⟨j,hj,w⟩ := mem_map.mp hx
      exact hi (X.injective (v.val.injective ((e _ hj).trans w)) ▸ hj)
    obtain ⟨u,hu,fix,x⟩ := local_path cuts c h (show Y i ∉ D.map Y by rwa [mem_map'])
    refine ⟨u*v,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]
      exact mem_ball_mul (by positivity) (by positivity) hu hv
    intro j hj
    rcases mem_insert.mp hj with rfl|z
    · exact x
    exact (congrArg u.val (e _ z)).trans (fix _ (mem_map_of_mem _ z))

theorem first_level (cuts : Cuts S k) (hk : k+2 ≤ n) (space : 2*k ≤ n) :
    Level S ((n:ℝ)^13) k := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h : Reaches (ball S ((n:ℝ)^2)) (Tuples n k) := by
    intro X g
    obtain ⟨v,hv,e⟩ := tuple_walk cuts X (g • X) univ
    rw [card_univ,Fintype.card_fin] at hv
    refine ⟨v,ball_mono ?_ hv,Function.Embedding.ext (fun i => e i (mem_univ _))⟩
    linarith only [mul_le_mul_of_nonneg_right (show 2*(k:ℝ) ≤ n by exact_mod_cast space) p.le]
  exact (transport_to_level hk (by positivity) h).radius (le_of_eq (by ring))

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootExtract
/-! Extraction of an even smaller action with an improved volume coefficient. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

variable {A₀ : ℝ} {e : Tuples n m}

structure Smaller (S : Finset (A n)) (r A₀ : ℝ) (e : Tuples n m) : Prop where
  low : Real.log (n:ℝ)/500 ≤ Real.log (m:ℝ)
  high : 100*Real.log (m:ℝ) ≤ 51*Real.log (n:ℝ)
  init : Level (windowSet S (12*r) e) ((m:ℝ)^13) 1000000
  volume : A₀*Real.log (m:ℝ)^2 ≤ Vtlean.NonVN.volume (windowSet S (12*r) e) 1

lemma input_paid (u : Failure S r k) (ab : 0 ≤ A₀) (bal : A₀*log (n:ℝ)^2 ≤ volume S r)
    (h : Supply Y F k) (mhi : log (m:ℝ) ≤ log (F.card:ℝ)) :
    A₀*log (m:ℝ)^2 ≤ 7/10*k*log (F.card:ℝ) := by
  have c := bal.trans ((volume_le (ball_mono (show r ≤ 8*r by linarith [u.rad]))).trans u.lowvol.le)
  unfold slack at c
  have p := u.toLarge.plus
  have q : A₀*log (n:ℝ) ≤ 11/10*k := by
    apply le_of_mul_le_mul_right _ p
    linarith only [c,mul_pos u.toStage.kp p]
  calc
    _ ≤ A₀*log (F.card:ℝ)^2 := by gcongr
    _ ≤ _ := by
      have s := mul_le_mul_of_nonneg_left h.smallF ab
      have w : A₀*log (F.card:ℝ) ≤ 6/10*k := by
        linarith only [s,q,u.toStage.kp]
      linarith only [mul_le_mul_of_nonneg_right w h.logFpos.le,
        mul_pos u.toStage.kp h.logFpos]

theorem extract (u : Failure S r k) (ab : 0 ≤ A₀) (bal : A₀*log (n:ℝ)^2 ≤ volume S r)
    (h : Supply Y F k) (short : Y ⊆ ball S (6*r)) :
    ∃ m, ∃ e : Tuples n m, Smaller S r A₀ e := by
  obtain ⟨Z,T,O,d⟩ := best h
  obtain ⟨B,bz,ne,big,link⟩ := parity u.rpos.le (d.sub.trans short) d.ne d.stays
  have x := d.huge h
  have km := h.toStage.kmin
  have p : 0 < (O.card:ℝ) := Nat.cast_pos.mpr (d.opos h)
  have hi := Real.log_le_log p (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card d.live))
  have c := link.cuts (d.connected h bz ne big)
  refine ⟨O.card,labels O,d.wide h,by linarith only [hi,h.smallF],
    first_level c (by omega) (by omega),?_⟩
  have q := input_paid u ab bal h hi
  exact (q.trans (d.large_rank h bz ne big)).trans
    (Real.log_le_log (Nat.cast_pos.mpr (rank_pos _ ne))
      (Nat.cast_le.mpr ((link.count ne).trans (card_le_card (subset_ball le_rfl)))))

end Babai.Alt.Boot
end
