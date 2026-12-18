import Reduction.Degrees

noncomputable section -- Babai.BootMix
/-! Cheap mixing with no generation assumption on the marking. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)}
  {μ : Law B}

open Cheap
variable (hn : Large n) (hk : 2000 ≤ k)
include hn hk

lemma high (hr : 1 ≤ r)
    (l : Level S r k) (ks : k < start n)
    (high : (Cheap.cut n k:ℝ)*log (n:ℝ) < volume S (Cheap.factor n k*r)) :
    Level S ((n:ℝ)^40*r) (start n) := by
  have a := one_le_mul_of_one_le_of_one_le (factor_one (k:=k) hn) hr
  have f := (factor_lt hn hk).le
  have nf : (10000:ℝ) ≤ n := by exact_mod_cast hn.size
  have nr : (1:ℝ) ≤ n := hn.one.le
  rcases Boot.volume_step hn (show r ≤ 2*(Cheap.factor n k*r) by
      linarith only [hr,le_mul_of_one_le_left (zero_le_one.trans hr) (factor_one (k:=k) hn)]) a (zero_le_one.trans hr) l (by omega) ks hn.spare
      (cut_start hn) (cut_lt hn hk) high (ratio hn hk) with e|e
  · apply e.radius
    have b : 2*Cheap.factor n k ≤ (n:ℝ)^8 := by
      have z := pow_le_pow_right₀ nr (by decide : 2 ≤ 8)
      nlinarith only [z,nf,f,sq_nonneg ((n:ℝ)-2)]
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (n:ℝ)^32 * r by positivity)]
  have sp := hn.start_low
  have p := zero_lt_one.trans_le (factor_one (k:=k) hn)
  have e' := transport_to_level (hn.room le_rfl) (by positivity) e
  apply e'.radius
  have s : (start n:ℝ) ≤ n := Nat.cast_le.mpr (by have := hn.spare;omega)
  have b : 2*(Cheap.factor n k*r)+2*r ≤ 4*((n:ℝ)*r) := by
    linarith only [mul_le_mul_of_nonneg_right f (zero_le_one.trans hr),
      mul_le_mul_of_nonneg_right nr (zero_le_one.trans hr)]
  calc
    _ ≤ (n:ℝ)^11*(12*(n:ℝ)^2*(4*(n*r))) := by gcongr
    _ ≤ _ := by
      have h : (48:ℝ) ≤ (n:ℝ)^26 := by
        exact (by linarith : (48:ℝ) ≤ n).trans (le_self_pow₀ nr (by decide))
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)^14*r by positivity)]

theorem cheap_law (hr : 1 ≤ r)
    (l : Level S r k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S r) (Tuples n t)) :
    Level S ((n:ℝ)^40*r) (start n) ∨ Level S (log (n:ℝ)^15 * boost n k * r) t := by
  by_cases h : volume S (Cheap.factor n k*r) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · exact .inr (short hn ht hr walk h)
  exact .inl (Boot.high hn hk hr l (kt.trans_le ht) (lt_of_not_ge h))

def More (S : Finset (A n)) (r : ℝ) (k t : ℕ) :=
  Level S ((n:ℝ)^50*r) (start n) ∨ Level S (Cheap.cost n k * r) t

lemma step
    (hr : 1 ≤ r) (l : Level S r k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S (216*(t:ℝ)^2*r)) (Tuples n t)) :
    More S r k t := by
  have lp := hn.plus
  have c : 216*(t:ℝ)^2 ≤ log (n:ℝ)^15 := by
    have e : (t:ℝ) ≤ log (n:ℝ)^5 := (Nat.cast_le.mpr ht).trans hn.start_le
    have q := hn.L.trans (le_self_pow₀ (by linarith [hn.L] : 1 ≤ log (n:ℝ))
      (by decide : (5:ℕ) ≠ 0))
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg t) e 2,
      mul_le_mul_of_nonneg_right q (show 0 ≤ log (n:ℝ)^10 by positivity),
      (show 0 ≤ log (n:ℝ)^10 by positivity)]
  have a : r ≤ log (n:ℝ)^15*r :=
    le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ (by linarith [hn.L]))
  have reach : Reaches (ball S (log (n:ℝ)^15*r)) (Tuples n t) := by
    intro x g
    obtain ⟨v,hv,e⟩ := walk x g
    exact ⟨v,ball_mono (mul_le_mul_of_nonneg_right c (zero_le_one.trans hr)) hv,e⟩
  rcases Boot.cheap_law hn hk (hr.trans a) (l.radius a) kt ht reach with b|b
  · apply Or.inl
    apply b.radius
    have e := (le_mul_of_one_le_right (by positivity : 0 ≤ log (n:ℝ)^15)
      (boost_one (k:=k) hn)).trans ((boost_small hn hk (by decide : 15 ≤ 1000)).le.trans
      (le_self_pow₀ hn.one.le (by decide : (10:ℕ) ≠ 0)))
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ (n:ℝ)^40*r by positivity)]
  exact Or.inr (b.radius (by unfold Cheap.cost;exact le_of_eq (by ring)))

lemma via_volume
    (hr : 1 ≤ r) (l : Level S r k) (kt : k < t) (ht : t ≤ start n)
    (htu : t ≤ u) (hu : u < n) (he : u*log (n:ℝ) < volume S (8*r))
    (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹) :
    More S r k t := by
  have a : 3*t ≤ n := (Nat.mul_le_mul_left 3 ht).trans hn.spare
  rcases Boot.volume_step hn (show r ≤ 2*(8*r) by linarith) (by linarith) (zero_le_one.trans hr) l (by omega)
    kt a htu hu he ratio with e|e
  · have b : (16:ℝ) ≤ (n:ℝ)^18 :=
      (show (16:ℝ) ≤ n by exact_mod_cast (by have := hn.size;omega : 16 ≤ n)).trans
        (le_self_pow₀ hn.one.le (by decide))
    exact .inl (e.radius (by linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (n:ℝ)^32*r by positivity)]))
  apply Boot.step hn hk hr l kt ht
  rwa [show 216*(t:ℝ)^2*r = 12*(t:ℝ)^2*(2*(8*r)+2*r) by ring]

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootWindows
/-! A single image prescribes the commuting permutation on a whole window. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

lemma unused_window (g : A n) (big : q * U.card < D.card) :
    ∃ x ∈ D, Disjoint U (segment g x q) := by
  let bad (i : ℕ) := U.image (g^i).val.symm
  have c : ((range q).biUnion bad).card ≤ q * U.card :=
    card_biUnion_le.trans ((sum_le_sum (g:=fun _ => U.card) fun _ _ => card_image_le).trans_eq
      (by simp))
  obtain ⟨x,hx,nx⟩ := not_subset.mp (fun h => big.not_ge ((card_le_card h).trans c))
  refine ⟨x,hx,disjoint_left.mpr fun y hy h => ?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp h
  exact nx (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr ⟨_,hy,(g^i).val.symm_apply_apply _⟩⟩)

lemma rank_window (T : Finset (Fin n)) (h : ∀ v ∈ Y, v*g = g*v)
    (e : T ⊆ segment g x q) : rank T Y ≤ n := by
  have a : rank T Y ≤ (Y.image fun v => v.val x).card := by
    apply compress
    intro v hv w hw eq
    exact key_eq.mpr fun y hy => (segment_agree (h v hv) (h w hw) (e hy)).mpr eq
  simpa only [Fintype.card_fin] using a.trans (card_le_univ _)

lemma build_windows (h : ∀ v ∈ Y, v*g = g*v) (d : ∀ x ∈ D, q ≤ period g x)
    (big : q*k < D.card) (u : U.card ≤ k) (enough : k ≤ U.card+q*i) :
    ∃ T : Finset (Fin n), T.card = k ∧ rank T Y ≤ rank U Y * n^i := by
  induction i generalizing U with
  | zero =>
    refine ⟨U,by simp at enough;omega,by simp⟩
  | succ i ih =>
    obtain ⟨x,hx,e⟩ := unused_window g ((Nat.mul_le_mul_left q u).trans_lt big)
    let W := U ∪ segment g x q
    have wc : W.card = U.card+q := by
      unfold W
      rw [card_union_of_disjoint e,segment_card (d x hx)]
    have wr : rank W Y ≤ rank U Y * n :=
      (rank_union _ _ _).trans (Nat.mul_le_mul_left _ (rank_window _ h (Subset.refl _)))
    rw [Nat.mul_succ] at enough
    rcases le_total W.card k with small|large
    · obtain ⟨T,tc,tr⟩ := ih small (by omega)
      exact ⟨T,tc,tr.trans ((Nat.mul_le_mul_right _ wr).trans_eq (by ring))⟩
    obtain ⟨T,st,ct⟩ := exists_subset_card_eq large
    have pos : 0 < n := by have := card_le_univ D;rw [Fintype.card_fin] at this;omega
    refine ⟨T,ct,((rank_mono st).trans wr).trans (Nat.mul_le_mul_left _ ?_)⟩
    exact le_self_pow₀ pos (by omega)

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootFibres
/-! A common restriction leaves all the tuple transports available. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {h : Finset (Fin n) → A n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

lemma common_mul (hr : 0 ≤ r) (hs : 0 ≤ s) (l : Level S r k) (ht : 1 ≤ T.card)
    (hk : T.card ≤ k) (sub : Y ⊆ ball S s) (yn : Y.Nonempty)
    (he : ∀ g ∈ Y, ∀ v ∈ Y, ∀ x ∈ T, g.val x = v.val x) :
    Y.card * n.descFactorial T.card ≤ (ball S (r+s)).card := by
  obtain ⟨g,hg⟩ := yn
  let X : Tuples n T.card := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have common (v : A n) (hv : v ∈ Y) : v • X = g • X :=
    Function.Embedding.ext fun i => he v hv g hg _ (T.equivFin.symm i).property
  choose f hf ef using (l.restrict hk).transport ht (g • X)
  let P := Y ×ˢ (univ : Finset (Tuples n T.card))
  let F (p : A n × Tuples n T.card) := f p.2 * p.1
  have rem (p) (hp : p ∈ P) : F p • X = p.2 := by
    unfold F
    exact (mul_smul (f p.2) p.1 X).trans ((congrArg (fun z => f p.2 • z)
      (common _ (mem_product.mp hp).1)).trans (ef _))
  rw [←tuple_card,←card_univ,←card_product]
  apply card_le_card_of_injOn F
  · intro p hp
    exact mem_ball_mul hr hs (hf _) (sub (mem_product.mp hp).1)
  intro p hp q hq e
  have c := (rem p hp).symm.trans ((congrArg (fun v : A n => v • X) e).trans (rem q hq))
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

lemma cent_mul (hr : 0 ≤ r) (hg : g ∈ ball S r)
    (hk : 1 ≤ k) (l : Level S r k) :
    (ball S r).card * (fixed g).card.descFactorial k ≤
      (commuters S (6*r) g).card * (ball S (8*r)).card := by
  let D := Finset.univ.map (inLabels k (fixed g))
  have hc : D.card = (fixed g).card.descFactorial k := by
    simp only [D,Finset.card_map,Finset.card_univ,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_coe]
  rw [← hc]
  have hl := l.1
  let x : Tuples n k := Fin.castLEEmb (by omega)
  refine fixed_images_mul x hr hg (fun y _ => mem_reachable.mpr (l.transport hk x y)) ?_
  intro y hy
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
  exact Function.Embedding.ext fun i => mem_fixed.mp (z i).property

lemma commuters_ne (S : Finset (A n)) (r : ℝ) (g : A n) : (commuters S r g).Nonempty :=
  ⟨1,mem_commuters.mpr ⟨one_ball _ _,by simp⟩⟩

lemma cent_rank (hr : 0 ≤ r) (l : Level S r k) (hk : 1 ≤ k) (ht : T.card = k) (g : A n) :
    (commuters S (6*r) g).card * n.descFactorial k ≤
    (ball S (8*r)).card * rank T (commuters S (6*r) g) := by
  have h := rank_mul (Y:=commuters S (6*r) g) hr (s:=6*r) (by positivity) l
    (hk.trans ht.symm.le) ht.le (fun _ hv => (mem_commuters.mp hv).1) (commuters_ne _ _ _)
  rw [ht] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_le_card (ball_mono (by linarith))))

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootCeiling
/-! Volume failure bounds the fixed set through commuting windows. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

structure Failure (S : Finset (A n)) (r : ℝ) (k : ℕ) : Prop extends Stage n k where
  rad : 1 ≤ r
  law : Level S r k
  lowvol : volume S (8*r) < k*Real.log (n:ℝ) + slack n k

namespace Failure
variable (e : Failure S r k)
include e

lemma rpos : 0 < r := zero_lt_one.trans_le e.rad

end Failure

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootOrder
/-! One word of order greater than the square of the degree suffices. No factorisation of that order is needed. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r R : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

lemma max_power (g : A n) (hn : 1 ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ log (n:ℝ) ≤ 2*log ((fixed (g^j)).card:ℝ) := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Icc 1 n) (fun a => (fixed (g^a)).card)
    (nonempty_Icc.mpr hn)
  let m := (fixed (g^j)).card
  have l (d : ℕ) (hd : 0 < d) (hd' : d ≤ n) : (colour g d).card ≤ m :=
    (card_le_card (colour_fixed (dvd_refl d))).trans (hmax d (mem_Icc.mpr ⟨hd,hd'⟩))
  have b (x : Fin n) : period g x ≤ m :=
    (period_le_colour _ _).trans (l _ (period_pos g x) (period_le _ _))
  have e : (univ : Finset (Fin n)).card ≤ m*(Icc 1 m).card := by
    refine card_le_mul_card_image_of_maps_to (f:=period g)
      (fun x _ => mem_Icc.mpr ⟨period_pos _ _,b x⟩) m ?_
    intro d hd
    by_cases he : d ≤ n
    · exact l d (mem_Icc.mp hd).1 he
    have hem : colour g d = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      he ((mem_colour.mp hx).symm.le.trans (period_le _ _))
    change (colour g d).card ≤ m
    simp [hem]
  have h : (n:ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show n ≤ m^2 by simpa [sq] using e)
  have c := log_le_log (Nat.cast_pos.mpr hn) h
  rw [log_pow,Nat.cast_ofNat] at c
  exact ⟨j,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,c⟩

lemma four_window (x : Fin n) (hx : x ∈ moved (g^6)) : 4 ≤ period g x := by
  have a := period_pos g x
  by_contra! b
  have h : period g x ∣ 6 := by interval_cases period g x <;> decide
  exact Equiv.Perm.mem_support.mp hx (period_dvd.mpr h)

lemma large_power (hn : Large n) (hr : 0 ≤ r) (hg : g ∈ ball S r) (ho : n^2 < orderOf g) :
    ∃ v ∈ ball S ((n:ℝ)^2*r), log (n:ℝ) ≤ 2*log ((fixed v).card:ℝ) ∧
      v^6 ∈ ball S ((n:ℝ)^2*r) ∧ v^6 ≠ 1 := by
  have h := hn.size
  obtain ⟨j,p,b,l⟩ := max_power g (by omega)
  have w : j*6 ≤ n^2 := by rw [sq];exact Nat.mul_le_mul b (by omega)
  have ub (i : ℕ) (a : i ≤ n^2) : g^i ∈ ball S ((n:ℝ)^2*r) :=
    ball_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast a) hr) (mem_ball_pow hr hg)
  refine ⟨g^j,ub _ (by omega),l,?_,?_⟩
  · rw [←pow_mul]
    exact ub _ w
  rw [←pow_mul]
  exact fun e => (w.trans_lt ho).not_ge (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one e))

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootMoves
/-! Extracting a common point whose orbit avoids a prescribed set. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

lemma sum_data {α β : Type*} [DecidableEq β] [Fintype β] (Y : Finset α) (D : α → Finset β) :
    ∑ x : β, (Y.filter fun y => x ∈ D y).card = ∑ y ∈ Y, (D y).card := by
  simp only [Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← Finset.card_filter]
  simp

lemma moving_window (s : Stage n k) (yn : Y.Nonempty)
    (many : ∀ v ∈ Y, n < 4*(moved v).card)
    (small : T.card ≤ k) (cap : p ≤ 200) :
    ∃ x : Fin n, ∃ V ⊆ Y, V.Nonempty ∧ Y.card ≤ 8*V.card ∧
      ∀ v ∈ V, v.val x ≠ x ∧ Disjoint T (segment v x p) := by
  let bad (v : A n) := (range p).biUnion fun i => T.image (v^i).val.symm
  let D (v : A n) := moved v \ bad v
  have c (v : A n) : (bad v).card ≤ p*T.card :=
    card_biUnion_le.trans ((sum_le_sum (g:=fun _ => T.card) fun _ _ => card_image_le).trans_eq
      (by simp))
  have d (v) (hv : v ∈ Y) : n ≤ 8*(D v).card := by
    have cb := (c v).trans (Nat.mul_le_mul cap small)
    have a : (moved v).card ≤ (D v).card + (bad v).card := card_le_card_sdiff_add_card
    have b := s.wide
    have e := many v hv
    omega
  have np : 0 < n := by have := s.size;omega
  let : NeZero n := ⟨np.ne'⟩
  let V (x : Fin n) := Y.filter fun v => x ∈ D v
  obtain ⟨x,_,hx⟩ := exists_max_image (univ : Finset (Fin n)) (fun x => (V x).card) univ_nonempty
  have h : Y.card ≤ 8*(V x).card := by
    apply Nat.le_of_mul_le_mul_left _ np
    calc
      _ = ∑ _ ∈ Y, n := by simp [mul_comm]
      _ ≤ ∑ v ∈ Y, 8*(D v).card := sum_le_sum d
      _ = 8 * ∑ i, (V i).card := by rw [← Finset.mul_sum,← sum_data]
      _ ≤ 8 * ∑ _ : Fin n, (V x).card := Nat.mul_le_mul_left _ (sum_le_sum hx)
      _ = _ := by simp; ring
  have yp := Finset.card_pos.mpr yn
  refine ⟨x,V x,filter_subset _ _,Finset.card_pos.mp (by omega),h,?_⟩
  intro v hv
  obtain ⟨hx,nx⟩ := mem_sdiff.mp (mem_filter.mp hv).2
  refine ⟨Equiv.Perm.mem_support.mp hx,disjoint_left.mpr fun y hy hy' => ?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp hy'
  exact nx (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr
    ⟨_,hy,(v^i).val.symm_apply_apply _⟩⟩)

lemma full_period (hp : p.Prime) (pow : v^p = 1) (ne : v.val x ≠ x) : period v x = p := by
  have h : period v x ∣ p := period_dvd.mp (by rw [pow];rfl)
  rcases (Nat.dvd_prime hp).mp h with e|e
  · have f := period_dvd.mpr (show period v x ∣ 1 by rw [e])
    rw [pow_one] at f
    exact (ne f).elim
  exact e

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootConjugates
/-! The conjugate count has the exact centraliser loss. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

def conjugates (S : Finset (A n)) (r : ℝ) (g : A n) :=
  (ball S r).image fun v => v⁻¹ * g * v

lemma conjugate_mul (hr : 0 ≤ r) (g : A n) :
    (ball S r).card ≤ (commuters S (6*r) g).card * (conjugates S r g).card := by
  obtain ⟨V,sub,⟨v,hv⟩,eq,c⟩ := bulk (show (ball S r).Nonempty from ⟨_,one_ball _ _⟩)
    (fun v => v⁻¹ * g * v)
  refine c.trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn (fun w => w * v⁻¹) ?_ ?_))
  · intro w hw
    exact mem_commuters.mpr ⟨ball_mono (by linarith : r+r ≤ 6*r)
      (mem_ball_mul hr hr (sub hw) (mem_ball_inv (sub hv))),
      commute_of_same_conjugate (eq _ hw _ hv)⟩
  intro a _ b _ e
  exact mul_right_cancel e

lemma conjugate_sub (hr : 0 ≤ r) (hg : g ∈ ball S r) :
    conjugates S r g ⊆ ball S (3*r) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  have c := conjugate_length hr hr hg (mem_ball_inv hv)
  rwa [inv_inv,show r+2*r = 3*r by ring] at c

lemma conjugate_many (many : n < 4*(moved g).card) (hv : v ∈ conjugates S r g) :
    n < 4*(moved v).card := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hv
  have e := Equiv.Perm.support_conj (τ:=g.val) (σ:=w.val⁻¹)
  rw [inv_inv] at e
  change n < 4*(w.val⁻¹*g.val*w.val).support.card
  rw [e,card_map]
  exact many

lemma conjugate_pow (a : g^p = 1) (hv : v ∈ conjugates S r g) :
    v^p = 1 := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hv
  have c (i : ℕ) : (w⁻¹*g*w)^i = w⁻¹*g^i*w := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,ih,pow_succ];group
  rw [c,a]
  simp

lemma log_multiply {u v m : ℕ} (hu : 0 < u) (h : u ≤ v*m) :
    log (u:ℝ) ≤ log (v:ℝ)+log (m:ℝ) := by
  simpa using log_product hu (by decide : 0 < 1) (show u*1 ≤ v*m by rwa [mul_one])

end Babai.Alt.Boot
end

noncomputable section -- Babai.BootRecords
/-! A record for a prime cycle needs only p minus one labels. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Boot
open Classical
variable {n k d t i j u m : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {W r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B}

variable {g v w' h' : A n} {F T U O D : Finset (Fin n)} {Y Z : Finset (A n)} {p q : ℕ}

def record (p : ℕ) (x : Fin n) (v : A n) : Fin (p-1) → Fin n :=
  fun i => (v^(i.val+1)).val x

lemma pow_record (e : record p x v = record p x g) (hv : v^p = 1) (hg : g^p = 1)
    (a : ℕ) (ha : a ≤ p) : (v^a).val x = (g^a).val x := by
  rcases ha.eq_or_lt with rfl|h
  · rw [hv,hg]
  cases a with
  | zero => rw [pow_zero,pow_zero]
  | succ j => exact congrFun e ⟨j,by omega⟩

lemma agree_record (e : record p x v = record p x g) (hv : v^p = 1) (hg : g^p = 1)
    (hy : y ∈ segment g x p) : v.val y = g.val y := by
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp hy
  have h := pow_record e hv hg (i+1) hi
  rw [pow_succ',pow_succ'] at h
  rw [← pow_record e hv hg i hi.le]
  change v.val ((v^i).val x) = g.val ((g^i).val x) at h
  exact h.trans (congrArg g.val (pow_record e hv hg i hi.le).symm)

lemma select_records (s : Stage n k) (yn : Y.Nonempty)
    (many : ∀ v ∈ Y, n < 4*(moved v).card) (hp : p.Prime)
    (pow : ∀ v ∈ Y, v^p = 1) (cap : p ≤ 200) (block : p*i ≤ k) :
    ∃ T : Finset (Fin n), T.card = p*i ∧ ∃ V ⊆ Y, V.Nonempty ∧
      (∀ g ∈ V, ∀ v ∈ V, ∀ x ∈ T, g.val x = v.val x) ∧
      Y.card ≤ V.card * (8*n^(p-1))^i := by
  induction i with
  | zero =>
    refine ⟨∅,by simp,Y,Subset.rfl,yn,by simp,by simp⟩
  | succ i ih =>
    rw [Nat.mul_succ] at block
    obtain ⟨T,tc,V,sub,ne,agree,sz⟩ := ih (by omega)
    obtain ⟨x,W,wv,wn,sw,mw⟩ := moving_window (p:=p) (T:=T) s ne
      (fun v hv => many v (sub hv)) (by omega) cap
    obtain ⟨U,uw,un,eu,su⟩ := bulk wn (record p x)
    have uw' := uw.trans wv
    have uy := uw'.trans sub
    obtain ⟨g,hg⟩ := un
    have p0 := pow g (uy hg)
    obtain ⟨ng,d⟩ := mw g (uw hg)
    refine ⟨T ∪ segment g x p,?_,U,uy,⟨_,hg⟩,?_,?_⟩
    · rw [card_union_of_disjoint d,tc,segment_card (full_period hp p0 ng).ge,Nat.mul_succ]
    · intro v hv w hw y hy
      rcases mem_union.mp hy with a|a
      · exact agree v (uw' hv) w (uw' hw) y a
      exact (agree_record (eu v hv g hg) (pow v (uy hv)) p0 a).trans
        (agree_record (eu w hw g hg) (pow w (uy hw)) p0 a).symm
    have r : (W.image (record p x)).card ≤ n^(p-1) := by
      simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ (W.image (record p x))
    exact sz.trans ((Nat.mul_le_mul_right _ (sw.trans (Nat.mul_le_mul_left 8
      (su.trans (Nat.mul_le_mul_left _ r))))).trans_eq (by ring))

lemma long_prime (hp : p.Prime) (pow : g^p = 1) (x : Fin n) (hx : x ∈ moved g) :
    p ≤ period g x := (full_period hp pow (Equiv.Perm.mem_support.mp hx)).ge

end Babai.Alt.Boot
end
