import Reduction.ReadPlain
import Reduction.Radii

/-! Section 5. Counts of copies of a prescribed action for arbitrary permutations.
A tuple law supplies the transports. No condition is imposed on the generated subgroup. -/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Reading.Plain
open Boot (bulk compress log_desc)

section
variable {n k : ℕ} {S : Finset (Perms n)} {r s : ℝ} {g v : Perms n}
  {T U : Finset (Fin n)} {Y : Finset (Perms n)}

def key (T : Finset (Fin n)) (v : Perms n) : T → Fin n := fun x => v x
def rank (T : Finset (Fin n)) (Y : Finset (Perms n)) := (Y.image (key T)).card

lemma key_eq : key T g = key T v ↔ ∀ x ∈ T, g x = v x :=
  ⟨fun h _ hx => congrFun h ⟨_,hx⟩,fun h => funext fun x => h _ x.2⟩

lemma rank_le (T : Finset (Fin n)) (Y : Finset (Perms n)) : rank T Y ≤ n^T.card := by
  simpa only [rank,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using
    card_le_univ (Y.image (key T))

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

end

namespace Central
open Equiv
variable {n k i q : ℕ} {D U : Finset (Fin n)} {g : Perms n} {Y : Finset (Perms n)}

variable {w u v : Perms n} {x y z : Fin n}

variable {a b d p t : ℕ}

def period (w : Perms n) (x : Fin n) : ℕ := Function.minimalPeriod w x

lemma periodic (w : Perms n) (x : Fin n) : x ∈ Function.periodicPts w := by
  rw [Function.injective_iff_periodicPts_eq_univ.mp w.injective]
  trivial

lemma period_pos (w : Perms n) (x : Fin n) : 0 < period w x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (periodic w x)

lemma period_le (w : Perms n) (x : Fin n) : period w x ≤ n := by
  simpa only [period,Fintype.card_fin] using
    (Function.minimalPeriod_le_card (f:=w) (x:=x))

lemma period_dvd : (w^a) x = x ↔ period w x ∣ a :=
  @MulAction.pow_smul_eq_iff_minimalPeriod_dvd (Fin n) (Perms n) _ _ _ _ _

lemma period_shift (w : Perms n) (x : Fin n) (a : ℕ) :
    period w ((w^a) x) = period w x := by
  simp only [period,Perm.coe_pow,
    Function.minimalPeriod_apply_iterate (periodic w x)]

lemma period_inj (ha : a < period w x) (hb : b < period w x) :
    (w^a) x = (w^b) x ↔ a = b := by
  simp only [Perm.coe_pow]
  exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb

lemma commutes_apply (h : v*w = w*v) (a : ℕ) (x : Fin n) :
    v ((w^a) x) = (w^a) (v x) :=
  congrArg (fun g : Perms n => g x) ((Commute.pow_right h a).eq)

def colour (w : Perms n) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => period w x = d

@[simp] lemma mem_colour : x ∈ colour w d ↔ period w x = d := by simp [colour]

lemma colour_fixed (h : d ∣ a) : colour w d ⊆ fixed (w^a) := by
  intro x hx
  rwa [mem_fixed,period_dvd,mem_colour.mp hx]

def segment (w : Perms n) (x : Fin n) (t : ℕ) :=
  (Finset.range t).image fun a => (w^a) x

lemma mem_segment : y ∈ segment w x t ↔ ∃ a < t, (w^a) x = y := by
  simp [segment]

lemma segment_card (h : t ≤ period w x) : (segment w x t).card = t := by
  rw [segment,Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj
  exact (period_inj ((Finset.mem_range.mp hi).trans_le h)
    ((Finset.mem_range.mp hj).trans_le h)).mp

lemma segment_colour (w : Perms n) (x : Fin n) (t : ℕ) :
    segment w x t ⊆ colour w (period w x) := by
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_segment.mp hy
  exact mem_colour.mpr (period_shift w x a)

lemma period_le_colour (w : Perms n) (x : Fin n) :
    period w x ≤ (colour w (period w x)).card := by
  exact (segment_card (le_refl (period w x))).symm.le.trans
    (Finset.card_le_card (segment_colour _ _ _))

lemma segment_agree (hu : u*w = w*u) (hv : v*w = w*v) (hy : y ∈ segment w x t) :
    u y = v y ↔ u x = v x := by
  obtain ⟨a,_,rfl⟩ := mem_segment.mp hy
  rw [commutes_apply hu,commutes_apply hv,(w^a).injective.eq_iff]

lemma unused_window (g : Perms n) (big : q * U.card < D.card) :
    ∃ x ∈ D, Disjoint U (segment g x q) := by
  let bad (i : ℕ) := U.image (g^i).symm
  have c : ((range q).biUnion bad).card ≤ q * U.card :=
    card_biUnion_le.trans ((sum_le_sum (g:=fun _ => U.card) fun _ _ => card_image_le).trans_eq
      (by simp))
  obtain ⟨x,hx,nx⟩ := not_subset.mp (fun h => big.not_ge ((card_le_card h).trans c))
  refine ⟨x,hx,disjoint_left.mpr fun y hy h => ?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_segment.mp h
  exact nx (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr ⟨_,hy,(g^i).symm_apply_apply _⟩⟩)

lemma rank_window (T : Finset (Fin n)) (h : ∀ v ∈ Y, v*g = g*v)
    (e : T ⊆ segment g x q) : rank T Y ≤ n := by
  have a : rank T Y ≤ (Y.image fun v => v x).card := by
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

lemma max_power (g : Perms n) (hn : 1 ≤ n) :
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

end Central

variable {n k : ℕ} {S : Finset (Perms n)} {r R Δ η : ℝ} {a w : Perms n}
  {M : Finset (Tuples n k)} {pat : Fin k → Fin k}

/-- The additive one in the volume discrepancy really is enough. -/
theorem logDescSharp (hk : 1 ≤ k) (room : 2*k*k ≤ n) :
    k*log (n : ℝ)-1 ≤ log (n.descFactorial k : ℝ) := by
  have h2 : 2*k ≤ n := (Nat.le_mul_of_pos_right _ hk).trans room
  have a0 : 0 < (n:ℝ) - k := sub_pos.mpr (by exact_mod_cast (by omega : k < n))
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have cmp : (n:ℝ) - k ≤ ((n+1-k:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n+1), Nat.cast_add, Nat.cast_one]
    linarith
  have pow : ((n:ℝ)-k)^k ≤ (n.descFactorial k:ℝ) :=
    (pow_le_pow_left₀ a0.le cmp k).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial n k)
  have low := Real.log_le_log (pow_pos a0 k) pow
  rw [Real.log_pow] at low
  have loss := Real.log_le_sub_one_of_pos (div_pos n0 a0)
  rw [Real.log_div n0.ne' a0.ne'] at loss
  have frac : (n:ℝ) / (n-k:ℝ) - 1 = k / (n-k:ℝ) := by
    rw [sub_eq_iff_eq_add, div_eq_iff a0.ne', add_mul, div_mul_cancel₀ _ a0.ne']
    ring
  rw [frac] at loss
  have room' : (2:ℝ)*k*k ≤ n := by exact_mod_cast room
  have h2' : (2:ℝ)*k ≤ n := by exact_mod_cast h2
  have cost : (k:ℝ) * ((n:ℝ).log - ((n:ℝ)-k).log) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg k)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ a0]
    linarith only [room', h2']
  linarith only [cost, low]

/-- Convert a bound from counting all tuple transports to the exact loss
in the volume estimate. -/
private lemma cardGap (l : Level S r k)
    (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    {u v : ℕ} (h : u * n.descFactorial k ≤ (ball S (8*r)).card * v) :
    (u:ℝ) ≤ v * exp Δ := by
  have fits := l.1
  have hd : 0 < (n.descFactorial k:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have b := Real.exp_le_exp.mpr small
  unfold volume at b
  rw [Real.exp_log (Vtlean.NonVN.card_pos _ _), Real.exp_add, Real.exp_log hd] at b
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ ((ball S (8*r)).card:ℝ) * v := by exact_mod_cast h
    _ ≤ _ := (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg v)).trans_eq (by ring)

/-- Every family with a common restriction to a k-tuple is small. -/
theorem commonCopyBound {Y : Finset (Perms n)} (hr : 0 ≤ r) (l : Level S r k)
    (hk : 1 ≤ k) (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    (x : Tuples n k) (sub : Y ⊆ ball S (3*r)) (ne : Y.Nonempty)
    (eq : ∀ g ∈ Y, ∀ v ∈ Y, ∀ i, g (x i) = v (x i)) :
    (Y.card : ℝ) ≤ exp Δ := by
  let T := univ.map x
  have ht : T.card = k := by simp [T]
  have agree (g) (hg : g ∈ Y) (v) (hv : v ∈ Y) (z) (hz : z ∈ T) : g z = v z := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    exact eq g hg v hv i
  have m := common_mul hr (by positivity) l (hk.trans ht.symm.le) ht.le sub ne agree
  rw [ht] at m
  have u := m.trans (card_le_card (ball_mono (by linarith : r + 3*r ≤ 8*r)))
  simpa using cardGap l small (v := 1) (u := Y.card) (by rw [mul_one]; exact u)

/-- Lemma 5.5, (5.5). The two bounds use the same commuters for every nonempty pattern.
No group action on the collection of copies is assumed. -/
theorem copyBounds (hr : 0 ≤ r) (l : Level S r k) (hk : 1 ≤ k)
    (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    (ha : a ∈ ball S r) (mne : M.Nonempty)
    (mc : ∀ x, x ∈ M ↔ ∀ i, a (x i) = x (pat i)) :
    (M.card : ℝ)*exp (-Δ) ≤ (commuters S (2*r) a).card ∧
      ((commuters S (2*r) a).card : ℝ) ≤ M.card*exp Δ := by
  obtain ⟨x,hx⟩ := mne
  let Y := commuters S (2*r) a
  constructor
  · choose f hf ef using l.transport hk x
    let c (z : Tuples n k) := (f z)⁻¹ * a * f z
    have agree (z) (hz : z ∈ M) (i : Fin k) : (c z) (x i) = x (pat i) := by
      have e (j : Fin k) : (f z) (x j) = z j :=
        congrArg (fun t : Tuples n k => t j) (ef z)
      change (f z).symm (a ((f z) (x i))) = x (pat i)
      rw [e, (mc z).mp hz, ← e (pat i), Equiv.symm_apply_apply]
    have sub : M.image c ⊆ ball S (3*r) := by
      intro v hv
      obtain ⟨z,_,rfl⟩ := mem_image.mp hv
      rw [show 3*r = r+r+r by ring]
      exact mem_ball_mul (add_nonneg hr hr) hr
        (mem_ball_mul hr hr (mem_ball_inv (hf z)) ha) (hf z)
    have cnt := commonCopyBound hr l hk small x sub ((show M.Nonempty from ⟨x,hx⟩).image c) (by
      intro v hv g hg i
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact (agree y hy i).trans (agree z hz i).symm)
    obtain ⟨V,_,⟨z,hz⟩,same,size⟩ := bulk (show M.Nonempty from ⟨x,hx⟩) c
    have cost : V.card ≤ Y.card := by
      apply card_le_card_of_injOn (fun y => f y * (f z)⁻¹)
      · intro y hy
        apply mem_commuters.mpr
        rw [two_mul]
        exact ⟨mem_ball_mul hr hr (hf y) (mem_ball_inv (hf z)),
          commute_of_same_conjugate (same y hy z hz)⟩
      intro y _ t _ h
      have e : f y = f t := mul_right_cancel h
      exact (ef y).symm.trans ((congrArg (fun g : Perms n => g • x) e).trans (ef t))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos Δ)]
    calc
      _ ≤ (Y.card:ℝ) * (M.image c).card := by
        exact_mod_cast size.trans (Nat.mul_le_mul_right _ cost)
      _ ≤ _ := mul_le_mul_of_nonneg_left cnt (Nat.cast_nonneg Y.card)
  · let f (g : Perms n) := g • x
    obtain ⟨V,sub,ne,same,size⟩ := bulk (commuters_ne S (2*r) a) f
    have maps : Y.image f ⊆ M := by
      intro v hv
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
      apply (mc _).mpr
      intro i
      have e := congrArg (fun z : Perms n => z (x i)) (mem_commuters.mp hg).2
      change g (a (x i)) = a (g (x i)) at e
      exact e.symm.trans (congrArg g ((mc x).mp hx i))
    have sub' : V ⊆ ball S (3*r) :=
      fun _ hv => ball_mono (by linarith : 2*r ≤ 3*r) (mem_commuters.mp (sub hv)).1
    have cnt := commonCopyBound hr l hk small x sub' ne (by
      intro g hg v hv i
      exact congrArg (fun z : Tuples n k => z i) (same g hg v hv))
    calc
      _ ≤ (V.card:ℝ) * M.card := by
        exact_mod_cast size.trans (Nat.mul_le_mul_left _ (card_le_card maps))
      _ ≤ _ := (mul_le_mul_of_nonneg_right cnt (Nat.cast_nonneg M.card)).trans_eq (mul_comm _ _)

/-- The identity pattern has one copy for each ordered selection of
k distinct fixed letters. -/
theorem fixedCopyBounds (hr : 0 ≤ r) (l : Level S r k) (hk : 1 ≤ k)
    (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    (ha : a ∈ ball S r) (fits : k ≤ (fixed a).card) :
    ((fixed a).card.descFactorial k : ℝ)*exp (-Δ) ≤ (commuters S (2*r) a).card ∧
      ((commuters S (2*r) a).card : ℝ) ≤ (fixed a).card.descFactorial k * exp Δ := by
  let D := univ.map (inLabels k (fixed a))
  have hc : D.card = (fixed a).card.descFactorial k := by
    simp only [D,card_map,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
  have ne : D.Nonempty := Finset.card_pos.mp (hc.symm ▸ Nat.descFactorial_pos.mpr fits)
  rw [← hc]
  refine copyBounds (pat := id) hr l hk small ha ne ?_
  intro x
  constructor
  · intro hx
    obtain ⟨z,_,rfl⟩ := mem_map.mp hx
    exact fun i => mem_fixed.mp (z i).property
  intro h
  let y : Fin k ↪ ↥(fixed a) :=
    ⟨fun i => ⟨x i, mem_fixed.mpr (h i)⟩, fun _ _ e => x.injective (congrArg Subtype.val e)⟩
  exact mem_map.mpr ⟨y,mem_univ _,Function.Embedding.ext (fun _ => rfl)⟩

/-- A single letter determines the restriction of a commuter to a cycle.
Disjoint windows of four letters give the precise ceiling in §5. -/
theorem fourCycleBound (hr : 0 ≤ r) (l : Level S r k) (hk : 1 ≤ k)
    (small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ)
    (large : 4*k < (moved (a^6)).card) :
    ((commuters S (2*r) a).card : ℝ) ≤ (n:ℝ)^((k+3)/4) * exp Δ := by
  let Y := commuters S (2*r) a
  have comm (v) (hv : v ∈ Y) := (mem_commuters.mp hv).2
  obtain ⟨T,ht,sz⟩ := Central.build_windows (i := (k+3)/4) (U := ∅) comm Central.four_window large
    (by simp) (by simp; omega)
  have z : rank T Y ≤ n^((k+3)/4) := by
    have h := rank_le (∅ : Finset (Fin n)) Y
    rw [card_empty, pow_zero] at h
    exact sz.trans ((Nat.mul_le_mul_right _ h).trans_eq (one_mul _))
  have h := rank_mul hr (s := 2*r) (by positivity) l (hk.trans ht.symm.le) ht.le
    (Y := Y) (fun _ hv => (mem_commuters.mp hv).1) (commuters_ne _ _ _)
  rw [ht] at h
  have c := card_le_card (ball_mono (S := S) (by linarith : r+2*r ≤ 8*r))
  have b := cardGap l small (h.trans (Nat.mul_le_mul c z))
  rw [Nat.cast_pow] at b
  exact b

/-- Lemma 5.6. The high-order argument only needs powers up to 6n in the given ball. -/
theorem highOrderGainPowers (hR0 : 0 ≤ R) (l : Level S R k)
    (hk : 16 ≤ k) (hl : 30 ≤ log (n:ℝ)) (room : 4*k*k ≤ n)
    (pay : ∀ i : ℕ, i ≤ 6*n → w^i ∈ ball S R) (ho : n^2 < orderOf w) (hη : η ≤ 1/100) :
    (∃ z ∈ ball S R, z ≠ 1 ∧ 4*(moved z).card ≤ n) ∨
      k*log (n:ℝ)+η*k*log (n:ℝ) ≤ volume S (8*R) := by
  have hkn : 16*k ≤ n := by
    have p := Nat.mul_le_mul_left (4*k) hk
    omega
  have hn : 0 < n := by omega
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨j,hj,bj,size⟩ := Central.max_power w hn
  let g := w^j
  have hg : g ∈ ball S R := pay j (by omega)
  have hg6 : g^6 ∈ ball S R := by
    unfold g
    rw [← pow_mul]
    exact pay _ (by omega)
  have ne : g^6 ≠ 1 := by
    unfold g
    rw [← pow_mul]
    have h : j*6 ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul bj (by omega)
    exact pow_ne_one_of_lt_orderOf (by omega) (h.trans_lt ho)
  rcases le_or_gt (4*(moved (g^6)).card) n with little|many
  · exact .inl ⟨_,hg6,ne,little⟩
  right
  by_contra! low
  let E := η*k*log (n:ℝ)+1
  have small : volume S (8*R) ≤ log (n.descFactorial k:ℝ) + E := by
    unfold E
    have aux : 2*k*k ≤ n := (Nat.mul_le_mul_right k (by omega : 2*k ≤ 4*k)).trans room
    linarith only [low,logDescSharp (by omega : 1 ≤ k) aux]
  change log (n:ℝ) ≤ 2*log ((fixed g).card:ℝ) at size
  have fp : 0 < (fixed g).card := Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.cast_zero,Real.log_zero] at size
    linarith only [hl,size])
  have bound : n ≤ (fixed g).card^2 := by
    have u : (n:ℝ) ≤ ((fixed g).card:ℝ)^2 := by
      rw [← log_le_log_iff n0 (by positivity),Real.log_pow,Nat.cast_ofNat]
      exact size
    exact_mod_cast u
  have fits : 2*k ≤ (fixed g).card := by
    by_contra! h
    have u := Nat.mul_lt_mul_of_lt_of_lt h h
    rw [sq] at bound
    nlinarith only [u,bound,room]
  have bot := (fixedCopyBounds hR0 l (by omega) small hg (by omega)).1
  have top := fourCycleBound hR0 l (by omega) small
    (by omega : 4*k < (moved (g^6)).card)
  have dp : 0 < ((fixed g).card.descFactorial k:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have comp := log_le_log (mul_pos dp (exp_pos (-E))) (bot.trans top)
  rw [log_mul dp.ne' (exp_pos _).ne',log_exp,
    log_mul (pow_pos n0 _).ne' (exp_pos _).ne',log_exp,log_pow] at comp
  have t : 16 * (((k+3)/4:ℕ):ℝ) ≤ 5 * k := by
    exact_mod_cast (by omega : 16*((k+3)/4) ≤ 5*k)
  have kp : (16:ℝ) ≤ k := by exact_mod_cast hk
  have kn : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have lp : 0 ≤ log (n:ℝ) := by linarith only [hl]
  have hcost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη kn) lp
  unfold E at comp
  linarith only [comp,log_desc (by omega : 0 < k) fits,
    mul_le_mul_of_nonneg_left size kn,mul_le_mul_of_nonneg_right t lp,
    hcost,mul_le_mul_of_nonneg_left hl kn,kp]

/-- With the high-order word already paid for, a volume failure forces
a nontrivial small support. The same radius enlargement works at every
later level, and the gain is uniform in the original word radius. -/
theorem highOrderGain (hr : 0 ≤ r) (hR : 6*(n:ℝ)*r ≤ R) (l : Level S R k)
    (hk : 16 ≤ k) (hl : 30 ≤ log (n:ℝ)) (room : 4*k*k ≤ n)
    (hw : w ∈ ball S r) (ho : n^2 < orderOf w) (hη : η ≤ 1/100) :
    (∃ z ∈ ball S R, z ≠ 1 ∧ 4*(moved z).card ≤ n) ∨
      k*log (n:ℝ)+η*k*log (n:ℝ) ≤ volume S (8*R) := by
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have pay (i : ℕ) (hi : i ≤ 6*n) : w^i ∈ ball S R :=
    ball_mono ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ 6*n) hr).trans hR)
      (mem_ball_pow hr hw)
  exact highOrderGainPowers hR0 l hk hl room pay ho hη

#print axioms copyBounds
#print axioms highOrderGainPowers
#print axioms highOrderGain
end Babai.Alt.Reading.Plain
end
