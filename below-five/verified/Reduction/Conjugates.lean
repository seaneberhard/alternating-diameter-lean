import Reduction.Paths

noncomputable section -- Babai.FixedInter
/-! Intersections with the preimage of a set under a pair law. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

def intersect (P F : Finset (Fin n)) (v : A n) := P.filter fun x => v.val x ∈ F

@[simp] lemma mem_intersect : x ∈ intersect P F v ↔ x ∈ P ∧ v.val x ∈ F := mem_filter

namespace Kernel
variable (u : Kernel μ D q)
include u

lemma hits (hx : x ∈ D) (hf : F ⊆ D) :
    (1-(q^14)⁻¹)*(F.card/(D.card:ℝ)) ≤ μ.prob (fun v => v.val x ∈ F) := by
  rw [Spread.mem_prob,mul_div_assoc',mul_comm _ (F.card:ℝ),mul_div_assoc,←nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun y hy => u.lower _ hx _ (hf hy)

lemma two (hx : x ∈ D) (hy : y ∈ D) (xy : x ≠ y) (F : Finset (Fin n)) :
    μ.prob (fun v => v.val x ∈ F ∧ v.val y ∈ F) ≤
      (1+(q^14)⁻¹)*(F.card/(D.card:ℝ))^2 := by
  apply (μ.union_bound (F ×ˢ F) (fun a v => v.val x = a.1 ∧ v.val y = a.2)
    (fun v _ h => ⟨(v.val x,v.val y),mem_product.mpr h,rfl,rfl⟩)
    (fun _ _ => u.pair x hx y hy xy _ _)).trans
  rw [card_product,Nat.cast_mul,←sq,div_pow,mul_div_assoc',mul_div_assoc',mul_comm]

lemma typical (t : Size n q) (hp : P ⊆ D) (hf : F ⊆ D)
    (hc : q^14 ≤ P.card*(F.card/(D.card:ℝ))) :
    μ.prob (fun v => P.card*(F.card/(D.card:ℝ))/20 ≤
      |((intersect P F v).card:ℝ)-P.card*(F.card/(D.card:ℝ))|) ≤ 1/100 := by
  have h := t.pos
  have b : 1 ≤ (q^14)⁻¹*(P.card*(F.card/(D.card:ℝ))) :=
    (one_le_inv_mul₀ (pow_pos h _)).mpr hc
  refine (Law.concentrated (P:=fun i (v : A n) => v.val i ∈ F)
    (by positivity) (t.small _) (by positivity) b
    (fun _ a => u.hits (hp a) hf) (fun _ a _ c d => u.two (hp a) (hp c) d F)).trans ?_
  linarith only [t.tiny (by decide : 0 < 14)]

lemma other (t : Size n q) (hx : x ∈ D) (hy : y ∈ D) (xy : x ≠ y) (g : A n) :
    μ.prob (fun v => Many.turn g v.val x = y) ≤ 2/(D.card:ℝ) := by
  have h : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  refine (μ.union_bound D (fun a v => v.val x = a ∧ v.val y = g.val a)
    (fun v hv e => ⟨_,u.keeps _ hv x hx,rfl,(Many.turn_apply.mp e).symm⟩)
    (fun _ _ => u.pair x hx y hy xy _ _)).trans ?_
  field_simp
  rw [one_div]
  linarith only [t.small 14]

end Kernel
end Babai.Alt.Blocks
end

noncomputable section -- Babai.FourColours
/-! Simultaneous fixed labels for two banks of two colours each. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

def common (Y : Tape n b) := univ.filter fun x => ∀ i, Y i x = x
def colour (g : A n) (v : A n) := Many.turn g v.val

@[simp] lemma common_mem {Y : Tape n b} : x ∈ common Y ↔ ∀ i, Y i x = x := by simp [common]

lemma all_four (μ : Law B) (g : A n) (E : Sym n → Prop) :
    (tapes μ (colour g) 4).prob (fun Y => ∀ i, E (Y i)) =
      (μ.prob (fun v => E (colour g v)))^4 := by
  rw [tapes_joint μ (colour g) (fun _ => E),prod_const,card_univ,Fintype.card_fin]

lemma fourth (t : Size n q) :
    1-(q^12)⁻¹ ≤ (1-(q^14)⁻¹)^4 ∧ (1+(q^14)⁻¹)^4 ≤ 1+(q^12)⁻¹ := by
  let u := (q^14)⁻¹
  have h := t.pos
  have a : 0 ≤ u := by unfold u;positivity
  have b : u ≤ 1 := t.small _
  have c : 16*u ≤ (q^12)⁻¹ := by
    unfold u
    field_simp
    linarith only [t.sliver (by decide : 0 < 2)]
  have e := mul_le_of_le_one_right a b
  have f := mul_le_of_le_one_right (mul_nonneg a a) b
  have i := mul_le_of_le_one_right (mul_nonneg (mul_nonneg a a) a) b
  change 1-(q^12)⁻¹ ≤ (1-u)^4 ∧ (1+u)^4 ≤ _
  constructor <;> linarith [sq_nonneg u,pow_nonneg a 4]

lemma common_size (t : Size n q) (u : Kernel μ univ q) (lo : q^970 ≤ ((fixed g).card:ℝ)) :
    (tapes μ (colour g) 4).prob (fun Y => ¬q^870 ≤ ((common Y).card:ℝ)) ≤ (q^10)⁻¹ := by
  let p := (fixed g).card/((univ : Finset (Fin n)).card:ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have h := t.pos
  have low : q^880 ≤ (univ : Finset (Fin n)).card*p^4 := by
    unfold p
    rw [card_univ,Fintype.card_fin]
    have np := t.large.pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right lo np.le) 4) np.le)
    rw [← t.total]
    field_simp
    exact le_of_eq (by ring)
  let P (x : Fin n) (Y : Tape n 4) := ∀ i, Y i x = x
  let ν := tapes μ (colour g) 4
  have a (x : Fin n) (hx : x ∈ univ) :
      (1-(q^12)⁻¹)*p^4 ≤ ν.prob (P x) := by
    rw [show ν.prob (P x) = _ from all_four μ g (fun v => v x = x)]
    refine (mul_le_mul_of_nonneg_right (fourth t).1 (pow_nonneg hp _)).trans ?_
    rw [←mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (t.small _)) hp)
    exact (u.hits hx (subset_univ (fixed g))).trans
      (μ.prob_mono fun _ _ e => Many.turn_apply.mpr (mem_fixed.mp e))
  have b (x : Fin n) (hx : x ∈ univ) (y : Fin n) (hy : y ∈ univ) (xy : x ≠ y) :
      ν.prob (fun Y => P x Y ∧ P y Y) ≤ (1+(q^12)⁻¹)*(p^4)^2 := by
    refine (ν.prob_mono (Q:=fun Y => ∀ i, Y i x = x ∧ Y i y = y)
      (fun Y _ e i => ⟨e.1 i,e.2 i⟩)).trans ?_
    rw [show ν.prob _ = _ from all_four μ g (fun v => v x = x ∧ v y = y)]
    have c : μ.prob (fun v => colour g v x = x ∧ colour g v y = y) ≤ (1+(q^14)⁻¹)*p^2 :=
      (μ.prob_mono (fun _ _ e => ⟨mem_fixed.mpr (Many.turn_apply.mp e.1),
        mem_fixed.mpr (Many.turn_apply.mp e.2)⟩)).trans (u.two hx hy xy (fixed g))
    apply (pow_le_pow_left₀ (μ.prob_nonneg _) c 4).trans
    rw [mul_pow,←pow_mul,mul_comm (2:ℕ) 4,pow_mul]
    exact mul_le_mul_of_nonneg_right (fourth t).2 (by positivity)
  have hc : 1 ≤ (q^12)⁻¹*((univ : Finset (Fin n)).card*p^4) :=
    (one_le_inv_mul₀ (pow_pos h _)).mpr ((pow_le_pow_right₀ t.one (by decide)).trans low)
  refine (ν.prob_mono ?_).trans ((Law.concentrated (P:=P)
    (by positivity) (t.small _) (by positivity) hc a b).trans ?_)
  · intro Y _ bad
    change _ ≤ |((common Y).card:ℝ)-_|
    apply le_trans _ (neg_le_abs _)
    linarith only [not_le.mp bad,low,t.step (by decide : 870 < 880),pow_pos h 870]
  field_simp
  linarith only [t.sliver (by decide : 0 < 2)]

end Babai.Alt.Blocks
end

noncomputable section -- Babai.ColourModel
/-! Lifting the ordinary conjugates to the path comparison. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

lemma tape_model {T : Type*} {C : Finset T} {V : T → Sym n} {κ : Law C}
    (sym : SymmetricOff P κ V) (fix : ∀ w ∈ C, Fixes P (V w))
    (size : ∀ w ∈ C, ((V w).support.card:ℝ) = N*p)
    (eq : N = (n:ℝ)-P.card) (np : 0 < N) (lo : 0 ≤ p) (hi : p ≤ 1) (b : ℕ) :
    Paths.Model (tapes κ V b) P N p := by
  refine ⟨tapes_symmetric sym _,?_,?_,eq,np,lo,hi⟩
  · intro Y hY i
    obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hY
    exact fix _ (pool_mem.mp hw i)
  intro Y hY i
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hY
  exact size _ (pool_mem.mp hw i)

lemma uniform_model (hn : 0 < (n:ℝ)) (g : A n) :
    Paths.Model (tapes (randomPerm n) (Many.turn g) 4) ∅ (n:ℝ) ((moved g).card/(n:ℝ)) := by
  apply tape_model _ (fun _ _ _ e => False.elim (notMem_empty _ e)) _ (by simp) hn
    (by positivity) ((div_le_one hn).mpr (Nat.cast_le.mpr (support_bound g)))
  · intro v _ f
    refine Eq.trans ?_ (perm_right v⁻¹ (fun w => f (Many.turn g w)))
    apply Law.congr
    intro w _
    simp only [Many.turn,mul_inv_rev,inv_inv,mul_assoc]
  intro w _
  have e := Equiv.Perm.support_conj (σ:=w⁻¹) (τ:=g.val)
  rw [inv_inv] at e
  rw [Many.turn,e,card_map,mul_div_cancel₀ _ hn.ne']

lemma compare_turn (h : TestLaw μ Subtype.val k) (hL : 2*m ≤ k) (g : A n) :
    Compared μ (colour g) (randomPerm n) (Many.turn g) m (2*precision n k) := by
  intro D hD v
  let f (w : Sym n) := bit (Agrees D v (Many.turn g w))
  have a : (D ∪ D.image v).card ≤ k := by
    have b : (D.image v).card ≤ D.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  refine h (f:=f) a ?_ (fun w => ?_)
  · intro u z e
    unfold f
    congr 1
    exact propext (forall_congr' fun x => forall_congr' fun hx => by
      rw [Many.turn_apply,Many.turn_apply,e x (mem_union_left _ hx),
        e (v x) (mem_union_right _ (mem_image_of_mem _ hx))])
  unfold f
  rw [abs_of_nonneg (bit_pos _)]
  exact bit_le _

lemma transfer_turn (t : Size n q) (h : TestLaw μ Subtype.val k) (hL : 2*m+4 ≤ k) (g : A n) :
    Transfer μ (colour g) (randomPerm n) (Many.turn g) m 4 ((n:ℝ)^4)⁻¹ := by
  refine ⟨⟨_,by unfold precision;positivity,compare_turn h (by omega) g,?_⟩⟩
  rw [Nat.cast_ofNat,precision]
  have np := t.large.pos
  have a : 8 ≤ (n:ℝ) := by linarith [t.card]
  have b := pow_le_pow_right₀ t.large.one.le (by omega : m+4+1 ≤ 10*k)
  rw [pow_succ,pow_add] at b
  field_simp
  linarith only [b,mul_le_mul_of_nonneg_left a (show 0 ≤ (n:ℝ)^m*n^4 by positivity)]

end Babai.Alt.Blocks
end

noncomputable section -- Babai.PairRates
/-! Room and error budget for the two-path argument. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

namespace Size
variable (t : Size n q)
include t

lemma negligible (i : ℕ) (hi : i ≤ 1000) : (n:ℝ)⁻¹ ≤ (q^i)⁻¹ :=
  inv_anti₀ (pow_pos t.pos _) (t.below hi)

lemma room (hl : (L:ℝ) ≤ q) : Room ((L+L+4)*2) n (q^10)⁻¹ := by
  have h := t.pos
  refine ⟨by positivity,t.small _,?_⟩
  push_cast
  rw [←t.total]
  field_simp
  linarith only [hl,t.big,t.step (by decide : 1 < 990)]

lemma few (hi : ((fixed g).card:ℝ) ≤ q^990) :
    1-(moved g).card/(n:ℝ) ≤ (q^10)⁻¹ := by
  have h := t.pos
  have np := t.large.pos
  have e : ((fixed g).card:ℝ)+(moved g).card = n := by exact_mod_cast fixed_count g
  rw [show 1-(moved g).card/(n:ℝ) = (fixed g).card/(n:ℝ) by field_simp;linarith,←t.total]
  field_simp
  exact hi

lemma first_rate (hl : (L:ℝ) ≤ q) (h : 1-p ≤ (q^10)⁻¹) :
    0 ≤ 1-2*(1-p+(q^10)⁻¹) ∧
    1-(q^8)⁻¹ ≤ 1-L*(2*(1-p+(q^10)⁻¹))-((n:ℝ)^4)⁻¹ := by
  have u := t.pos
  have d := t.tiny (by decide : 0 < 10)
  refine ⟨by linarith,?_⟩
  have a : ((n:ℝ)^4)⁻¹ ≤ (q^10)⁻¹ :=
    (inv_anti₀ t.large.pos (le_self_pow₀ t.large.one.le (by decide))).trans
      (t.negligible _ (by decide))
  have b : (4*q+1)*(q^10)⁻¹ ≤ (q^8)⁻¹ := by
    field_simp
    linarith only [t.big,t.step (by decide : 1 < 2)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) L),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ (q^10)⁻¹ by positivity),a,b]

lemma second_rate (hl : (n:ℝ)^10 ≤ 2^L) :
    (n:ℝ)^2 * ((single n (q^10)⁻¹)^2 + ((2:ℝ)^L)⁻¹ + ((n:ℝ)^4)⁻¹) ≤ 1+(q^8)⁻¹ := by
  have h := t.pos
  have np := t.large.pos
  have e := t.negligible 10 (by decide)
  have a : (n:ℝ)^2 * ((2:ℝ)^L)⁻¹ ≤ (n:ℝ)⁻¹ := by
    field_simp
    exact (pow_le_pow_right₀ t.large.one.le (by decide : 3 ≤ 10)).trans hl
  have b : (n:ℝ)^2 * ((n:ℝ)^4)⁻¹ ≤ (n:ℝ)⁻¹ := by field_simp; exact t.large.one.le
  have c : 5*(q^10)⁻¹ ≤ (q^8)⁻¹ := by
    field_simp
    linarith only [t.sliver (by decide : 0 < 2)]
  have d : ((q^10)⁻¹)^2 ≤ (q^10)⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) (t.small _)
  rw [mul_add,mul_add,single,div_pow,mul_div_cancel₀ _ (pow_pos np _).ne']
  linarith only [a,b,c,d,e]

lemma margin {l v : ℝ} (hv : (n:ℝ)^2 * v ≤ 1+(q^8)⁻¹) (hl : l ≤ (q^10)⁻¹) :
    (1-(q^6)⁻¹)*(n:ℝ)^2*v+l < (1-(q^8)⁻¹)^2 := by
  have h := t.pos
  have a := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (t.small 6))
  have b : 5*(q^8)⁻¹ < (q^6)⁻¹ := by
    field_simp
    linarith only [t.sliver (by decide : 0 < 2)]
  have c := inv_anti₀ (pow_pos h 8) (pow_le_pow_right₀ t.one (by decide : 8 ≤ 10))
  linarith only [a,b,c,hl,sq_nonneg ((q^8)⁻¹),show 0 < (q^8)⁻¹ by positivity,
    show 0 ≤ (q^6)⁻¹*(q^8)⁻¹ by positivity]

end Size
end Babai.Alt.Blocks
end

noncomputable section -- Babai.PairPaths
/-! A choice of four short conjugates simultaneously achieves the
pair endpoint and fixed letter targets. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

def back (v g : A n) := v⁻¹ * g * v

lemma back_length (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : v ∈ ball S r) (hg : g ∈ ball S s) :
    back v g ∈ ball S (s+2*r) := by
  simpa only [inv_inv,back] using conjugate_length hs hr hg (mem_ball_inv hv)

lemma back_at : (back v g).val x = y ↔ g.val (v.val x) = v.val y := Many.turn_apply

@[simp] lemma back_fixed : x ∈ fixed (back v g) ↔ v.val x ∈ fixed g := by
  rw [mem_fixed,mem_fixed,back_at]

@[simp] lemma back_card (v g : A n) : (fixed (back v g)).card = (fixed g).card := by
  rw [show fixed (back v g) = Many.back (fixed g) v.val by
    ext x; rw [back_fixed,Many.back_mem]]
  exact renamed_card _ _

lemma pair_paths (t : Size n q) (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (lo : q^970 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) (X : Tuples n 2) :
    ∃ (w : Fin 4 → A n) (L : ℕ), (∀ i, w i ∈ B) ∧
      q^870 ≤ ((common (produce (colour g) w)).card:ℝ) ∧
      (1-(q^6)⁻¹)*(n:ℝ)^2 < ((endpoints (a:=2) X L (produce (colour g) w)).card:ℝ) := by
  obtain ⟨L,le,small,length⟩ := t.steps
  have k := t.large.room (le_refl _)
  have z := t.large.start_low
  have a := common_size t (t.exact_kernel law k (by omega)) lo
  have cmp := transfer_turn (m:=(L+L)*2) t (test_law law k) (by omega) g
  have b := t.first_rate small (t.few hi)
  obtain ⟨f,c⟩ := pair_estimate (X:=X) (uniform_model t.large.pos g)
    (t.room small) cmp (by decide : 0 < 2) (by omega) (by simp) le_rfl le_rfl b.1
  have d := (mul_le_mul_of_nonneg_left c (sq_nonneg (n:ℝ))).trans (t.second_rate length)
  obtain ⟨Y,hy,hm,he⟩ := many_endpoints
    (Good:=fun Y => q^870 ≤ ((common Y).card:ℝ))
    (sub_nonneg.mpr (t.small 8)) (mul_nonneg (sub_nonneg.mpr (t.small 6)) (sq_nonneg _))
    (b.2.trans f) (t.margin d a)
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hy
  exact ⟨w,L,pool_mem.mp hw,hm,he⟩

end Babai.Alt.Blocks
end

noncomputable section -- Babai.SquareDown
/-! Reduce a very large fixed set by comparing two conjugates. -/

namespace Babai.Law
variable {T : Type*} {D : Finset T} (μ : Law D) {P Q R : T → Prop} {a b c : ℝ}

lemma prob_or (P Q : T → Prop) :
    μ.prob (fun x => P x ∨ Q x) ≤ μ.prob P + μ.prob Q := μ.split_le fun _ _ => id

lemma avoid_two (p : μ.prob P ≤ a) (q : μ.prob Q ≤ b) (h : a+b < 1) :
    ∃ x ∈ D, ¬P x ∧ ¬Q x := by
  obtain ⟨x,hx,z⟩ := μ.avoid ((μ.prob_or P Q).trans_lt ((add_le_add p q).trans_lt h))
  exact ⟨x,hx,not_or.mp z⟩

lemma avoid_three (p : μ.prob P ≤ a) (q : μ.prob Q ≤ b) (r : μ.prob R ≤ c) (h : a+(b+c) < 1) :
    ∃ x ∈ D, ¬P x ∧ ¬Q x ∧ ¬R x := by
  obtain ⟨x,hx,u,v⟩ := μ.avoid_two p ((μ.prob_or Q R).trans (add_le_add q r)) h
  exact ⟨x,hx,u,not_or.mp v⟩

end Babai.Law

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

def lowerWord (g v : A n) := g⁻¹ * back v g
def extra (g v : A n) := (moved g).filter fun x => (back v g).val x = g.val x

lemma split_count (g v : A n) :
    (fixed (lowerWord g v)).card =
      (intersect (fixed g) (fixed g) v).card + (extra g v).card := by
  have a : fixed (lowerWord g v) = intersect (fixed g) (fixed g) v ∪ extra g v := by
    ext x
    rw [mem_fixed,mem_union,mem_intersect,extra,mem_filter,mem_fixed,←back_fixed,
      mem_fixed,Equiv.Perm.mem_support]
    change g.val.symm ((back v g).val x) = x ↔ _
    rw [Equiv.symm_apply_eq]
    by_cases h : g.val x = x <;> simp [h]
  rw [a,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hx he =>
    (mem_compl.mp (mem_intersect.mp hx).1) (mem_filter.mp he).1

lemma extra_bound (t : Size n q) (u : Kernel μ univ q) (g : A n) :
    μ.mean (fun v => ((extra g v).card:ℝ)) ≤ 2 := by
  have np := t.large.pos
  unfold extra
  rw [μ.mean_count (moved g) (fun x v => (back v g).val x = g.val x)]
  refine le_trans (b:=(moved g).card*(2/(n:ℝ))) ?_ ?_
  · rw [←nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    have a := u.other t (mem_univ x) (mem_univ (g.val x)) (Equiv.Perm.mem_support.mp hx).symm g
    rw [card_univ,Fintype.card_fin] at a
    exact a
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (support_bound g))
    (by positivity : 0 ≤ 2/(n:ℝ))).trans_eq (mul_div_cancel₀ _ np.ne')

lemma falls (t : Size n q) (u : Kernel μ univ q)
    (lo : q^990 ≤ ((fixed g).card:ℝ)) (hi : n < 4*(moved g).card) :
    ∃ v ∈ B, q^970 ≤ ((fixed (lowerWord g v)).card:ℝ) ∧
      6*((fixed (lowerWord g v)).card:ℝ) ≤ 5*(fixed g).card := by
  have h := t.pos
  have np := t.large.pos
  let f := ((fixed g).card:ℝ)
  let c := f*(f/n)
  have s : q^980 ≤ c := by
    unfold c
    refine le_trans ?_ (mul_le_mul lo (div_le_div_of_nonneg_right lo np.le)
      (by positivity) (by positivity))
    rw [← t.total]
    field_simp
    exact le_of_eq (by ring)
  have e : c ≤ 3*f/4 := by
    have a : 4*(fixed g).card ≤ 3*n := by have := fixed_count g; omega
    have b : 4*f ≤ 3*n := by unfold f; exact_mod_cast a
    have d : 0 ≤ f := by unfold f; positivity
    unfold c
    field_simp
    nlinarith
  have b := u.typical t (subset_univ (fixed g)) (subset_univ (fixed g))
  rw [card_univ,Fintype.card_fin] at b
  have d := b ((pow_le_pow_right₀ t.one (by decide : 14 ≤ 980)).trans s)
  have a : μ.prob (fun v => 100 ≤ ((extra g v).card:ℝ)) ≤ 1/50 := by
    have e := (μ.markov (P:=fun v => 100 ≤ ((extra g v).card:ℝ)) (r:=100)
      (f:=fun v => ((extra g v).card:ℝ)) (fun _ _ => by positivity) (fun _ _ => id)).trans
        (extra_bound t u g)
    linarith only [e]
  obtain ⟨v,hv,h1,h2⟩ := μ.avoid_two d a (by norm_num)
  refine ⟨v,hv,?_⟩
  rw [split_count,Nat.cast_add]
  have v1 := abs_lt.mp (lt_of_not_ge h1)
  have v2 := lt_of_not_ge h2
  constructor
  · linarith only [v1.1,s,t.step (by decide : 970 < 980),pow_pos h 970,
      Nat.cast_nonneg (α:=ℝ) (extra g v).card]
  linarith only [v1.2,v2,e,lo,t.sliver (by decide : 0 < 990)]

end Babai.Alt.Blocks
end

noncomputable section -- Babai.Matching
/-! Disjoint endpoint pairs and a bound for prescribed simultaneous matches. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {G : Type*} {B : Finset G} {μ : Law B} {σ : G → A n}
    {ε : ℝ} {q t m H : ℕ} {T D : Finset (Fin n)}

open Finset
variable {f g : Perm (Fin n)} {U : Finset (Fin n)} {R : Finset (Fin n × Fin n)}

def Uncrossed (f g : Perm (Fin n)) (U : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, f x ≠ g y

lemma uncross (h : ∀ x ∈ T, f x ≠ g x) (hc : 3*q ≤ T.card) :
    ∃ U ⊆ T, U.card = q ∧ Uncrossed f g U := by
  induction q generalizing T with
  | zero => exact ⟨∅,empty_subset _,card_empty,fun _ hx => (notMem_empty _ hx).elim⟩
  | succ q ih =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    let D : Finset (Fin n) := {x,f.symm (g x),g.symm (f x)}
    have hd : D.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
    have hb : T.card ≤ (T \ D).card + D.card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      exact fun y hy => mem_union.mpr (or_iff_not_imp_right.mpr (fun hn =>
        mem_sdiff.mpr ⟨hy,hn⟩))
    obtain ⟨V,hV,hv,hsep⟩ := ih (T:=T \ D) (fun y hy => h y (mem_sdiff.mp hy).1) (by omega)
    have he (y) (hy : y ∈ V) : y ∉ D := (mem_sdiff.mp (hV hy)).2
    have hx' : x ∉ V := fun hy => he x hy (mem_insert_self _ _)
    refine ⟨insert x V,insert_subset hx (hV.trans sdiff_subset),by rw [card_insert_of_notMem hx',hv],?_⟩
    intro y hy z hz
    rcases mem_insert.mp hy with h1|hY <;> rcases mem_insert.mp hz with h2|hZ
    all_goals try subst y
    all_goals try subst z
    · exact h _ hx
    · intro e
      apply he z hZ
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (g.eq_symm_apply.mpr e.symm)))
    · intro e
      apply he y hY
      exact mem_insert_of_mem (mem_insert.mpr (.inl (f.eq_symm_apply.mpr e)))
    exact hsep y hY z hZ

def Uncrossed.endpoints (h : Uncrossed f g U) : (Bool × ↥U) ↪ Fin n where
  toFun i := if i.1 then f i.2 else g i.2
  inj' := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    cases a <;> cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at e
    · rw [Subtype.ext (g.injective e)]
    · exact (h _ y.property _ x.property e.symm).elim
    · exact (h _ x.property _ y.property e).elim
    rw [Subtype.ext (f.injective e)]

lemma paired_images {e : Bool × ↥U ≃ Fin (2*q)}
    (R : Finset (Fin n × Fin n)) (hu : U.card = q) :
    (univ.filter fun a : Tuples n (2*q) =>
      ∀ i : ↥U, (a (e (true,i)),a (e (false,i))) ∈ R).card ≤ R.card^q := by
  let D := univ.filter fun a : Tuples n (2*q) =>
    ∀ i : ↥U, (a (e (true,i)),a (e (false,i))) ∈ R
  let map : ↥D → ↥U → ↥R :=
    fun a i => ⟨_,(mem_filter.mp a.property).2 i⟩
  have hi : Function.Injective map := by
    intro a b h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    obtain ⟨⟨s,j⟩,rfl⟩ := e.surjective i
    have he := congrArg Subtype.val (congrFun h j)
    cases s
    · exact congrArg Prod.snd he
    exact congrArg Prod.fst he
  simpa only [Fintype.card_coe,Fintype.card_fun,hu,D] using Fintype.card_le_of_injective map hi

def matched (σ : G → A n) (f g : Perm (Fin n)) (R : Finset (Fin n × Fin n))
    (U : Finset (Fin n)) (v : G) :=
  ∀ x ∈ U, ((σ v).val (f x),(σ v).val (g x)) ∈ R

theorem Spread.matches (h : Spread μ σ k ε) (he : 0 ≤ ε) (hk : 2*q ≤ k)
    (hu : U.card = q) (hg : Uncrossed f g U) (R : Finset (Fin n × Fin n)) :
    μ.prob (matched σ f g R U) ≤ (R.card:ℝ)^q*((1+ε)*(n.descFactorial (2*q):ℝ)⁻¹) := by
  let e := Fintype.equivFinOfCardEq (α:=Bool × ↥U) (show Fintype.card _ = 2*q by simp [hu])
  let a := e.symm.toEmbedding.trans hg.endpoints
  let Y := univ.filter fun b : Tuples n (2*q) =>
    ∀ i : ↥U, (b (e (true,i)),b (e (false,i))) ∈ R
  have hy : (Y.card:ℝ) ≤ (R.card:ℝ)^q := by exact_mod_cast paired_images (e:=e) R hu
  refine le_trans (μ.prob_mono (Q:=fun v => σ v • a ∈ Y) ?_)
    ((h.set_upper hk a Y).trans (mul_le_mul_of_nonneg_right hy (by positivity)))
  intro v _ hv
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  change ((σ v).val (hg.endpoints (e.symm (e (true,i)))),
          (σ v).val (hg.endpoints (e.symm (e (false,i))))) ∈ R
  rw [e.symm_apply_apply,e.symm_apply_apply]
  exact hv _ i.property

end Babai.Alt
end

noncomputable section -- Babai.FalseHits
/-! A single tail inequality for both false coincidences and false colour matches. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {G : Type*} {B : Finset G} {μ : Law B} {σ : G → A n}
    {ε : ℝ} {q t m H : ℕ} {T D : Finset (Fin n)}

open Finset

structure Scales (n m t q : ℕ) : Prop where
  large : 1000000 ≤ n
  many : 1000000 ≤ m
  rare : 10000*m ≤ n
  repeats : 100000 ≤ q
  room : 4*q ≤ n
  logarithmic : log (n:ℝ) ≤ (q:ℝ)
  below : 100*q*n ≤ t*m
  above : t*m ≤ 101*q*n

lemma q_choose (q t : ℕ) : (q:ℝ)^q * t.choose q ≤ (3*(t:ℝ))^q := by
  have hq := Real.pow_div_factorial_le_exp q (by positivity) q
  have h3 : exp (q:ℝ) ≤ 3^q := by
    rw [← Real.exp_log (pow_pos (show (0:ℝ) < 3 by norm_num) q),Real.log_pow]
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_right (Nat.cast_nonneg _) log_three)
  apply (mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div q t)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) q) q)).trans
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (hq.trans h3) (pow_nonneg (Nat.cast_nonneg t) q))

lemma falling_pairs (h : 4*q ≤ n) :
    (((n:ℝ)/2)^2)^q ≤ (n.descFactorial (2*q):ℝ) := by
  rw [← pow_mul]
  have ht : (n:ℝ) ≤ 2*((n+1-2*q:ℕ):ℝ) := by
    exact_mod_cast (by omega : n ≤ 2*(n+1-2*q))
  apply le_trans (pow_le_pow_left₀ (by positivity) (by linarith : (n:ℝ)/2 ≤ ((n+1-2*q:ℕ):ℝ)) _)
  exact_mod_cast Nat.pow_sub_le_descFactorial n (2*q)

namespace Scales
variable (sc : Scales n m t q)
include sc

lemma n_pos : 0 < n := lt_of_lt_of_le (by decide) sc.large
lemma q_pos : 0 < q := lt_of_lt_of_le (by decide) sc.repeats
lemma m_pos : 0 < m := lt_of_lt_of_le (by decide) sc.many
lemma n_pow : (n:ℝ) ≤ 3^q := by
  have hn := sc.n_pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
  exact sc.logarithmic.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) log_three)

lemma base_bound {j : ℕ} (hj : 1000000*j ≤ n*m) :
    27 * (3*(t:ℝ)*j) ≤ (q:ℝ)*((n:ℝ)/2)^2 := by
  have hm := sc.m_pos
  have ht : (t:ℝ)*m ≤ 101*q*n := by exact_mod_cast sc.above
  have hr : 1000000*(j:ℝ) ≤ (n:ℝ)*m := by exact_mod_cast hj
  have hb := (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) t)).trans
    (show (t:ℝ)*(n*m) ≤ n*(101*q*n) by
      rw [show (t:ℝ)*(n*m) = (n:ℝ)*(t*m) by ring]
      exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n))
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) by positivity)
  nlinarith only [hb,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t)
    (Nat.cast_nonneg (α:=ℝ) j)) (Nat.cast_nonneg (α:=ℝ) m)]

lemma chance {j : ℕ} (hj : 1000000*j ≤ n*m) (he : ε ≤ 1) :
    (t.choose q:ℝ) * ((j:ℝ)^q*((1+ε)*(n.descFactorial (2*q):ℝ)⁻¹)) ≤ 1/(n:ℝ)^2 := by
  have hn := sc.n_pos
  have hq := sc.q_pos
  have hd : 0 < (n.descFactorial (2*q):ℝ) :=
    lt_of_lt_of_le (by positivity) (falling_pairs sc.room)
  have h27 : (1+ε)*(n:ℝ)^2 ≤ 27^q := by
    have h3 : (1+ε) ≤ 3^q := by
      have hh : (1000000:ℝ) ≤ n := by exact_mod_cast sc.large
      exact le_trans (by linarith) sc.n_pow
    apply (mul_le_mul h3 (pow_le_pow_left₀ (by positivity) sc.n_pow 2)
      (by positivity) (by positivity)).trans
    rw [← pow_succ',← pow_mul,Nat.mul_comm q,pow_mul]
    norm_num
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2),← mul_assoc,← mul_assoc,
    mul_right_comm _ ((n.descFactorial (2*q):ℝ)⁻¹),← div_eq_mul_inv,div_le_iff₀ hd,one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ)^q by positivity)
  calc
    _ = ((1+ε)*(n:ℝ)^2)*(((q:ℝ)^q * t.choose q) * (j:ℝ)^q) := by ring
    _ ≤ 27^q*((3*(t:ℝ))^q * (j:ℝ)^q) :=
      mul_le_mul h27 (mul_le_mul_of_nonneg_right (q_choose q t) (by positivity))
        (by positivity) (by positivity)
    _ = (27*(3*(t:ℝ)*j))^q := by simp only [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (sc.base_bound hj) q
    _ ≤ (q:ℝ)^q * (n.descFactorial (2*q):ℝ) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (falling_pairs sc.room) (by positivity)

end Scales

def matchesOn (T : Finset (Fin n)) (R : Finset (Fin n × Fin n))
    (f g : Perm (Fin n)) (v : A n) :=
  T.filter fun x => f x ≠ g x ∧ (v.val (f x),v.val (g x)) ∈ R

lemma matches_subset {f g : Perm (Fin n)} {R : Finset (Fin n × Fin n)}
    (h : 3*q ≤ (matchesOn T R f g v).card) :
    ∃ U ∈ T.powersetCard q, Uncrossed f g U ∧
      ∀ x ∈ U, (v.val (f x),v.val (g x)) ∈ R := by
  obtain ⟨U,hU,hc,he⟩ := uncross (f:=f) (g:=g) (fun _ hx => (mem_filter.mp hx).2.1) h
  exact ⟨U,mem_powersetCard.mpr ⟨hU.trans (filter_subset _ _),hc⟩,he,
    fun x hx => (mem_filter.mp (hU hx)).2.2⟩

theorem Spread.few_matches (h : Spread μ σ k ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hk : 2*q ≤ k) (sc : Scales n m t q) (ht : T.card = t)
    (f g : Perm (Fin n)) {R : Finset (Fin n × Fin n)} (hR : 1000000*R.card ≤ n*m) :
    μ.prob (fun a => 3*q ≤ (matchesOn T R f g (σ a)).card) ≤ 1/(n:ℝ)^2 := by
  classical
  let D := (T.powersetCard q).filter (Uncrossed f g)
  have hc : (D.card:ℝ) ≤ (t.choose q:ℝ) := by
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset _ _)).trans (by rw [card_powersetCard,ht])
  apply le_trans _ (sc.chance hR he')
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  refine μ.union_bound D (matched σ f g R) ?_ ?_
  · intro a _ ha
    obtain ⟨U,hU,hg,hm⟩ := matches_subset ha
    exact ⟨U,mem_filter.mpr ⟨hU,hg⟩,hm⟩
  intro U hU
  obtain ⟨hu,hg⟩ := mem_filter.mp hU
  exact h.matches he hk (mem_powersetCard.mp hu).2 hg R

end Babai.Alt
end

noncomputable section -- Babai.Coverage
/-! The correct image of a set meets a random translate of a large fixed set often. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {G : Type*} {B : Finset G} {μ : Law B} {σ : G → A n}
    {ε : ℝ} {q t m H : ℕ} {T D : Finset (Fin n)}

open Finset

def hits (T D : Finset (Fin n)) (f : Perm (Fin n)) (a : A n) :=
  T.filter fun x => a.val (f x) ∈ D

lemma hit_factor {x : ℝ} (hn : 1000000 ≤ (n:ℝ)) (hε : ε ≤ (n:ℝ)⁻¹)
    :
    x^2*((1+ε)*(n.descFactorial 2:ℝ)⁻¹) ≤ 10001/10000*(x/n)^2 := by
  have hn' : 1 ≤ n := by exact_mod_cast (by linarith : (1:ℝ) ≤ n)
  have hn0 := show (0:ℝ) < n by linarith
  have he : ε * n ≤ 1 := by rwa [← le_div_iff₀ hn0,one_div]
  rw [show (n.descFactorial 2:ℝ) = ((n:ℝ)-1)*n by
        rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn']
        simp,div_pow,div_eq_mul_inv (x^2),mul_left_comm (10001/10000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith only [hn,mul_le_mul_of_nonneg_right he hn0.le,
    mul_le_mul_of_nonneg_right hn hn0.le]

namespace Spread
variable (h : Spread μ σ k ε)
include h

lemma first_lower (hk : 1 ≤ k) (T D : Finset (Fin n)) (f : Perm (Fin n)) :
    (1-ε)*(T.card*D.card/(n:ℝ)) ≤ μ.mean (fun g => ((hits T D f (σ g)).card:ℝ)) := by
  unfold hits
  rw [μ.mean_count T (fun x g => (σ g).val (f x) ∈ D)]
  apply le_trans _ (sum_le_sum (s:=T) fun x _ => h.hits_lower hk (f x) D)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma first_upper (hk : 1 ≤ k) (T D : Finset (Fin n)) (f : Perm (Fin n)) :
    μ.mean (fun g => ((hits T D f (σ g)).card:ℝ)) ≤ (1+ε)*(T.card*D.card/(n:ℝ)) := by
  unfold hits
  rw [μ.mean_count T (fun x g => (σ g).val (f x) ∈ D)]
  apply le_trans (sum_le_sum (s:=T) fun x _ => h.hits_upper hk (f x) D)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma second_upper (hk : 2 ≤ k) (he : 0 ≤ ε) (T D : Finset (Fin n)) (f : Perm (Fin n)) :
    μ.mean (fun g => ((hits T D f (σ g)).card:ℝ)^2) ≤
    (1+ε)*(T.card*D.card/(n:ℝ)) +
      ((T.card:ℝ)*D.card)^2*((1+ε)*(n.descFactorial 2:ℝ)⁻¹) := by
  have hs := μ.second_count T (fun x g => (σ g).val (f x) ∈ D)
    (r:=(D.card:ℝ)^2 * ((1+ε)*(n.descFactorial 2:ℝ)⁻¹)) (by positivity)
    (fun _ _ _ _ hxy => h.two_upper hk he (f.injective.ne hxy) D)
  apply hs.trans
  rw [mul_pow,mul_assoc ((T.card:ℝ)^2)]
  exact add_le_add_left (h.first_upper (by omega) T D f) _

lemma few_hits (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε ≤ (n:ℝ)⁻¹)
    (hn : 1000000 ≤ n) (f : Perm (Fin n))
    (ha : 10000 ≤ T.card*D.card/(n:ℝ)) :
    μ.prob (fun g => ((hits T D f (σ g)).card:ℝ) ≤ T.card*D.card/(n:ℝ)/2) ≤ 1/100 := by
  have hn' : 1000000 ≤ (n:ℝ) := by exact_mod_cast hn
  have herr : ε ≤ 1/10000 := by
    apply he'.trans
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp : 0 < T.card*D.card/(n:ℝ) := by linarith
  apply μ.half_bound _ hp
  · exact (mul_le_mul_of_nonneg_right (by linarith : 9999/10000 ≤ 1-ε) hp.le).trans
      (h.first_lower (by omega) T D f)
  refine (h.second_upper hk he _ _ f).trans ?_
  have hb := hit_factor (x:=(T.card:ℝ)*D.card) hn' he'
  generalize (T.card:ℝ)*D.card/n = a at *
  nlinarith [mul_le_mul_of_nonneg_right herr hp.le]

theorem enough_hits (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε ≤ (n:ℝ)⁻¹)
    (sc : Scales n m t q) (ht : T.card = t) (hd : D.card = m) (f : Perm (Fin n)) :
    μ.prob (fun g => (hits T D f (σ g)).card < 20*q) ≤ 1/100 := by
  have hn := sc.n_pos
  have hq : 100000 ≤ (q:ℝ) := by exact_mod_cast sc.repeats
  have ha : 100*q ≤ T.card*D.card/(n:ℝ) := by
    rw [ht,hd,le_div_iff₀ (by positivity)]
    exact_mod_cast sc.below
  refine le_trans (μ.prob_mono ?_) (h.few_hits (T:=T) (D:=D) hk he he' sc.large f (by linarith))
  intro g _ hg
  have hg' : ((hits T D f (σ g)).card:ℝ) < 20*q := by exact_mod_cast hg
  linarith

theorem few_losses (hk : 1 ≤ k) (he' : ε ≤ 1)
    (hn : 0 < n) (hd : 10000*D.card ≤ n) (ht : 0 < T.card) (f : Perm (Fin n)) :
    μ.prob (fun g => T.card ≤ 2*(hits T D f (σ g)).card) ≤ 1/1000 := by
  apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ)/2 by positivity)
  refine le_trans (μ.markov (f:=fun g => ((hits T D f (σ g)).card:ℝ)) (fun _ _ => by positivity)
    (fun g _ hg => ?_)) ((h.first_upper hk T D f).trans ?_)
  · have h' : (T.card:ℝ) ≤ 2*(hits T D f (σ g)).card := by exact_mod_cast hg
    linarith
  have hd' : 10000*(D.card:ℝ) ≤ n := by exact_mod_cast hd
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) T.card),
    mul_le_mul_of_nonneg_right he' (show (0:ℝ) ≤ T.card*D.card by positivity),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) T.card) (Nat.cast_nonneg (α:=ℝ) D.card)]

end Spread
end Babai.Alt
end
