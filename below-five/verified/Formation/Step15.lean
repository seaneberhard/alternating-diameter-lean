import Formation.Step14
import Reduction.Conjugates

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Thirteen/FirstCount.lean -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code

namespace Diameter250.XIII

variable {n N a : ℕ} {w : A n} {S : Finset (A n)} {r : ℝ}
    {X : Type*} [MulAction (A n) X]

/-- Recording the conjugate on the left of the representative allows us to
recover the image of x with a record of length at most 6r. -/
theorem first_count (pr : Prepared S (2*r) w N) (hr : 0 ≤ r) (x : X)
    {D : Finset X} (ha : 0 < a) (ha' : a ≤ N) (hc : w^a ∈ ball S r)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, (w^a) • y = y) :
    (ball S r).card * D.card ≤
      (commuters S (12*r) w).card * rootFactor n * (ball S (6*r)).card := by
  classical
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  let P := (ball S r) ×ˢ D
  let t (p : A n × X) := σ (p.1 • x)
  let W (p : A n × X) := σ p.2 * p.1⁻¹
  let H (p : A n × X) := (W p)⁻¹ * w^a * W p
  let Z (p : A n × X) := H p * t p
  have len (p) (hp : p ∈ P) : W p ∈ ball S (2*r) := by
    rw [show 2*r = r+r by ring]
    exact mem_ball_mul hr hr (hσ _) (mem_ball_inv (Finset.mem_product.mp hp).1)
  have et (p) (hp : p ∈ P) : t p • x = p.1 • x :=
    es _ (mem_reachable.mpr ⟨_,(Finset.mem_product.mp hp).1,rfl⟩)
  have ew (p) (hp : p ∈ P) : W p • (p.1 • x) = p.2 := by
    simp only [W,mul_smul,inv_smul_smul]
    exact es _ (hD (Finset.mem_product.mp hp).2)
  have ez (p) (hp : p ∈ P) : Z p • x = p.1 • x := by
    simp only [Z,H,mul_smul,et p hp,ew p hp,hfix _ (Finset.mem_product.mp hp).2]
    rw [← ew p hp,inv_smul_smul]
  have same {p q : A n × X} (hp : p ∈ P) (hq : q ∈ P) (e : Z p = Z q) :
      p.1 • x = q.1 • x :=
    (ez p hp).symm.trans <| (congrArg (fun g : A n => g • x) e).trans (ez q hq)
  have hz (p) (hp : p ∈ P) : Z p ∈ ball S (6*r) := by
    rw [show 6*r = (2*r + r + 2*r) + r by ring]
    exact mem_ball_mul (by positivity) hr
      (mem_ball_mul (by positivity) (by positivity)
        (mem_ball_mul (by positivity) hr (mem_ball_inv (len p hp)) hc) (len p hp)) (hσ _)
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (s:=P) (f:=Z) hz _ ?_
  intro z _
  let U := P.filter fun p => Z p = z
  change U.card ≤ _
  rw [show 12*r = 6*(2*r) by ring]
  refine pr.fibre W ha ha' (fun p hp => ball_mono (by linarith : 2*r ≤ 3*(2*r))
    (len p (Finset.mem_filter.mp hp).1)) ?_ ?_
  · intro i hi j hj he
    obtain ⟨hi,ei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,ej⟩ := Finset.mem_filter.mp hj
    have eij := same hi hj (ei.trans ej.symm)
    have ey : i.2 = j.2 := by rw [← ew i hi,← ew j hj,he,eij]
    refine Prod.ext ?_ ey
    unfold W at he
    rw [ey] at he
    simpa only [inv_inv] using congrArg (fun g : A n => g⁻¹) (mul_left_cancel he)
  intro i hi j hj
  obtain ⟨hi,ei⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,ej⟩ := Finset.mem_filter.mp hj
  have e := ei.trans ej.symm
  have ht : t i = t j := congrArg σ (same hi hj e)
  unfold Z at e
  rw [ht] at e
  exact mul_right_cancel e

end Diameter250.XIII
end
end

section
/- Faster/IterList.lean -/
/-! Counting the stabiliser at successive radii while the list stays fixed. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code Diameter250.XIII
namespace Diameter250.Faster

variable {n N a : ℕ} {w : A n} {S : Finset (A n)} {r s : ℝ}
    {X : Type*} [MulAction (A n) X]

open Classical

private def stabWords (S : Finset (A n)) (s : ℝ) (x : X) : Finset (A n) :=
  (ball S s).filter fun g => g • x = x

def stabCount (S : Finset (A n)) (s : ℝ) (x : X) : ℕ :=
  (stabWords S s x).card

private lemma mem_stabWords {g : A n} {x : X} :
    g ∈ stabWords S s x ↔ g ∈ ball S s ∧ g • x = x :=
  Finset.mem_filter

lemma stabCount_pos (S : Finset (A n)) (s : ℝ) (x : X) : 0 < stabCount S s x :=
  Finset.card_pos.mpr ⟨1,mem_stabWords.mpr ⟨one_ball _ _, one_smul _ _⟩⟩

lemma stabCount_mono (S : Finset (A n)) (x : X) (hrs : r ≤ s) :
    stabCount S r x ≤ stabCount S s x := by
  unfold stabCount
  apply Finset.card_le_card
  intro g hg
  obtain ⟨h,e⟩ := mem_stabWords.mp hg
  exact mem_stabWords.mpr ⟨ball_mono hrs h,e⟩

/-- A word is determined by its image of x and the difference from the
chosen representative of that image. -/
theorem ball_le_stab_mul (S : Finset (A n)) (hr : 0 ≤ r) (x : X) :
    (ball S r).card ≤ stabCount S (2*r) x * (reachable S x r).card := by
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  unfold stabCount
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun g : A n => ((σ (g • x))⁻¹ * g, g • x)) ?_ ?_
  · intro g hg
    have hy : g • x ∈ reachable S x r := mem_reachable.mpr ⟨g,hg,rfl⟩
    refine Finset.mem_product.mpr ⟨mem_stabWords.mpr ⟨?_,?_⟩,hy⟩
    · rw [two_mul]
      exact mem_ball_mul hr hr (mem_ball_inv (hσ _)) hg
    · rw [mul_smul]
      exact (congrArg (fun y : X => (σ (g • x))⁻¹ • y) (es _ hy).symm).trans
        (inv_smul_smul _ _)
  intro g _ k _ e
  have ey : g • x = k • x := congrArg Prod.snd e
  have eg : (σ (g • x))⁻¹ * g = (σ (k • x))⁻¹ * k := congrArg Prod.fst e
  rw [ey] at eg
  exact mul_left_cancel eg

private lemma rep_product_inj {x : X} {D : Finset X} {σ : X → A n}
    (es : ∀ y ∈ D, σ y • x = y) :
    Set.InjOn (fun p : A n × X => σ p.2 * p.1) ↑(stabWords S s x ×ˢ D) := by
  have hit (p : A n × X) (hp : p ∈ stabWords S s x ×ˢ D) :
      (σ p.2 * p.1) • x = p.2 := by
    obtain ⟨hg,hy⟩ := Finset.mem_product.mp hp
    rw [mul_smul,(mem_stabWords.mp hg).2,es _ hy]
  intro p hp q hq e
  change σ p.2 * p.1 = σ q.2 * q.1 at e
  have ey : p.2 = q.2 := (hit p hp).symm.trans
    ((congrArg (fun g : A n => g • x) e).trans (hit q hq))
  rw [ey] at e
  exact Prod.ext (mul_left_cancel e) ey

theorem stab_mul_le_ball (S : Finset (A n)) (hr : 0 ≤ r) (hs : 0 ≤ s) (x : X) :
    stabCount S s x * (reachable S x r).card ≤ (ball S (s+r)).card := by
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  unfold stabCount
  rw [← Finset.card_product,add_comm s r]
  refine Finset.card_le_card_of_injOn (fun p : A n × X => σ p.2 * p.1) ?_
    (rep_product_inj (S:=S) (s:=s) es)
  intro p hp
  exact mem_ball_mul hr hs (hσ _) (mem_stabWords.mp (Finset.mem_product.mp hp).1).1

/-- Conjugating the power by a representative times a stabilising word gives a
longer stabilising word. The fibre estimate controls the number of choices. -/
theorem stab_step (pr : Prepared S s w N) (hr : 0 ≤ r) (hrs : r ≤ s) (x : X)
    {D : Finset X} (ha : 0 < a) (ha' : a ≤ N) (hc : w^a ∈ ball S r)
    (hD : D ⊆ reachable S x r) (hfix : ∀ y ∈ D, (w^a) • y = y) :
    stabCount S s x * D.card ≤
      stabCount S (2*s+3*r) x * (commuters S (6*s) w).card * rootFactor n := by
  obtain ⟨σ,hσ,es⟩ := representatives S r x
  let P := stabWords S s x ×ˢ D
  let W (p : A n × X) := σ p.2 * p.1
  let Z (p : A n × X) := (W p)⁻¹ * w^a * W p
  have hs := pr.pos
  have len (p) (hp : p ∈ P) : W p ∈ ball S (r+s) :=
    mem_ball_mul hr hs (hσ _) (mem_stabWords.mp (Finset.mem_product.mp hp).1).1
  have inj : Set.InjOn W ↑P :=
    rep_product_inj (S:=S) (s:=s) (x:=x) (D:=D) (σ:=σ) (fun y hy => es y (hD hy))
  have hz (p) (hp : p ∈ P) : Z p ∈ stabWords S (2*s+3*r) x := by
    refine mem_stabWords.mpr ⟨?_,?_⟩
    · rw [show 2*s+3*r = (r+s)+r+(r+s) by ring]
      exact mem_ball_mul (by positivity) (by positivity)
        (mem_ball_mul (by positivity) hr (mem_ball_inv (len p hp)) hc) (len p hp)
    obtain ⟨hg,hy⟩ := Finset.mem_product.mp hp
    have ey : W p • x = p.2 := by
      change (σ p.2 * p.1) • x = p.2
      rw [mul_smul,(mem_stabWords.mp hg).2,es _ (hD hy)]
    change ((W p)⁻¹ * w^a * W p) • x = x
    rw [mul_smul,mul_smul,ey,hfix _ hy,← ey,inv_smul_smul]
  rw [Nat.mul_assoc (stabCount S (2*s+3*r) x),Nat.mul_comm (stabCount S (2*s+3*r) x)]
  unfold stabCount
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (s:=P) (f:=Z) hz _ ?_
  intro z _
  refine pr.fibre W ha ha' ?_ ?_ ?_
  · intro p hp
    exact ball_mono (by linarith : r+s ≤ 3*s) (len p (Finset.mem_filter.mp hp).1)
  · intro p hp q hq e
    exact inj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 e
  intro p hp q hq
  exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm

end Diameter250.Faster
end
end

section
/- Improved/Palette.lean -/
/-!
# Period classes after the short preliminary power
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n a p N m t D H M : ℕ} {w u v : A n} {x : Fin n}

structure Palette (w : A n) (N m : ℕ) : Prop where
  enough : n ≤ N
  balanced : Balanced w
  nontriv : ∀ a : ℕ, 0 < a → a ≤ N → w^a ≠ 1
  maximum : ∀ a : ℕ, 0 < a → a ≤ N → (fixed (w^a)).card ≤ m
  witness : ∃ a : ℕ, 0 < a ∧ a ≤ N ∧ (fixed (w^a)).card = m

lemma palette_exists (h : Balanced w) (hen : n ≤ N) (hn : 0 < n)
    (hp : ∀ a : ℕ, 0 < a → a ≤ N → w^a ≠ 1) :
    ∃ m, Palette w N m := by
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (Finset.Icc 1 N)
    (fun a => (fixed (w^a)).card) (Finset.nonempty_Icc.mpr (hn.trans_le hen))
  obtain ⟨ha,ha'⟩ := Finset.mem_Icc.mp ha
  exact ⟨_,hen,h,hp,fun b hb hb' => hmax b (Finset.mem_Icc.mpr ⟨hb,hb'⟩),a,ha,ha',rfl⟩

namespace Palette
variable (h : Palette w N m)
include h

lemma colour_le {d : ℕ} (hd : 0 < d) (hd' : d ≤ n) :
    (colour w d).card ≤ m :=
  (Finset.card_le_card (colour_fixed (dvd_refl d))).trans (h.maximum d hd (hd'.trans h.enough))

lemma period_bound (x : Fin n) : period w x ≤ m :=
  (period_le_colour _ _).trans (h.colour_le (period_pos w x) (period_le _ _))

lemma lower : n ≤ m^2 := by
  have hc : (Finset.univ : Finset (Fin n)).card ≤ m * (Finset.Icc 1 m).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f:=period w)
      (fun x _ => Finset.mem_Icc.mpr ⟨period_pos _ _,h.period_bound x⟩) m ?_
    intro d hd
    by_cases he : d ≤ n
    · exact h.colour_le (Finset.mem_Icc.mp hd).1 he
    have hem : colour w d = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      he ((mem_colour.mp hx).symm.le.trans (period_le _ _))
    change (colour w d).card ≤ m
    rw [hem,Finset.card_empty]
    exact Nat.zero_le _
  simpa [sq] using hc

lemma root_le : √(n:ℝ) ≤ (m:ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast h.lower⟩


lemma fixed_union (U : Finset ℕ) (hu : ∀ a ∈ U, 0 < a ∧ a ≤ M) (hm : 0 < M)
    (hcap : M^D ≤ N) (hs : U.card ≤ D) :
    (U.biUnion fun a => fixed (w^a)).card ≤ m := by
  have hp : 0 < ∏ a ∈ U, a := prod_pos fun a ha => (hu a ha).1
  have hb : ∏ a ∈ U, a ≤ N :=
    (prod_le_pow_card U _ M fun a ha => (hu a ha).2).trans
      ((Nat.pow_le_pow_right hm hs).trans hcap)
  refine (card_le_card ?_).trans (h.maximum _ hp hb)
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  rw [mem_fixed,period_dvd] at hx ⊢
  exact hx.trans (dvd_prod_of_mem _ ha)

end Palette
end Diameter250.Code
end
end

section
/- Improved/Lucky.lean -/
/-!
# Packing partially decoded records

Each position of a given input need only have a small chance of being read
correctly. In each fibre of the record map the correct positions of two
different inputs have small intersection. Use the incidence inequality on
these positions and average over the two masks.
-/
noncomputable section
open Finset Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Code
variable {n : ℕ}
  {G I H : Type*} {B : Finset G} {μ : Babai.Law B}

def cost (n : ℕ) : ℝ := (n:ℝ)^(94/1000:ℝ)

lemma cost_pos (hn : Room n) : 0 < cost n := rpow_pos_of_pos hn.pos _

lemma gain (hn : Room n) {l : ℕ} (h : n ≤ 100000000*l) :
    (n:ℝ)^(902/1000:ℝ)+1 ≤ (l:ℝ)*(cost n)⁻¹ := by
  have hp := hn.pos
  have h1 : 1 ≤ (n:ℝ)^(902/1000:ℝ) := one_le_rpow hn.one.le (by norm_num)
  have hb : 200000000 ≤ log (n:ℝ)^10 := le_trans (by linarith only [hn.long])
    (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide))
  have a : (n:ℝ) ≤ 100000000*l := by exact_mod_cast h
  rw [←div_eq_mul_inv,le_div_iff₀ (cost_pos hn)]
  apply (mul_le_mul_of_nonneg_right (show (n:ℝ)^(902/1000:ℝ)+1 ≤
    2*(n:ℝ)^(902/1000:ℝ) by linarith only [h1]) (cost_pos hn).le).trans
  unfold cost
  rw [mul_assoc,←rpow_add hp]
  have b := (mul_le_mul_of_nonneg_right hb (rpow_pos_of_pos hp
    (902/1000+94/1000)).le).trans ((hn.power (y:=1) (by norm_num)).trans (rpow_one _).le)
  linarith only [a,b]

theorem list_code (hn : Room n) (T : Finset I) (D : Finset H) (X : Finset (Fin n))
    (hx : n ≤ 100000000*X.card) (E : G → I → H) (P : I → Fin n → G → Prop)
    (hp : ∀ t ∈ T, ∀ i ∈ X, (cost n)⁻¹ ≤ μ.prob (P t i))
    (hm : ∀ g ∈ B, ∀ t ∈ T, E g t ∈ D)
    (hi : ∀ g ∈ B, ∀ t ∈ T, ∀ u ∈ T, E g t = E g u → t ≠ u →
      ∑ i, bit (P t i g ∧ P u i g) ≤ (n:ℝ)^(804/1000:ℝ)) :
    T.card ≤ n^2*D.card := by
  classical
  let c := (n:ℝ)^(902/1000:ℝ)
  have a : (n:ℝ)*(n:ℝ)^(804/1000:ℝ) ≤ c^2 := by
    unfold c
    rw [←rpow_mul_natCast hn.pos.le,mul_comm,←rpow_add_one hn.pos.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  let A (t : I) (g : G) := ∑ i, bit (P t i g)
  have low (t : I) (ht : t ∈ T) : c+1 ≤ μ.mean (A t) := by
    apply (gain hn hx).trans
    unfold A
    rw [μ.linear_sum univ (fun i g => bit (P t i g))]
    change _ ≤ ∑ i, μ.prob (P t i)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ X)
      (fun i _ _ => μ.prob_nonneg (P t i)))
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (hp t ht)
  have up : μ.mean (fun g => ∑ t ∈ T, A t g) ≤ T.card*c + D.card*(n:ℝ)^2 := by
    apply μ.cap
    intro g hg
    exact pack_records (P:=fun t i => P t i g) (E g) (hm g hg)
      (by positivity) (one_le_rpow hn.one.le (by norm_num)) a (hi g hg)
  rw [μ.linear_sum T A] at up
  have v := (sum_le_sum low).trans up
  rw [sum_const,nsmul_eq_mul] at v
  exact_mod_cast (show (T.card:ℝ) ≤ (n:ℝ)^2*D.card by linarith only [v])

end Diameter250.Code
end
end

section
/- Improved/Stat.lean -/
/-!
# Amplifying the number of correct signals

For a random intersection of two sets, the factorial moments simplify
because the tuple law is available far past the desired number of hits.
All estimates below apply also to measures with arbitrary real weights.
-/
noncomputable section
open Finset Real Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Tilt
open Classical
variable {n k i j m t : ℕ} {T D : Finset (Fin n)}
  {G : Type*} {B : Finset G} {μ : Babai.Law B} {σ : G → A n}
  {ε R L : ℝ}

def statistic (μ : Babai.Law B) (X : G → ℕ) (i : ℕ) :=
  μ.mean fun g => slots (X g) i

def count (T D : Finset (Fin n)) (σ : G → A n) (g : G) :=
  (hits T D 1 (σ g)).card

lemma slot_indicator (T D : Finset (Fin n)) (a : A n) (i : ℕ) :
    slots (hits T D 1 a).card i =
      ∑ x ∈ trays i T, ∑ y ∈ trays i D, bit (a • x = y) := by
  have step (x : Tuples n i) :
      (∑ y ∈ trays i D, bit (a • x = y)) = bit (a • x ∈ trays i D) := by
    by_cases h : a • x ∈ trays i D
    · rw [sum_eq_single_of_mem _ h (fun _ _ ne => bit_no ne.symm),bit_yes rfl,bit_yes h]
    rw [bit_no h]
    exact sum_eq_zero fun y hy => bit_no fun e => h (e.symm ▸ hy)
  simp_rw [step]
  rw [bit_sum,←trays_card]
  congr 2
  ext x
  simp only [mem_filter,mem_trays,inside,hits]
  exact ⟨fun h => ⟨fun l => (h l).1,fun l => (h l).2⟩,
    fun h l => ⟨h.1 l,h.2 l⟩⟩

lemma statistic_bounds (h : Spread μ σ k ε) (hi : i ≤ k) :
    let P := slots T.card i * (slots D.card i * (slots n i)⁻¹)
    (1-ε)*P ≤ statistic μ (count T D σ) i ∧
      statistic μ (count T D σ) i ≤ (1+ε)*P := by
  intro P
  have eq : statistic μ (count T D σ) i =
      ∑ x ∈ trays i T, ∑ y ∈ trays i D, μ.prob fun g => σ g • x = y := by
    unfold statistic count
    simp_rw [slot_indicator]
    rw [μ.linear_sum (trays i T) (fun x g => ∑ y ∈ trays i D, bit (σ g • x = y))]
    exact sum_congr rfl fun x _ => μ.linear_sum (trays i D) fun y g => bit (σ g • x = y)
  have const (a : ℝ) :
      a*P = ∑ _x ∈ trays i T, ∑ _y ∈ trays i D, a*(n.descFactorial i:ℝ)⁻¹ := by
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,trays_card,trays_card]
    unfold P slots
    ring
  rw [eq,const,const]
  exact ⟨sum_le_sum fun x _ => sum_le_sum fun y _ => h.lower hi x y,
    sum_le_sum fun x _ => sum_le_sum fun y _ => h.upper hi x y⟩

lemma precise_slots (px : 0 < (n:ℝ)) (size : 10^12*(i:ℝ)^2 ≤ (n:ℝ)) :
    (1-1/10^12)*(n:ℝ)^i ≤ slots n i := by
  have hn : (i:ℝ) ≤ n := by
    have t : (i:ℝ) ≤ (i:ℝ)^2 := by
      exact_mod_cast (show i ≤ i^2 by nlinarith)
    linarith only [size,t,sq_nonneg (i:ℝ)]
  have p : (1-1/10^12:ℝ) ≤ (-(i:ℝ)/n+1)^i := by
    have u : (1-1/10^12:ℝ) ≤ (i:ℝ)*(-(i:ℝ)/n)+1 := by
      field_simp
      linarith only [size]
    apply u.trans
    simpa only [mul_comm,add_comm] using one_add_mul_le_pow
      (show (-2:ℝ) ≤ -(i:ℝ)/n from (le_div_iff₀ px).mpr (by linarith)) i
  refine le_trans (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (n:ℝ)^i)) ?_
  rw [←mul_pow,add_mul,div_mul_cancel₀ _ px.ne',one_mul,neg_add_eq_sub,
    ←Nat.cast_sub (Nat.cast_le.mp hn)]
  unfold slots
  have b : (n-i)^i ≤ n.descFactorial i := (Nat.pow_le_pow_left (by omega) i).trans (Nat.pow_sub_le_descFactorial n i)
  exact_mod_cast b

/-- We can afford an error much smaller than the tail window. -/
def precise (μ : Babai.Law B) (X : G → ℕ) (i : ℕ) (R : ℝ) : Prop :=
  (1-1/10^9)*R^i ≤ statistic μ X i ∧ statistic μ X i ≤ (1+1/10^9)*R^i

lemma precise_hits (h : Spread μ σ k ε) (hk : i ≤ k) (hn : i ≤ n)
    (he : ε ≤ 1/10^12) (np : 0 < (n:ℝ))
    (tp : 0 < (T.card:ℝ)) (dp : 0 < (D.card:ℝ))
    (tn : 10^12*(i:ℝ)^2 ≤ T.card) (dn : 10^12*(i:ℝ)^2 ≤ D.card) :
    precise μ (count T D σ) i ((T.card:ℝ)*D.card/n) := by
  have b := statistic_bounds (T:=T) (D:=D) h hk
  have o := slots_pos hn
  have co := precise_slots np
    (dn.trans (Nat.cast_le.mpr (show D.card ≤ n by simpa using card_le_univ D)))
  have p := slots_le n i
  let e : ℝ := 1-1/10^12
  have ep : 0 < e := by unfold e;norm_num
  have a : (1-1/10^9:ℝ) ≤ e^3 := by unfold e;norm_num
  have c : (1+ε) ≤ (1+1/10^9)*e := by unfold e;linarith only [he]
  constructor
  · refine le_trans ?_ b.1
    rw [div_pow,mul_pow]
    have d := mul_le_mul (precise_slots tp tn) (precise_slots dp dn)
      (show 0 ≤ e*(D.card:ℝ)^i by positivity) (by unfold slots;positivity)
    calc
      _ ≤ e^3 * ((T.card:ℝ)^i*D.card^i/(n:ℝ)^i) :=
        mul_le_mul_of_nonneg_right a (by positivity)
      _ = e * ((e*(T.card:ℝ)^i) * ((e*(D.card:ℝ)^i) * ((n:ℝ)^i)⁻¹)) := by ring
      _ ≤ _ := by
        rw [←mul_assoc (e*(T.card:ℝ)^i),←mul_assoc (slots T.card i)]
        exact mul_le_mul (by unfold e;linarith only [he])
          (mul_le_mul d (inv_anti₀ o p) (by positivity) (by unfold slots;positivity))
          (by positivity) (by linarith only [he])
  refine b.2.trans ?_
  rw [div_pow,mul_pow]
  have x := mul_le_mul_of_nonneg_left co (show (0:ℝ) ≤ 1+1/10^9 by norm_num)
  have u : (1+ε)*(slots n i)⁻¹ ≤ (1+1/10^9)*((n:ℝ)^i)⁻¹ := by
    rw [←div_eq_mul_inv,←div_eq_mul_inv,div_le_div_iff₀ o (by positivity)]
    unfold e at c
    linarith only [x,mul_le_mul_of_nonneg_right c (show 0 ≤ (n:ℝ)^i by positivity)]
  have z := mul_le_mul (slots_le T.card i) (slots_le D.card i)
    (by unfold slots;positivity) (by positivity)
  rw [show (1+ε)*(slots T.card i*(slots D.card i*(slots n i)⁻¹)) =
    slots T.card i*slots D.card i*((1+ε)*(slots n i)⁻¹) by ring]
  exact (mul_le_mul_of_nonneg_left u (by unfold slots;positivity)).trans
    ((mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (1+1/10^9)*((n:ℝ)^i)⁻¹)).trans_eq (by ring))

end Diameter250.Tilt
end
end

section
/- Improved/Tilt.lean -/
/-!
# Obtaining more hits than the mean

Weight a sample with z hits by the number of ordered lists of j marked hits.
Three consecutive factorial moments show that this moves the centre from
R to R+j. We cap the weight on a narrow window before removing the bias.
-/
noncomputable section
open Finset Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Tilt
variable {n k i j m t : ℕ} {T D : Finset (Fin n)}
  {G : Type*} {B : Finset G} {μ : Babai.Law B} {X : G → ℕ}
  {ε R L : ℝ}

lemma more (z j : ℕ) :
    slots z (j+1) = ((z:ℝ)-j)*slots z j := by
  unfold slots
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt j z with h|h
  · rw [Nat.cast_sub h]
  rw [Nat.descFactorial_of_lt h,Nat.cast_zero,mul_zero,mul_zero]

lemma identity (z j : ℕ) (R : ℝ) :
    slots z j * ((z:ℝ)-j-R)^2 =
      slots z (j+2) + (1-2*R)*slots z (j+1) + R^2*slots z j := by
  rw [more z (j+1),more]
  push_cast
  ring

lemma variance (hR : 10^9 ≤ R) (p : precise μ X j R) (p1 : precise μ X (j+1) R)
    (p2 : precise μ X (j+2) R) :
    μ.mean (fun g => slots (X g) j * ((X g:ℝ)-j-R)^2) ≤
      (R/1000)^2 * (R^j/10) := by
  have rp : 0 < R := by linarith only [hR]
  simp_rw [identity]
  rw [μ.mean_add,μ.mean_add,μ.scale,μ.scale]
  change statistic μ X (j+2) + (1-2*R)*statistic μ X (j+1) +
    R^2*statistic μ X j ≤ _
  have a := p2.2
  have b := mul_le_mul_of_nonpos_left p1.1 (by linarith only [hR] : 1-2*R ≤ 0)
  have d := mul_le_mul_of_nonneg_left p.2 (sq_nonneg R)
  rw [pow_add] at a
  rw [pow_succ R j] at b
  linarith only [a,b,d,mul_le_mul_of_nonneg_right hR (show 0 ≤ R^j*R by positivity),
    show 0 ≤ R^j*R by positivity]

lemma weight_bound (rp : 0 < R) (z j : ℕ) :
    slots z j ≤ R^j * exp (((j:ℝ)*(z-R)-(j:ℝ)*((j:ℝ)-1)/2)/R) := by
  induction j with
  | zero => simp [slots]
  | succ j ih =>
    let d := ((z:ℝ)-j-R)/R
    have t : (z:ℝ)-j ≤ R * exp d := by
      calc
        _ = R * (d+1) := by unfold d;field_simp;ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp d) rp.le
    rw [more]
    refine le_trans (mul_le_mul_of_nonneg_right t (show 0 ≤ slots z j by unfold slots;positivity)) ?_
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,←exp_add,←pow_succ']
    congr 2
    push_cast
    unfold d
    ring

lemma window_cost (rp : 0 < R) (z : ℕ)
    (hz : |(z:ℝ)-j-R| ≤ R/1000)
    (h : 39/1000*(j:ℝ) + (3/8*(j:ℝ)*(j+1))/R ≤ L) :
    slots z j ≤ R^j * exp L := by
  -- Use the exponential tangent at 4R/3 instead of R.
  have logq : log ((4:ℝ)/3) ≤ 288/1000 := by
    rw [show (4:ℝ)/3 = 2^2/3 by norm_num,log_div (by norm_num) (by norm_num),log_pow]
    push_cast
    linarith only [log_two_lt_d9,log_three_gt_d9]
  refine (weight_bound (show 0 < 4/3*R by positivity) z j).trans ?_
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_mul (by norm_num) rp.ne',log_exp,log_exp]
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 (Nat.cast_nonneg (α:=ℝ) j)
  have c := mul_le_mul_of_nonneg_left logq (Nat.cast_nonneg (α:=ℝ) j)
  have d : ((j:ℝ)*(z-4/3*R)-(j:ℝ)*(j-1)/2)/(4/3*R) ≤
      (-249/1000)*(j:ℝ)+(3/8*(j:ℝ)*(j+1))/R := by
    field_simp
    linarith only [b,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) rp.le]
  linarith only [d,h,c]

lemma upper_tail (hR : 10^9 ≤ R) (p : precise μ X j R) (p1 : precise μ X (j+1) R)
    (p2 : precise μ X (j+2) R)
    (h : 39/1000*(j:ℝ) + (3/8*(j:ℝ)*(j+1))/R ≤ L) :
    1/2 ≤ exp L * μ.prob (fun g => (j:ℝ)+999/1000*R ≤ X g) := by
  let P (g : G) := (j:ℝ)+999/1000*R ≤ X g
  have rp : 0 < R := by linarith only [hR]
  have h0 : 0 < (R/1000)^2 := by positivity
  have hp : 0 < R^j := by positivity
  have a (g : G) : (R/1000)^2 * slots (X g) j ≤
      (R/1000)^2 * (R^j*exp L) * bit (P g) + slots (X g) j * ((X g:ℝ)-j-R)^2 := by
    have s : 0 ≤ slots (X g) j := by unfold slots; positivity
    rcases le_or_gt (|(X g:ℝ)-j-R|) (R/1000) with hz|hz
    · have u : P g := by unfold P; linarith only [(abs_le.mp hz).1]
      rw [bit_yes u,mul_one]
      exact (mul_le_mul_of_nonneg_left (window_cost rp _ hz h) h0.le).trans
        (le_add_of_nonneg_right (mul_nonneg s (sq_nonneg _)))
    have b := pow_le_pow_left₀ (by positivity) hz.le 2
    rw [sq_abs] at b
    rw [mul_comm _ (slots (X g) j)]
    exact (mul_le_mul_of_nonneg_left b s).trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (bit_pos _)))
  have e := μ.mono (fun g _ => a g)
  rw [μ.scale,μ.mean_add,μ.scale] at e
  have b := (mul_le_mul_of_nonneg_left p.1 h0.le).trans
    (e.trans (add_le_add le_rfl (variance hR p p1 p2)))
  apply le_of_mul_le_mul_left _ (mul_pos h0 hp)
  change _ ≤ _ * (exp L * μ.prob P)
  unfold Babai.Law.prob
  linarith only [b,mul_pos h0 hp]

end Diameter250.Tilt
end
end

section
/- Improved/Hits.lean -/
/-!
# Concentration of the number of useful positions

The right test requires a rare upper tail. Once the first mask is
fixed we still have an ordinary concentration estimate on the left.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {G : Type*} {B : Finset G} {μ : Babai.Law B} {σ : G → A n}
    {ε : ℝ} {T D : Finset (Fin n)}

lemma concentration (μ : Babai.Law B) (f : G → ℝ) {a : ℝ} (ha : 0 < a)
    (h₁ : 999999999/1000000000*a ≤ μ.mean f)
    (h₂ : μ.mean (fun x => f x^2) ≤ 100000001/100000000*a^2) :
    μ.prob (fun x => f x ≤ 199/200*a) ≤ 1/100 := by
  have hb : (a/200)^2 * μ.prob (fun x => f x ≤ 199/200*a) ≤ μ.mean (fun x => (f x-a)^2) := by
    apply μ.markov (fun _ _ => sq_nonneg _)
    intro x _ hx
    rw [← neg_sq (f x-a)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [μ.deviation] at hb
  apply le_of_mul_le_mul_left _ (show 0 < (a/200)^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le]

lemma pair_factor {x : ℝ} (hn : 100000000000 ≤ (n:ℝ)) (hε : ε ≤ (n:ℝ)⁻¹)
    :
    x^2*((1+ε)*(n.descFactorial 2:ℝ)⁻¹) ≤ 1000000001/1000000000*(x/n)^2 := by
  have hn' : 1 ≤ n := by exact_mod_cast (by linarith : (1:ℝ) ≤ n)
  have hn0 := show (0:ℝ) < n by linarith
  have he : ε * n ≤ 1 := by rwa [← le_div_iff₀ hn0,one_div]
  rw [show (n.descFactorial 2:ℝ) = ((n:ℝ)-1)*n by
        rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn']
        simp,div_pow,div_eq_mul_inv (x^2),mul_left_comm (1000000001/1000000000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith only [hn,mul_le_mul_of_nonneg_right he hn0.le,
    mul_le_mul_of_nonneg_right hn hn0.le]

lemma lower_tail (h : Spread μ σ k ε) (hk : 2 ≤ k) (he : 0 ≤ ε) (he' : ε ≤ (n:ℝ)⁻¹)
    (hn : Room n) (f : Perm (Fin n))
    (ha : 1000000000 ≤ T.card*D.card/(n:ℝ)) :
    μ.prob (fun g => ((hits T D f (σ g)).card:ℝ) ≤ 199/200*(T.card*D.card/(n:ℝ))) ≤ 1/100 := by
  have hn' : 100000000000 ≤ (n:ℝ) := by linarith only [hn.huge]
  have herr : ε ≤ 1/1000000000 := by
    apply he'.trans
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp : 0 < T.card*D.card/(n:ℝ) := by linarith
  apply concentration μ _ hp
  · exact (mul_le_mul_of_nonneg_right (by linarith : 999999999/1000000000 ≤ 1-ε) hp.le).trans
      (h.first_lower (by omega) T D f)
  refine (h.second_upper hk he _ _ f).trans ?_
  have hb := pair_factor (x:=(T.card:ℝ)*D.card) hn' he'
  generalize (T.card:ℝ)*D.card/n = a at *
  nlinarith only [hb,mul_le_mul_of_nonneg_right herr hp.le,
    mul_le_mul_of_nonneg_right ha hp.le,hp]

lemma losses (h : Spread μ σ k ε) (hk : 1 ≤ k) (he' : ε ≤ 1)
    (hn : 0 < n) (hd : 1000000*D.card ≤ n) (ht : 0 < T.card) (f : Perm (Fin n)) :
    μ.prob (fun g => T.card ≤ 200*(hits T D f (σ g)).card) ≤ 1/1000 := by
  apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ)/200 by positivity)
  refine le_trans (μ.markov (f:=fun g => ((hits T D f (σ g)).card:ℝ)) (fun _ _ => by positivity)
    (fun g _ hg => ?_)) ((h.first_upper hk T D f).trans ?_)
  · have h' : (T.card:ℝ) ≤ 200*(hits T D f (σ g)).card := by exact_mod_cast hg
    linarith
  have hd' : 1000000*(D.card:ℝ) ≤ n := by exact_mod_cast hd
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α:=ℝ) T.card),
    mul_le_mul_of_nonneg_right he' (show (0:ℝ) ≤ T.card*D.card by positivity),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) T.card) (Nat.cast_nonneg (α:=ℝ) D.card)]

lemma Trial.many (h : Trial n m t q) : 10^9 ≤ (t:ℝ)*m/n := by
  have a : 2/3 * log (m:ℝ) ≤ (t:ℝ)*m/n :=
    (le_div_iff₀ h.room.pos).mpr h.below
  linarith only [a,h.lower,h.room.long]

lemma Trial.far (h : Trial n m t q) {i : ℕ} (hi : (i:ℝ) ≤ log n) :
    10^12*(i:ℝ)^2 ≤ t ∧ 10^12*(i:ℝ)^2 ≤ m := by
  have hn := h.room
  have lp := hn.plus
  have np := hn.pos
  have mp := h.mp
  have low : 10^12*(i:ℝ)^2 ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 8+2 by decide,pow_add]
    exact mul_le_mul (le_trans (by linarith only [hn.long])
      (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide)))
      (pow_le_pow_left₀ (by positivity) hi 2) (by positivity) (by positivity)
  constructor
  · apply le_of_mul_le_mul_right _ mp
    refine (mul_le_mul low h.high mp.le (by positivity)).trans ?_
    have up := hn.power (x:=804/1000) (y:=1) (by norm_num)
    rw [rpow_one] at up
    have v := (le_div_iff₀ np).mp h.many
    linarith only [up,v,np]
  have sm := hn.power (x:=0) (y:=1/2) (by norm_num)
  rw [rpow_zero,mul_one,←Real.sqrt_eq_rpow] at sm
  have root : √(n:ℝ) ≤ m := by
    rw [←log_le_log_iff (sqrt_pos_of_pos np) mp,log_sqrt np.le]
    linarith only [h.lower]
  exact low.trans (sm.trans root)

lemma slow_cost (hn : Room n) :
    8*exp (93/1000*log (n:ℝ)) ≤ cost n := by
  have u := hn.power (x:=93/1000) (y:=94/1000) (by norm_num)
  rw [mul_comm _ (log (n:ℝ)),←rpow_def_of_pos hn.pos]
  exact (mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
    (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (10:ℕ) ≠ 0)))
    (rpow_pos_of_pos hn.pos _).le).trans u

namespace Draw
variable {B : Finset (A n)} {μ : Babai.Law B} (h : Draw μ m t q) {a b : A n}
include h

lemma enough (ht : T.card = t) (hu : (fixed u).card = m) :
    4*(cost n)⁻¹ ≤ μ.prob (fun W => 605*q ≤ 100*(hits T (fixed u) 1 W⁻¹).card) := by
  have hn := h.trial.room
  have np := hn.pos
  obtain ⟨j,hj,high,cut,pay⟩ := h.trial.upper
  let X := Tilt.count T (fixed u) (fun W => W⁻¹)
  have P (i : ℕ) (hi : i ≤ j+2) : Tilt.precise μ X i ((t:ℝ)*m/n) := by
    have z := h.trial.far ((Nat.cast_le (α:=ℝ) |>.mpr hi).trans high)
    have e : (n:ℝ)⁻¹ ≤ 1/10^12 := by
      rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn.huge])
    rw [←ht,←hu]
    exact Tilt.precise_hits h.spread.inverse (hi.trans hj)
      (by have := h.trial.gap;omega) e np
      (by rw [ht];exact Nat.cast_pos.mpr h.trial.range.pos)
      (by rw [hu];exact h.trial.mp) (by rw [ht];exact z.1) (by rw [hu];exact z.2)
  have b := Tilt.upper_tail h.trial.many (P j (by omega)) (P (j+1) (by omega)) (P (j+2) le_rfl) pay
  refine le_trans ?_ (μ.prob_mono (P:=fun W => (j:ℝ)+999/1000*((t:ℝ)*m/n) ≤ X W) ?_)
  · rw [←div_eq_mul_inv,div_le_iff₀ (cost_pos hn)]
    have a := mul_le_mul_of_nonneg_left (slow_cost hn)
      (μ.prob_nonneg (fun W => (j:ℝ)+999/1000*((t:ℝ)*m/n) ≤ X W))
    linarith only [a,b]
  intro W _ hw
  have c : 605*(q:ℝ) ≤ 100*(X W:ℝ) := by linarith only [cut,hw]
  exact_mod_cast c

lemma left_good (ht : T.card = t) (hu : (fixed u).card = m) (a b W : A n) :
    μ.prob (fun V => ¬ leftTest T 2 a b u a (W,V)) ≤ 1/100 := by
  let D := (fixed u).map (b*W).val.toEmbedding
  have hd : D.card = m := (card_map _).trans hu
  have ma : 10^9 ≤ (T.card:ℝ)*D.card/n := by rw [ht,hd];exact h.trial.many
  refine le_trans (μ.prob_mono ?_) (lower_tail (T:=T) (D:=D) h.spread.inverse
    (by have := h.trial.repeats;omega) (by positivity) le_rfl h.trial.room 1 (by linarith only [ma]))
  intro V _ he
  change ¬ 6*2 ≤ (leftScore T (readLeft (word a b u W V) (V*b)) a).card at he
  have eq : hits T (fixed u) ((V*b)⁻¹).val W⁻¹ = hits T D 1 V⁻¹ := by
    ext x
    simp only [hits,D,mem_filter,mem_map,Function.Embedding.coeFn_mk,
      mul_inv_rev,Subgroup.coe_inv,Subgroup.coe_mul,Perm.mul_apply,Perm.one_apply]
    refine and_congr_right fun _ => ⟨fun hz => ⟨_,hz,?_⟩,?_⟩
    · simp
    rintro ⟨y,hy,e⟩
    rw [←e]
    simpa using hy
  rw [left_true,eq] at he
  have c : ((hits T D 1 V⁻¹).card:ℝ) ≤ 12 := by exact_mod_cast (by omega : (hits T D 1 V⁻¹).card ≤ 12)
  linarith only [ma,c]

lemma right_good (W : A n) (hW : 605*q ≤ 100*(hits T (fixed u) 1 W⁻¹).card)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (ha : a*w = w*a) (b : A n) :
    μ.prob (fun V => ¬ rightTest T w (lightCap n m t) q a b u b (W,V)) ≤ 1/1000 := by
  have hq := h.trial.repeats
  have ht' : 0 < (hits T (fixed u) 1 W⁻¹).card := by omega
  refine le_trans (μ.prob_mono ?_) (losses h.spread (by omega) h.error_le
    (by have := h.trial.room.size;omega) hh ht' b.val)
  intro V _ he
  have hc := (card_le_card (right_true (T:=T) (V:=V) (W:=W) (m:=lightCap n m t) (b:=b) (u:=u)
    ha)).trans (card_union_le _ _)
  change ¬ 6*q ≤ (rightScore T w (lightCap n m t) (word a b u W V) V b).card at he
  omega

lemma both (ht : T.card = t) (hu : (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (ha : a*w = w*a) (b : A n) :
    2*(cost n)⁻¹ ≤ (μ.independent μ).prob (fun p => leftTest T 2 a b u a p ∧
      rightTest T w (lightCap n m t) q a b u b p) := by
  have e := mul_le_mul_of_nonneg_left (h.enough ht hu) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [←mul_assoc,show (1:ℝ)/2*4 = 2 by norm_num,Babai.Law.prob,←μ.scale] at e
  rw [Babai.Law.independent_prob]
  refine e.trans (μ.mono ?_)
  intro W _
  by_cases hW : 605*q ≤ 100*(hits T (fixed u) 1 W⁻¹).card
  · rw [bit_yes hW,mul_one]
    have b1 := h.left_good ht hu a b W
    have b2 := h.right_good W hW hh ha b
    have c := (μ.split_le (fun V _ hq => not_and_or.mp hq)).trans (add_le_add b1 b2)
    rw [μ.complement] at c
    linarith only [c]
  rw [bit_no hW,mul_zero]
  exact μ.prob_nonneg _

end Draw
end Diameter250.Code
end
end

section
/- Improved/BackHit.lean -/
/-!
# Images coming back to a short list

For a relabelled permutation Y and a prescribed set of 32 sources, a return
of all the images to a short list forces either 20 fixed points or four
disjoint nonloop arrows. The second random relabelling in the decoder is
independent of this test.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code.Draw
open Classical
variable {n k q j m t : ℕ} {u : A n} {T D U : Finset (Fin n)}
  {B : Finset (A n)} {μ : Babai.Law B}

variable (h : Draw μ m t q)
include h

lemma prescribed (hj : j ≤ 12*q) (hu : U.card = j) (D : Finset (Fin n)) :
    μ.prob (fun W => ∀ z ∈ U, (W⁻¹).val z ∈ D) ≤
      (D.card:ℝ)^j*((1+(n:ℝ)⁻¹)*(n.descFactorial j:ℝ)⁻¹) := by
  let test := fun (f : ↥U → ↥D) (W : A n) => ∀ z : ↥U, (W⁻¹).val z = (f z).val
  have c : ((univ : Finset (↥U → ↥D)).card:ℝ) = (D.card:ℝ)^j := by
    simp [hu]
  rw [←c]
  refine μ.union_bound univ test ?_ ?_
  · intro W _ hw
    exact ⟨fun z => ⟨_,hw z z.property⟩,mem_univ _,fun _ => rfl⟩
  intro f _
  by_cases e : ∃ V, test f V
  · obtain ⟨V,hV⟩ := e
    let a : Tuples n j := (Fintype.equivFinOfCardEq (α:=↥U) (by simp [hu])).symm.toEmbedding.trans
      (Function.Embedding.subtype fun x => x ∈ U)
    refine le_trans (μ.prob_mono ?_) (h.spread.inverse.upper hj a (V⁻¹ • a))
    intro W _ hw
    apply Function.Embedding.ext
    intro i
    have hi : a i ∈ U := ((Fintype.equivFinOfCardEq (α:=↥U) (by simp [hu])).symm i).property
    exact (hw ⟨_,hi⟩).trans (hV ⟨_,hi⟩).symm
  apply μ.cap
  intro W _
  rw [bit_no (fun pr => e ⟨W,pr⟩)]
  positivity

lemma nonloops (hj : 2*j ≤ 12*q) (hu : U.card = j) (D : Finset (Fin n)) (u : A n) :
    μ.prob (fun W => Uncrossed 1 (signal u W).val U ∧
        ∀ z ∈ U, (signal u W).val z ∈ D) ≤
      (D.card:ℝ)^j*((n:ℝ)^j*((1+(n:ℝ)⁻¹)*(n.descFactorial (2*j):ℝ)⁻¹)) := by
  let test := fun (f : ↥U → ↥D) (W : A n) => Uncrossed 1 (signal u W).val U ∧
    ∀ z : ↥U, (signal u W).val z = (f z).val
  have c : ((univ : Finset (↥U → ↥D)).card:ℝ) = (D.card:ℝ)^j := by
    simp [hu]
  rw [←c]
  refine μ.union_bound univ test ?_ ?_
  · intro W _ hw
    exact ⟨fun z => ⟨_,hw.2 z z.property⟩,mem_univ _,hw.1,fun _ => rfl⟩
  intro f _
  by_cases e : ∃ V, test f V
  · obtain ⟨V,hV⟩ := e
    refine le_trans (μ.prob_mono ?_) ((h.spread.inverse.matches
      (by positivity) hj hu hV.1 (graph u)).trans ?_)
    · intro W _ hw z hz
      apply signal_graph.mp
      exact (hw.2 ⟨_,hz⟩).trans (hV.2 ⟨_,hz⟩).symm
    gcongr
    exact graph_le u
  apply μ.cap
  intro W _
  rw [bit_no (fun pr => e ⟨W,pr⟩)]
  positivity

def returnsTo (u : A n) (U D : Finset (Fin n)) (W : A n) :=
  ∀ x ∈ U, (signal u W).val x ∈ D

lemma return_count (hu : (fixed u).card = m) (hs : U.card = 32) (hd : D.card = t) :
    μ.prob (returnsTo u U D) ≤
      ((32:ℕ).choose 20:ℝ)*((m:ℝ)^20*((1+(n:ℝ)⁻¹)*(n.descFactorial 20:ℝ)⁻¹)) +
      ((32:ℕ).choose 4:ℝ)*((t:ℝ)^4*((n:ℝ)^4*((1+(n:ℝ)⁻¹)*(n.descFactorial 8:ℝ)⁻¹))) := by
  have ql := h.trial.repeats
  let pf := fun (I : Finset (Fin n)) (W : A n) => ∀ x ∈ I, (W⁻¹).val x ∈ fixed u
  let pm := fun (I : Finset (Fin n)) (W : A n) =>
    Uncrossed 1 (signal u W).val I ∧ ∀ x ∈ I, (signal u W).val x ∈ D
  let P := fun W => ∃ I ∈ U.powersetCard 20, pf I W
  let Q := fun W => ∃ I ∈ U.powersetCard 4, pm I W
  have f : μ.prob P ≤ ((32:ℕ).choose 20:ℝ)*
      ((m:ℝ)^20*((1+(n:ℝ)⁻¹)*(n.descFactorial 20:ℝ)⁻¹)) := by
    rw [←hs,←card_powersetCard,←hu]
    exact μ.union_bound _ pf (fun _ _ e => e)
      (fun _ he => h.prescribed (by omega) (mem_powersetCard.mp he).2 _)
  have z : μ.prob Q ≤ ((32:ℕ).choose 4:ℝ)*
      ((t:ℝ)^4*((n:ℝ)^4*((1+(n:ℝ)⁻¹)*(n.descFactorial 8:ℝ)⁻¹))) := by
    rw [←hs,←card_powersetCard,←hd]
    exact μ.union_bound _ pm (fun _ _ e => e)
      (fun _ he => h.nonloops (by omega) (mem_powersetCard.mp he).2 _ _)
  refine (μ.split_le ?_).trans (add_le_add f z)
  intro W _ hw
  let A := U.filter fun x => (signal u W).val x = x
  by_cases e : 20 ≤ A.card
  · obtain ⟨I,hi,hc⟩ := exists_subset_card_eq e
    exact .inl ⟨I,mem_powersetCard.mpr ⟨hi.trans (filter_subset _ _),hc⟩,
      fun _ a => signal_fixed.mp (mem_filter.mp (hi a)).2⟩
  have hc : 3*4 ≤ (U \ A).card := by
    rw [card_sdiff_of_subset (show A ⊆ U from filter_subset _ _)]
    omega
  have hn : ∀ x ∈ U \ A, (1 : Perm (Fin n)) x ≠ (signal u W).val x := by
    intro x hx ex
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,ex.symm⟩)
  obtain ⟨I,hi,ic,sep⟩ := uncross hn hc
  exact .inr ⟨I,mem_powersetCard.mpr ⟨hi.trans sdiff_subset,ic⟩,sep,
    fun x a => hw x ((hi.trans sdiff_subset) a)⟩

end Diameter250.Code.Draw
end
end

section
/- Improved/BackPrice.lean -/
/-!
# Probability of a simultaneous return

An intersection of the two endpoint lists on 32 specified positions is
rare. We can therefore afford a much cruder matching bound there.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
open Classical
variable {n k q j m t : ℕ} {u : A n} {T D U : Finset (Fin n)}
  {B : Finset (A n)} {μ : Babai.Law B}

lemma guard (hn : Room n) : (10:ℝ)^20 ≤ (n:ℝ)^(1/10:ℝ) := by
  have p := hn.pos
  rw [←log_le_log_iff (by positivity) (by positivity),log_rpow p]
  rw [log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),hn.long]

lemma count_small (hn : Room n) {x a c : ℝ} (gap : 200*j ≤ n)
    (hc : 0 ≤ c) (hc' : 4*c*2^(2*j) ≤ 10^20) (hp : 0 ≤ a)
    (ha : a ≤ (n:ℝ)^x) (r : 1/10 + 3/2 + x ≤ ((2*j:ℕ):ℝ)) :
    c*(a*((1+(n:ℝ)⁻¹)*(n.descFactorial (2*j):ℝ)⁻¹)) ≤ 1/(2*(n:ℝ)^(3/2:ℝ)) := by
  have p := hn.pos
  have denom : (n:ℝ)^(2*j) ≤ 2^(2*j)*(n.descFactorial (2*j):ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (falling gap) (by positivity))
    rw [←pow_mul,←mul_pow]
    apply pow_le_pow_left₀ p.le
    linarith only [p]
  have pos : 0 < (n.descFactorial (2*j):ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  rw [←mul_assoc a,←mul_assoc c,←div_eq_mul_inv,
    div_le_div_iff₀ pos (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(2*j) by positivity)
  apply le_trans _ denom
  have h := inv_le_one_of_one_le₀ hn.one.le
  calc
    _ ≤ (4*c*2^(2*j))*((n:ℝ)^(3/2:ℝ))*a := by
      linarith only [mul_le_mul_of_nonneg_left h
        (show 0 ≤ (2:ℝ)^(2*j)*c*a*(n:ℝ)^(3/2:ℝ) by positivity)]
    _ ≤ (n:ℝ)^(1/10:ℝ)*((n:ℝ)^(3/2:ℝ))*(n:ℝ)^x := by
      have b := hc'.trans (guard hn)
      gcongr
    _ ≤ _ := by
      rw [←rpow_add p,←rpow_add p,←rpow_natCast (n:ℝ) (2*j)]
      exact rpow_le_rpow_of_exponent_le hn.one.le r

lemma Draw.return_small (h : Draw μ m t q)
    (hm : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ))
    (hu : (fixed u).card = m) (hs : U.card = 32) (hd : D.card = t) :
    μ.prob (Draw.returnsTo u U D) ≤ ((n:ℝ)^(3/2:ℝ))⁻¹ := by
  have room := h.trial.room
  have p := room.pos
  have s := room.size
  have a : (m:ℝ)^20 ≤ (n:ℝ)^(179/10:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg m) hm 20).trans
    rw [← rpow_mul_natCast p.le]
    norm_num
  have b : (t:ℝ)^4 * (n:ℝ)^4 ≤ (n:ℝ)^(151/25:ℝ) := by
    have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr h.trial.range.pos
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow p,log_pow,log_pow]
    push_cast
    linarith only [h.trial.range.small]
  have x := count_small (j:=10) (c:=((32:ℕ).choose 20:ℝ)) room (by omega)
    (by positivity) (by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      norm_num [Nat.factorial]) (by positivity) a (by norm_num)
  have y := count_small (j:=4) (c:=((32:ℕ).choose 4:ℝ)) room (by omega)
    (by positivity) (by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      norm_num [Nat.factorial]) (by positivity) b (by norm_num)
  apply (h.return_count hu hs hd).trans
  rw [← mul_assoc ((t:ℝ)^4)]
  exact (add_le_add x y).trans_eq (by field_simp;ring)

end Diameter250.Code
end
end

section
/- Improved/Overlap.lean -/
/-!
# Few matches with overlapping endpoints

Only returns to the entire first list could create overlaps. The bound
for returns of prescribed positions is paid before the second random
permutation is sampled.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
open Classical
variable {n k q j m t : ℕ} {u : A n} {T D U : Finset (Fin n)}
  {B : Finset (A n)} {μ : Babai.Law B} {R : Finset (Fin n × Fin n)}

lemma overlap_price (hn : Room n) (size : (t:ℝ)*j ≤ 5*log (n:ℝ)*(n:ℝ)^2) :
    (t:ℝ)^32 * (((n:ℝ)^(3/2:ℝ))⁻¹ *
      ((j:ℝ)^32 * ((1+(n:ℝ)⁻¹) * (n.descFactorial 64:ℝ)⁻¹))) ≤ 1/(10000*n) := by
  have p := hn.pos
  have lp := hn.plus
  have l := hn.long
  have gap : 200*32 ≤ n := by have := hn.size;omega
  have f := falling (q:=32) gap
  have pos : 0 < (n.descFactorial 64:ℝ) := lt_of_lt_of_le (by positivity) f
  have small : 20000*(6*log (n:ℝ))^32 ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [mul_pow,←mul_assoc]
    calc
      _ ≤ (log (n:ℝ))^8 * (log (n:ℝ))^32 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by linarith only [l] : 20000 * (6:ℝ)^32 ≤ log (n:ℝ)).trans
          (le_self_pow₀ (by linarith only [l]) (by decide))
      _ ≤ _ := by
        rw [←pow_add,show (8:ℕ)+32=10*4 by decide,pow_mul]
        apply (pow_le_pow_left₀ (by positivity) hn.spare 4).trans
        rw [←rpow_mul_natCast p.le]
        exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have big : ((t:ℝ)*j)^32 ≤ (6*log (n:ℝ))^32*(n.descFactorial 64:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left f (by positivity))
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact size.trans (by linarith only [mul_nonneg lp.le (sq_nonneg (n:ℝ))])
  rw [mul_pow] at big
  have y : 0 < (n:ℝ)^(3/2:ℝ) := by positivity
  have d : 20000*((6*log (n:ℝ))^32)*(n:ℝ) ≤ (n:ℝ)^(3/2:ℝ) := by
    apply (mul_le_mul_of_nonneg_right small p.le).trans
    rw [←rpow_add_one p.ne']
    norm_num
  rw [le_div_iff₀ (by positivity)]
  have a : 1+(n:ℝ)⁻¹ ≤ 2 := by linarith only [inv_le_one_of_one_le₀ hn.one.le]
  refine le_trans (b := (10000*(1+(n:ℝ)⁻¹) * (t:ℝ)^32 * (j:ℝ)^32 * n) /
      ((n:ℝ)^(3/2:ℝ)*(n.descFactorial 64:ℝ))) ?_ ?_
  · exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)
  rw [div_le_one (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a
      (show 0 ≤ (t:ℝ)^32 * j^32 * n by positivity),
    mul_le_mul_of_nonneg_right big p.le,mul_le_mul_of_nonneg_right d pos.le]

namespace Draw

def overlap (T : Finset (Fin n)) (R : Finset (Fin n × Fin n)) (f : Perm (Fin n))
    (b u : A n) (W V : A n) :=
  (matchesOn T R f (b*signal u W).val V).filter fun z =>
       (b*signal u W).val z ∈ T.map f.toEmbedding

variable (h : Draw μ m t q)
include h

lemma rare_overlap (ht : T.card = t) (hm : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ))
    (hu : (fixed u).card = m) (f : Perm (Fin n)) (b : A n)
    (size : (t:ℝ)*R.card ≤ 5*log (n:ℝ)*(n:ℝ)^2) :
    (μ.independent μ).prob (fun p => 3*32 ≤ (overlap T R f b u p.1 p.2).card)
      ≤ 1/(10000*(n:ℝ)) := by
  let D := (T.map f.toEmbedding).map b.val.symm.toEmbedding
  have hd : D.card = t := by simp [D,ht]
  let F := fun (I : Finset (Fin n)) (p : A n × A n) =>
    returnsTo u I D p.1 ∧ Uncrossed f (b*signal u p.1).val I ∧
      matched (fun V : A n => V) f (b*signal u p.1).val R I p.2
  have c : ((T.powersetCard 32).card:ℝ) ≤ (t:ℝ)^32 := by
    rw [card_powersetCard,ht]
    exact_mod_cast Nat.choose_le_pow t 32
  apply le_trans _ (overlap_price h.trial.room size)
  apply le_trans _ (mul_le_mul_of_nonneg_right c (by positivity))
  refine (μ.independent μ).union_bound _ F ?_ ?_
  · rintro ⟨W,V⟩ _ e
    have no (x) (hx : x ∈ overlap T R f b u W V) :
        f x ≠ (b*signal u W).val x := (mem_filter.mp (mem_filter.mp hx).1).2.1
    obtain ⟨I,hi,ic,unc⟩ := uncross no e
    have sub : I ⊆ matchesOn T R f (b*signal u W).val V := hi.trans (filter_subset _ _)
    refine ⟨I,mem_powersetCard.mpr ⟨sub.trans (filter_subset _ _),ic⟩,?_,unc,
      fun x hx => (mem_filter.mp (sub hx)).2.2⟩
    intro x hx
    exact mem_map.mpr ⟨_,(mem_filter.mp (hi hx)).2,b.val.symm_apply_apply _⟩
  intro I hi
  have ic := (mem_powersetCard.mp hi).2
  let M := (R.card:ℝ)^32 * ((1+(n:ℝ)⁻¹) * (n.descFactorial 64:ℝ)⁻¹)
  have mp : 0 ≤ M := by unfold M;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.return_small hm hu ic hd) mp)
  rw [Babai.Law.independent_prob,mul_comm _ M,Babai.Law.prob,←μ.scale]
  apply μ.mono
  intro W _
  have z : ∀ (P : A n → Prop), (∀ v, ¬ P v) → μ.prob P ≤ 0 := by
    intro P hp
    exact μ.cap _ _ (fun v _ => (bit_no (hp v)).le)
  by_cases e : returnsTo u I D W
  · rw [bit_yes e,mul_one]
    by_cases c : Uncrossed f (b*signal u W).val I
    · have r := h.trial.repeats
      exact le_trans (μ.prob_mono fun _ _ a => a.2.2)
        (h.spread.matches (by positivity) (by omega) ic c R)
    exact (z _ (fun _ a => c a.2.1)).trans mp
  rw [bit_no e,mul_zero]
  exact z _ (fun _ a => e a.1)

end Draw
end Diameter250.Code
end
end

section
/- Improved/Moment.lean -/
/-!
# A truncated exponential moment for disjoint endpoints

Given the first permutation, all the matches whose second endpoints
fall outside the candidate segment already have disjoint endpoints.
Only subsets up to the target number of matches need to be sampled.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
open Classical
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}
variable {G : Type*} {B : Finset G} {μ : Babai.Law B} {σ : G → A n}
  {ε a : ℝ} {T : Finset (Fin n)}

def outside (T : Finset (Fin n)) (R : Finset (Fin n × Fin n))
    (f g : Perm (Fin n)) (V : A n) :=
  (matchesOn T R f g V).filter fun z => g z ∉ T.map f.toEmbedding

lemma power_sum (T : Finset (Fin n)) (a : ℝ) :
    ∑ U ∈ T.powerset, a^U.card = (1+a)^T.card := by
  simpa only [prod_const] using (Finset.prod_one_add (f:=fun _ => a) T).symm

lemma score_mean (h : Spread μ σ k ε) (he : 0 ≤ ε) (hk : 2*q ≤ k)
    (hp : 0 < (n:ℝ)) (f g : Perm (Fin n)) (R : Finset (Fin n × Fin n))
    (hgap : 200*q ≤ n) (ha : 0 ≤ a) :
    (1+a)^q * μ.prob (fun b => q ≤ (outside T R f g (σ b)).card) ≤
      (1+ε)*(1+a*R.card/(99/100*(n:ℝ))^2)^T.card := by
  let D := T.powerset.filter (fun U => Uncrossed f g U ∧ U.card ≤ q)
  let F (U : Finset (Fin n)) (b : G) := a^U.card * bit (matched σ f g R U b)
  have pp (U : Finset (Fin n)) (b : G) : 0 ≤ F U b :=
    mul_nonneg (by positivity) (bit_pos _)
  refine le_trans (μ.markov (f:=fun b => ∑ U ∈ D, F U b)
    (fun b _ => sum_nonneg (fun U _ => pp U b)) ?_) ?_
  · intro b _ hb
    obtain ⟨X,hX,hc⟩ := exists_subset_card_eq hb
    have hM : X ⊆ matchesOn T R f g (σ b) := hX.trans (filter_subset _ _)
    have sub : X ⊆ T := hM.trans (filter_subset _ _)
    have hD : X.powerset ⊆ D := by
      intro U hu
      have u := mem_powerset.mp hu
      refine mem_filter.mpr ⟨mem_powerset.mpr (u.trans sub),?_,(card_le_card u).trans hc.le⟩
      intro x hx y hy eq
      exact (mem_filter.mp (hX (u hy))).2 (mem_map.mpr ⟨x,sub (u hx),eq⟩)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hD (fun U _ _ => pp U b))
    rw [←hc,←power_sum]
    refine sum_le_sum fun U hu => ?_
    have yes : matched σ f g R U b := fun z hz =>
      (mem_filter.mp (hM (mem_powerset.mp hu hz))).2.2
    exact (show a^U.card = F U b by unfold F;rw [bit_yes yes,mul_one]).le
  rw [μ.linear_sum D F,←power_sum,Finset.mul_sum]
  refine le_trans (b:=∑ U ∈ D, (1+ε)*(a*R.card/(99/100*(n:ℝ))^2)^U.card) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  refine sum_le_sum fun U hu => ?_
  obtain ⟨unc,le⟩ := (mem_filter.mp hu).2
  have z := h.matches he (by omega : 2*U.card ≤ k) rfl unc R
  have fall := falling (by omega : 200*U.card ≤ n)
  have dp : 0 < (n.descFactorial (2*U.card):ℝ) := lt_of_lt_of_le (by positivity) fall
  unfold F
  rw [μ.scale]
  apply le_trans (mul_le_mul_of_nonneg_left z (by positivity))
  rw [div_pow,mul_pow,div_eq_mul_inv]
  have iv := one_div_le_one_div_of_le (by positivity) fall
  rw [one_div,one_div] at iv
  calc
    _ ≤ a^U.card * ((R.card:ℝ)^U.card * ((1+ε)*(((99/100*(n:ℝ))^2)^U.card)⁻¹)) := by
      gcongr
    _ = _ := by ring

end Diameter250.Code
end
end

section
/- Improved/Uncrossed.lean -/
/-!
# Paying for all possible images of one letter

We save a factor m times n^0.094 for each false candidate. A commuting
permutation must send a letter to one of the same period.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n t m q : ℕ} {T : Finset (Fin n)}

lemma light_small (w : A n) (m t : ℕ) :
    (quota n m t:ℝ)*((light w (lightCap n m t)).card:ℝ) ≤ (n:ℝ)*m := by
  have v := light_le w (lightCap n m t)
  have z := Nat.mul_le_mul_left n (Nat.div_mul_le_self (1000000*m) (quota n m t))
  change n * (lightCap n m t * quota n m t) ≤ n*(1000000*m) at z
  exact_mod_cast (show quota n m t*(light w (lightCap n m t)).card ≤ n*m by
    nlinarith only [Nat.mul_le_mul_right (quota n m t) v,z])

lemma light_two (w : A n) (m t : ℕ) :
    2*((light w (lightCap n m t)).card:ℝ) ≤ (n:ℝ)*m :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast quota_least n m t) (Nat.cast_nonneg _)).trans
    (light_small w m t)

lemma score_price (h : Trial n m t q) (w : A n) :
    ∃ a : ℝ, 0 ≤ a ∧ (t:ℝ)*(a*(light w (lightCap n m t)).card/(99/100*(n:ℝ))^2) ≤
      log (1+a)*((6*q-108:ℕ):ℝ) - log m - 98/1000*log n := by
  obtain ⟨a,ap,pay⟩ := h.pay
  refine ⟨a,ap,?_⟩
  have np := h.room.pos
  have rp : 0 < (quota n m t:ℝ) := Nat.cast_pos.mpr (by have := quota_least n m t;omega)
  apply le_of_mul_le_mul_left _ rp
  apply le_trans _ pay
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) np]
  have u := light_small w m t
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (t:ℝ)*n*a by positivity),
    show 0 ≤ (t:ℝ)*m*n^2*a by positivity]

namespace Draw
variable {B : Finset (A n)} {μ : Babai.Law B} (h : Draw μ m t q)
include h

lemma light_bound (ht : T.card = t) (w : A n) (f g : Perm (Fin n)) :
    μ.prob (fun V => 6*q-108 ≤ (outside T (light w (lightCap n m t)) f g V).card) ≤
      1/(10000*(m:ℝ)*cost n) := by
  have np := h.trial.room.pos
  have mp := h.trial.mp
  have cp := cost_pos h.trial.room
  obtain ⟨a,ap,pay⟩ := score_price h.trial w
  let R := light w (lightCap n m t)
  let b : ℝ := a*R.card/(99/100*(n:ℝ))^2
  have bp : 0 ≤ b := by unfold b;positivity
  have ht' := score_mean (T:=T) h.spread (by positivity) (by omega : 2*(6*q-108) ≤ 12*q)
    np f g R (by have := h.trial.gap;omega) ap
  rw [ht] at ht'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1+a)^(6*q-108) by positivity)
  apply le_trans ht'
  change (1+(n:ℝ)⁻¹)*(1+b)^t ≤ (1+a)^(6*q-108)*(1/(10000*(m:ℝ)*cost n))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < 10000*(m:ℝ)*cost n)]
  apply le_trans (b:=(20000*(m:ℝ)*cost n)*(1+b)^t)
  · linarith only [mul_le_mul_of_nonneg_right h.error_le
      (show 0 ≤ (m:ℝ)*cost n*(1+b)^t by positivity)]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) cp.ne',log_mul (by norm_num) mp.ne',log_pow,log_pow]
  have z : log (1+b) ≤ b := by linarith only [log_le_sub_one_of_pos (show 0 < 1+b by positivity)]
  change (t:ℝ)*b ≤ _ at pay
  rw [cost,log_rpow np]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) t),pay,
    h.trial.room.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20000)]

end Draw
end Diameter250.Code
end
end

section
/- Improved/Decode.lean -/
/-!
# Recovering the value at a point on a long cycle

For each wrong value at a given point we only have to consider one
representative. A centralising element's action there determines its action
along the full segment.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {S : Finset (A n)} {r : ℝ}
variable {B U : Finset (A n)} {μ : Babai.Law B} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

namespace Draw
variable (h : Draw μ m t q)
include h

lemma allow (a : ℝ) (ha : 0 ≤ a) : a/(10000*(n:ℝ)) ≤ a/(10000*(m:ℝ)*cost n) := by
  have mp := h.trial.mp
  have cp := cost_pos h.trial.room
  apply div_le_div_of_nonneg_left ha (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold cost
  refine (mul_le_mul_of_nonneg_right h.trial.high cp.le).trans ?_
  rw [cost,←rpow_add h.trial.room.pos]
  exact (rpow_le_rpow_of_exponent_le h.trial.room.one.le (by norm_num : 804/1000+94/1000 ≤ (1:ℝ))).trans (rpow_one _).le

lemma left_false_bound (ht : T.card = t) (hwrong : ∀ z ∈ T, a.val z ≠ d.val z)
    (b u : A n) :
    (μ.independent μ).prob (leftTest T 2 a b u d) ≤ 3/(10000*(m:ℝ)*cost n) := by
  rw [Babai.Law.independent_swap,Babai.Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) ((h.graph_bound ht u ((V*b)⁻¹).val
    ((V*b)⁻¹*(a⁻¹*d)).val).trans ((show (1:ℝ)/(10000*(n:ℝ)) ≤ 3/(10000*(n:ℝ)) by gcongr;norm_num).trans
      (h.allow 3 (by norm_num))))
  intro W _ he
  exact (show 3*4 ≤ 6*2 by decide).trans ((show 6*2 ≤
    (leftScore T (readLeft (word a b u W V) (V*b)) d).card from he).trans
    (card_le_card (left_false hwrong)))

lemma right_false_bound (ht : T.card = t) (ha : a*w = w*a)
    (hwrong : ∀ z ∈ T, b.val z ≠ d.val z) (hu : (fixed u).card = m) :
    (μ.independent μ).prob (rightTest T w (lightCap n m t) q a b u d) ≤ 3/(10000*(m:ℝ)*cost n) := by
  let R := light w (lightCap n m t)
  have sz : (t:ℝ)*R.card ≤ 5*log (n:ℝ)*(n:ℝ)^2 := by
    have p := h.trial.room.pos
    unfold R
    linarith only [mul_le_mul_of_nonneg_left (light_two w m t) (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_right h.trial.above p.le,mul_nonneg h.trial.room.plus.le (sq_nonneg (n:ℝ))]
  let P (p : A n × A n) := 3*32 ≤ (overlap T R d.val b u p.1 p.2).card
  let Q (p : A n × A n) := rightTest T w (lightCap n m t) q a b u d p ∧ ¬P p
  rw [show (3:ℝ)/(10000*(m:ℝ)*cost n) = 1/(10000*(m:ℝ)*cost n) +
      (1/(10000*(m:ℝ)*cost n) + 1/(10000*(m:ℝ)*cost n)) by ring]
  refine le_trans ((μ.independent μ).split_le (P:=P) (Q:=Q) ?_)
    (add_le_add ((h.rare_overlap ht h.trial.upperM hu d.val b sz).trans (h.allow 1 (by norm_num))) ?_)
  · intro p _ he
    exact or_iff_not_imp_left.mpr (fun hp => ⟨he,hp⟩)
  have cp := cost_pos h.trial.room
  refine μ.conditional μ (by positivity) ((h.graph_bound ht u 1 (b⁻¹*d).val).trans (h.allow 1 (by norm_num))) ?_
  intro W _ hW
  refine le_trans (μ.prob_mono ?_) (h.light_bound ht w d.val (b*signal u W).val)
  rintro V _ ⟨he,ho⟩
  have hc : 6*q ≤ (rightScore T w (lightCap n m t) (word a b u W V) V d).card := he
  have hd := hc.trans ((card_le_card (right_false ha hwrong)).trans (card_union_le _ _))
  change ¬ 3*32 ≤ (overlap T R d.val b u W V).card at ho
  change 6*q-108 ≤ (outside T R d.val (b*signal u W).val V).card
  have hh : (matchesOn T R d.val (b*signal u W).val V).card ≤
      (overlap T R d.val b u W V).card + (outside T R d.val (b*signal u W).val V).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro z hz
    by_cases e : (b*signal u W).val z ∈ T.map d.val.toEmbedding
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,e⟩)
  unfold R at *
  omega

end Draw

lemma decode_bound {G : Type*} {C : Finset G} (ν : Babai.Law C) (P : A n → G → Prop)
    {Y : Finset (Fin n)} (hy : ∀ d ∈ U, d.val x ∈ Y) (hY : Y.card ≤ m) (mp : 0 < (m:ℝ))
    (he : ∀ c ∈ U, ∀ d ∈ U, c.val x = d.val x → ∀ g, P c g ↔ P d g)
    (cp : 0 < cost n)
    (hd : ∀ d ∈ U, a.val x ≠ d.val x → ν.prob (P d) ≤ 3/(10000*(m:ℝ)*cost n)) :
    ν.prob (fun g => P a g ∧ ¬ Decodes U x a (fun d => P d g)) ≤ 1/2*(cost n)⁻¹ := by
  let Q (y : Fin n) (g : G) := ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y ∧ P d g
  have hq (y) (_ : y ∈ Y) : ν.prob (Q y) ≤ 3/(10000*(m:ℝ)*cost n) := by
    by_cases h : ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y
    · obtain ⟨d,hU,rfl,hy⟩ := h
      refine le_trans (ν.prob_mono ?_) (hd d hU hy)
      rintro g _ ⟨c,hc,e,_,hp⟩
      exact (he _ hc _ hU e _).mp hp
    apply ν.cap
    intro g _
    rw [bit_no (show ¬ Q y g from fun ⟨d,hU,e,hy,_⟩ => h ⟨d,hU,e,hy⟩)]
    positivity
  let bad (g : G) := ∃ d ∈ U, a.val x ≠ d.val x ∧ P d g
  have hb : ν.prob bad ≤ (m:ℝ)*(3/(10000*(m:ℝ)*cost n)) := by
    apply le_trans (ν.union_bound Y Q
      (P:=bad) (fun _ _ ⟨d,hU,hx,hp⟩ => ⟨_,hy d hU,d,hU,rfl,hx,hp⟩) hq)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY) (by positivity)
  have hc : (m:ℝ)*(3/(10000*(m:ℝ)*cost n)) ≤ 1/2*(cost n)⁻¹ := by
    rw [← mul_div_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) cp]
    linarith only [mul_pos mp cp]
  refine le_trans (ν.prob_mono ?_) (hb.trans hc)
  rintro g _ ⟨ht,hg⟩
  by_contra hbad
  exact hg ⟨ht,fun d hU hp => by
    by_contra hneq
    exact hbad ⟨d,hU,Ne.symm hneq,hp⟩⟩

def Readable (U : Finset (A n)) (w : A n) (m t q : ℕ)
    (a b u : A n) (p : A n × A n) (x : Fin n) : Prop :=
  Decodes U x a (fun d => leftTest (segment w x t) 2 a b u d p) ∧
  Decodes U x b (fun d => rightTest (segment w x t) w m q a b u d p)

lemma Readable.right_eq {a' b' u' : A n}
    (h : Readable U w m t q a b u (W,V) x)
    (h' : Readable U w m t q a' b' u' (W,V) x)
    (hb' : b' ∈ U) (he : word a b u W V = word a' b' u' W V) :
    b.val x = b'.val x := by
  symm
  apply h.2.2 _ hb'
  change 6*q ≤ (rightScore _ _ _ (word a b u W V) _ _).card
  rw [he]
  exact h'.2.1

lemma Readable.left_eq {a' u' : A n}
    (h : Readable U w m t q a b u (W,V) x)
    (h' : Readable U w m t q a' b u' (W,V) x)
    (ha' : a' ∈ U) (he : word a b u W V = word a' b u' W V) :
    a.val x = a'.val x := by
  symm
  apply h.1.2 _ ha'
  change 6*2 ≤ (leftScore _ (readLeft (word a b u W V) _) _).card
  rw [he]
  exact h'.1.1

theorem Draw.decode (h : Draw μ m t q) {N : ℕ} (f : Palette w N m)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n) (hx : t ≤ period w x) :
    (cost n)⁻¹ ≤ (μ.independent μ).prob (fun p => Readable U w (lightCap n m t) t q a b u p x) := by
  have loc : ∀ d ∈ U, d.val x ∈ colour w (period w x) :=
    fun d hd => mem_colour.mpr (period_commutes (hc d hd) x)
  have cap := f.colour_le (period_pos w x) (period_le w x)
  let T := segment w x t
  have ht : T.card = t := segment_card hx
  have hl : (μ.independent μ).prob
      (fun p => leftTest T 2 a b u a p ∧ ¬ Decodes U x a (fun d => leftTest T 2 a b u d p)) ≤ 1/2*(cost n)⁻¹ := by
    refine decode_bound _ (leftTest T 2 a b u) loc cap h.trial.mp ?_
      (cost_pos h.trial.room) ?_
    · intro c hc' d hd' he p
      have e (R : A n) : leftScore T R c = leftScore T R d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold leftTest
      rw [e]
    intro d hd' he
    exact h.left_false_bound ht
      (fun _ hz => mt (segment_agree (hc _ ha) (hc _ hd') hz).mp he) _ _
  have hr : (μ.independent μ).prob
      (fun p => rightTest T w (lightCap n m t) q a b u b p ∧ ¬ Decodes U x b (fun d => rightTest T w (lightCap n m t) q a b u d p)) ≤ 1/2*(cost n)⁻¹ := by
    refine decode_bound _ (rightTest T w (lightCap n m t) q a b u) loc cap h.trial.mp ?_
      (cost_pos h.trial.room) ?_
    · intro c hc' d hd' he p
      have e (Z V : A n) : rightScore T w (lightCap n m t) Z V c = rightScore T w (lightCap n m t) Z V d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold rightTest
      rw [e]
    intro d hd' he
    exact h.right_false_bound ht (hc _ ha)
      (fun _ hz => mt (segment_agree (hc _ hb) (hc _ hd') hz).mp he) hu
  have good := h.both ht hu hh (hc _ ha) b
  let P (p : A n × A n) := Readable U w (lightCap n m t) t q a b u p x
  have d : 2*(cost n)⁻¹ ≤ (μ.independent μ).prob P + (1/2*(cost n)⁻¹ + 1/2*(cost n)⁻¹) := by
    refine good.trans (((μ.independent μ).split_le (P:=P) ?_).trans
      (add_le_add le_rfl (((μ.independent μ).split_le (fun _ _ h => h)).trans (add_le_add hl hr))))
    rintro p _ ⟨l,r⟩
    by_cases h : P p
    · exact Or.inl h
    right
    rcases not_and_or.mp h with h|h
    · exact Or.inl ⟨l,h⟩
    exact Or.inr ⟨r,h⟩
  change _ ≤ (μ.independent μ).prob P
  linarith only [d]

end Diameter250.Code
end
end

section
/- Improved/SignalCost.lean -/
/-!
# The common divisor pays for itself

Write b for the preliminary power, and m for the largest fixed set
among the subsequent powers. Almost all the new periods are at most
m/b, and each occurs at most m times. In particular b n ≤ 2 m².
This allows a single budget n^2.72 to pay for all the products of periods
and the covering moduli, including the preliminary power.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n b m t q : ℕ} {u : A n}
variable (g : Reduced u b) (h : Palette (u^b) (Cover.capN n/b) m)
include g h

lemma original (x : Fin n) : period u x ≤ m := by
  have hp := period_pos u x
  have hd := period_le u x
  have a := h.maximum _ hp (hd.trans h.enough)
  refine (period_le_colour u x).trans ((card_le_card ?_).trans a)
  intro y hy
  exact mem_fixed.mpr (period_dvd.mpr ((period_pow_dvd u y g.pos).trans
    ((mem_colour.mp hy).dvd)))

lemma shorter :
    ∃ E : Finset (Fin n), 10^8*E.card ≤ n ∧ ∀ x ∉ E, period (u^b) x ≤ m/b := by
  obtain ⟨E,he,good⟩ := g.common
  refine ⟨E,he,fun x hx => (Nat.le_div_iff_mul_le g.pos).mpr ?_⟩
  rw [mul_comm,good x hx]
  exact original g h x

lemma joint : b*n ≤ 2*m^2 := by
  obtain ⟨E,he,good⟩ := shorter g h
  have num : (univ \ E).card ≤ m * (Icc 1 (m/b)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f:=period (u^b))
      (fun x hx => mem_Icc.mpr ⟨period_pos _ _,good x (mem_sdiff.mp hx).2⟩) m ?_
    intro d hd
    by_cases e : d ≤ n
    · exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans
        (h.colour_le (mem_Icc.mp hd).1 e)
    rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun x hx =>
      e ((mem_filter.mp hx).2.symm.le.trans (period_le _ _))))]
    exact Nat.zero_le _
  rw [Nat.card_Icc,Nat.add_sub_cancel] at num
  have sub := card_sdiff_add_card_eq_card (subset_univ E)
  rw [card_univ,Fintype.card_fin] at sub
  have size : n ≤ 2*(m*(m/b)) := by omega
  calc
    _ ≤ b*(2*(m*(m/b))) := Nat.mul_le_mul_left _ size
    _ = 2*m*(m/b*b) := by ring
    _ ≤ 2*m*m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self m b)
    _ = _ := by ring

lemma short_fee (tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) (sc : Trial n m t q) :
    (b:ℝ)*t ≤ (n:ℝ)^(805/1000:ℝ) ∧ t^(portion n m) ≤ Cover.capN n/b := by
  have hn := sc.room
  have np := hn.pos
  have mp := sc.mp
  have lp := hn.plus
  have near : (b:ℝ)*t ≤ 18*log (n:ℝ)*m := by
    apply le_of_mul_le_mul_right _ mp
    apply le_trans (b:=(b:ℝ)*(9*log n*n)) (by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left sc.above (by positivity))
    have a : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast joint g h
    linarith only [mul_le_mul_of_nonneg_left a lp.le]
  constructor
  · have up : 18*log (n:ℝ) ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ)=9+1 by decide,pow_succ]
      exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
        (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (9:ℕ) ≠ 0))) lp.le
    exact near.trans ((mul_le_mul up tight (Nat.cast_nonneg _) (by positivity)).trans
      (hn.power (by norm_num)))
  rw [Nat.le_div_iff_mul_le g.pos,Cover.capN,Nat.le_floor_iff (by positivity)]
  push_cast
  have t0 : 0 < (t:ℝ) := Nat.cast_pos.mpr sc.range.pos
  have ts : (t:ℝ)^(portion n m-2) ≤ (n:ℝ)^(10005/10000:ℝ) := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow np]
    have z := log_le_log (by positivity) sc.above
    rw [log_mul t0.ne' mp.ne',log_mul (by positivity) np.ne',log_mul (by norm_num) lp.ne'] at z
    unfold portion
    split <;> rename_i x <;> norm_num <;>
      linarith only [z,x,sc.lower,hn.long,hn.logs,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)]
  have mult : 162*log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ)=8+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
      (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (8:ℕ) ≠ 0))) (sq_nonneg _)
  calc
    _ = b*(t:ℝ)*((t:ℝ)*(t:ℝ)^(portion n m-2)) := by
      unfold portion; split <;> norm_num <;> ring
    _ ≤ 18*log n*m*((t:ℝ)*t^(portion n m-2)) := mul_le_mul_of_nonneg_right near (by positivity)
    _ = 18*log n*(t*m)*(t:ℝ)^(portion n m-2) := by ring
    _ ≤ 18*log n*(9*log n*n)*(n:ℝ)^(10005/10000:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left sc.above (by positivity)) ts (by positivity) (by positivity)
    _ = 162*log n^2 * ((n:ℝ)^(10005/10000:ℝ)*n) := by ring
    _ ≤ log n^10 * ((n:ℝ)^(10005/10000:ℝ)*n) := mul_le_mul_of_nonneg_right mult (by positivity)
    _ ≤ _ := by
      rw [←rpow_add_one np.ne']
      exact hn.power (by norm_num)

end Diameter250.Code
end
end

section
/- Improved/Choice.lean -/
/-!
# Choosing a useful segment

If enough letters already have long periods, take two periods
at a time. Otherwise restrict to periods below the first cut, which
allows four or five at once. In that case a shorter segment suffices.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n m t q N H : ℕ} {w : A n}

def goodLetters (w : A n) (t : ℕ) := univ \ shortCycles w t

lemma card_letters (w : A n) (t : ℕ) :
    (goodLetters w t).card + (shortCycles w t).card = n := by
  simpa [goodLetters] using card_sdiff_add_card_eq_card
    (subset_univ (shortCycles w t))

lemma short_count (hn : Room n) (f : Palette w N m) {b : ℕ} (bp : 0 < b)
    (hN : Cover.capN n/b ≤ N) (price : (b:ℝ)*span n m false ≤ (n:ℝ)^(805/1000:ℝ))
    (e : Cover.Enough n)
    (hmax : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ)) :
    1000*(shortCycles w (span n m false)).card ≤ 995*n := by
  let t := span n m false
  obtain ⟨ht,_,cost⟩ := time hn f.root_le hmax false
  norm_num [signalSize] at cost
  change 1000*(shortCycles w t).card ≤ 995*n
  obtain ⟨U,hU,hu,hc⟩ := Cover.cover hn e ht bp price hN f.enough
  have hs : shortCycles w t ⊆ U.biUnion fun b => fixed (w^b) := by
    intro x hx
    obtain ⟨a,ha,div⟩ := hc _ (period_pos w x) (le_of_lt (mem_filter.mp hx).2)
    exact mem_biUnion.mpr ⟨a,ha,mem_fixed.mpr (period_dvd.mpr div)⟩
  have hd : (shortCycles w t).card ≤ U.card * m := by
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using Finset.sum_le_sum (s:=U)
      (fun a ha => f.maximum a (hu a ha).1 (hu a ha).2)
  have np := hn.pos
  have lp := hn.plus
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht.pos
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (sqrt_pos_of_pos np) f.root_le
  have ml := log_le_log (sqrt_pos_of_pos np) f.root_le
  rw [log_sqrt np.le] at ml
  have mn := (mul_le_mul_of_nonneg_left hmax (by norm_num : (0:ℝ) ≤ 1000000000)).trans hn.tiny
  have le : log (m:ℝ) ≤ log (n:ℝ) := log_le_log mp (by linarith only [mn,mp])
  have cap : (t:ℝ)*m ≤ 2*log (n:ℝ)*n := cost.trans
    (mul_le_mul_of_nonneg_right (by linarith only [le,lp]) np.le)
  have tl := log_le_log (by positivity) cap
  rw [log_mul tp.ne' mp.ne',log_mul (by positivity) np.ne',log_mul (by norm_num) lp.ne'] at tl
  have c : 956/1000*log (n:ℝ) + 359/100*(1+log (t:ℝ)) ≤
      4551/1000*log (n:ℝ) - 359/100*log (m:ℝ) := by
    linarith only [tl,hn.long,hn.logs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cross : (689:ℝ)/1000*log (m:ℝ) * (4551/1000*log (n:ℝ) - 359/100*log (m:ℝ)) ≤
      995/1000*log (n:ℝ)^2 := by
    nlinarith only [sq_nonneg (log (m:ℝ)-4551/7180*log (n:ℝ)),sq_nonneg (log (n:ℝ))]
  have price := mul_le_mul cost c
    (show 0 ≤ 956/1000*log (n:ℝ) + 359/100*(1+log (t:ℝ)) from
      add_nonneg (by positivity) (mul_nonneg (by norm_num) (add_nonneg zero_le_one
        (Real.log_nonneg (Nat.one_le_cast.mpr ht.pos))))) (by
          have : 0 ≤ log (m:ℝ) := by linarith
          positivity)
  have hb : ((shortCycles w t).card:ℝ) ≤ (U.card:ℝ)*m := by exact_mod_cast hd
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos lp)
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (log (n:ℝ))),
    mul_le_mul_of_nonneg_right hU mp.le,price,mul_le_mul_of_nonneg_right cross np.le]

variable (h : Palette w N m)
include h

lemma tally (U : Finset ℕ) (hu : U ⊆ Ioc 0 t) (hn : 0 < t)
    (hcap : t^H ≤ N) (hs : U.card ≤ H) :
    ∑ d ∈ U, (colour w d).card ≤ m := by
  have hd : (U : Set ℕ).PairwiseDisjoint (colour w) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun _ ha hb => hne ((mem_colour.mp ha).symm.trans (mem_colour.mp hb))
  rw [← card_biUnion hd]
  refine (card_le_card ?_).trans (h.fixed_union U (fun _ ha => mem_Ioc.mp (hu ha)) hn hcap hs)
  intro x hx
  obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨d,hd,colour_fixed dvd_rfl hx⟩

theorem near_heavy (hn : 0 < t) (hH : 0 < H) (hcap : t^H ≤ N) :
    ((heavy w H m) ∩ shortCycles w t).card ≤ m := by
  let U := (Ioc 0 t).filter fun d => m < H*(colour w d).card
  have hu : U ⊆ Ioc 0 t := filter_subset _ _
  have hs : U.card < H := by
    by_contra! hbig
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hbig
    have hb := tally h T (hT.trans hu) hn hcap ht.le
    have hc : ∑ _ ∈ T, m < ∑ d ∈ T, H*(colour w d).card :=
      sum_lt_sum_of_nonempty (Finset.card_pos.mp (ht.symm ▸ hH))
        (fun _ hd => (mem_filter.mp (hT hd)).2)
    rw [sum_const,smul_eq_mul,ht,← Finset.mul_sum] at hc
    exact hc.not_ge (Nat.mul_le_mul_left H hb)
  refine (card_le_card ?_).trans (card_biUnion_le.trans (tally h _ hu hn hcap hs.le))
  intro x hx
  exact mem_biUnion.mpr ⟨period w x,mem_filter.mpr ⟨mem_Ioc.mpr ⟨period_pos w x,
    (mem_filter.mp (mem_inter.mp hx).2).2.le⟩,(mem_filter.mp (mem_inter.mp hx).1).2⟩,mem_colour.mpr rfl⟩



omit h in
lemma cap_heavy (w : A n) (m t : ℕ) :
    heavy w 1000000 (lightCap n m t) = heavy w (quota n m t) m := by
  ext x
  simp only [lightCap,quota,portion]
  split_ifs <;> simp only [heavy,mem_filter] <;> exact and_congr_right fun _ => by omega

omit h in
lemma long_cut {b : ℕ} (bp : 0 < b) (bb : b ≤ n) (hn : Room n)
    (hm : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    (m/b+1)^2 ≤ Cover.capN n/b := by
  rw [Nat.le_div_iff_mul_le bp]
  rcases le_or_gt b m with e|e
  · have step : (m/b+1)*b ≤ 2*m := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self m b
      omega
    apply le_trans _ (show (2*m)^2 ≤ Cover.capN n from ?_)
    · apply le_trans _ (Nat.pow_le_pow_left step 2)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (le_self_pow₀ bp (by decide))
    rw [Cover.capN,Nat.le_floor_iff (by positivity)]
    push_cast
    rw [mul_pow]
    have hp : (2:ℝ)^2 ≤ log (n:ℝ)^10 :=
      le_trans (by linarith only [hn.long])
        (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (10:ℕ) ≠ 0))
    apply (mul_le_mul hp (pow_le_pow_left₀ (by positivity) hm 2)
      (by positivity) (by positivity)).trans
    rw [←rpow_mul_natCast hn.pos.le]
    exact hn.power (by norm_num)
  rw [Nat.div_eq_of_lt e,zero_add,one_pow,one_mul]
  exact bb.trans ((le_self_pow₀ (by omega : 1 ≤ n) (by decide : (2:ℕ) ≠ 0)).trans
    (Cover.sq_le_cap (by omega)))

omit h in
theorem choices {u : A n} {b : ℕ} (g : Reduced u b) (f : Palette (u^b) (Cover.capN n/b) m)
    (hn : Room n) (e : Cover.Enough n)
    (tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    ∃ t q, Trial n m t q ∧ n ≤ 100000000*(goodLetters (u^b) t).card ∧
      1000000*(heavy (u^b) 1000000 (lightCap n m t)).card ≤ n := by
  have hmax : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ) := tight.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  let w := u^b
  let t := span n m true
  have big := trial hn f.root_le tight true
  have mp := big.1.rare
  by_cases good : n ≤ 100000000*(goodLetters w t).card
  · refine ⟨_,_,big.1,good,?_⟩
    rw [cap_heavy,big.2]
    change 1000000*(heavy w 2 m).card ≤ n
    obtain ⟨E,few,short⟩ := shorter g f
    have sub : heavy w 2 m ⊆ (heavy w 2 m ∩ shortCycles w (m/b+1)) ∪ E := by
      intro x hx
      by_cases hx' : x ∈ E
      · exact mem_union_right _ hx'
      exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_filter.mpr
        ⟨mem_univ _,Nat.lt_succ_of_le (short x hx')⟩⟩)
    have a := near_heavy f (Nat.succ_pos (m/b)) (by decide : 0 < 2)
      (long_cut g.pos g.top hn tight)
    have d := (card_le_card sub).trans (card_union_le _ _)
    change (heavy w 2 m ∩ shortCycles w (m/b+1)).card ≤ m at a
    omega
  obtain ⟨sm,hs⟩ := trial hn f.root_le tight false
  refine ⟨_,_,sm,?_,?_⟩
  · have a := short_count hn f g.pos le_rfl (short_fee g f tight sm).1 e hmax
    have c := card_letters w (span n m false)
    change 1000*(shortCycles w (span n m false)).card ≤ 995*n at a
    change n ≤ 100000000*(goodLetters w (span n m false)).card
    omega
  rw [cap_heavy,hs]
  change 1000000*(heavy w (portion n m) m).card ≤ n
  have tp : 0 < t := big.1.range.pos
  have a := near_heavy f tp (by unfold portion; split <;> decide : 0 < portion n m) (short_fee g f tight big.1).2
  have sub : heavy w (portion n m) m ⊆ (heavy w (portion n m) m ∩ shortCycles w t) ∪ goodLetters w t := by
    intro x hx
    by_cases hx' : x ∈ shortCycles w t
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,hx'⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hx'⟩)
  have d := (card_le_card sub).trans (card_union_le _ _)
  change (heavy w (portion n m) m ∩ shortCycles w t).card ≤ m at a
  omega

end Diameter250.Code
end
end
