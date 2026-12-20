import Quantitative.Paths
import Quantitative.Fine

/-!
# Producing permutations with large support

For most intermediate sets U the actual readout distribution is close on
single arrows to the conjugation-invariant model off U. On each such U
use at most 32 actual readouts to move almost all the other points.
The next application of the nested comparison uses the product as a
single fixer. This keeps the number of conjugates to be counted at four.
-/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Amplify
open Classical Nest Cube Paths Arrows Finish
variable {n k d m t j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
  {S B : Finset (A n)} {g : A n}
  {P Q D : Finset (Fin n)} {x y z : Fin n} {μ : Law B}
  {h : Finset (Fin n) → A n}
  {H K : Type*} {F : Finset H} {F' : Finset K} {κ : Law F} {κ' : Law F'}
  {V : H → Sym n} {V' : K → Sym n} {c : Fin (n+1)}

lemma diagonal (symm : SymmetricOff P κ V) (fix : ∀ w ∈ F, Fixes P (V w))
    (move : ∀ w ∈ F, n < 4*(V w).support.card) (hx : x ∉ P) :
    κ.prob (fun w => V w x = x) ≤ 3/4 := by
  have b (z : Fin n) : κ.prob (fun i => V i z ≠ z) ≤ κ.prob (fun i => V i x ≠ x) := by
    by_cases a : z ∈ P
    · exact κ.prob_mono (fun i hi e => (e (fix i hi z a)).elim)
    have c := symm (Equiv.swap z x) (swap_fixes a hx) (fun g => bit (g x ≠ x))
    refine le_of_eq (Eq.trans ?_ c)
    apply κ.prob_congr
    intro i _
    change V i z ≠ z ↔ (Equiv.swap z x * V i * (Equiv.swap z x)⁻¹) x ≠ x
    conv_rhs => rw [←show Equiv.swap z x z = x from Equiv.swap_apply_left _ _]
    simp
    simpa only [Equiv.swap_apply_left] using
      (not_congr (show Equiv.swap z x (V i z) = Equiv.swap z x z ↔ V i z = z from (Equiv.swap z x).apply_eq_iff_eq)).symm
  have l : (n:ℝ)/4 ≤ κ.mean (fun i => ((V i).support.card:ℝ)) := by
    apply κ.lower
    intro i hi
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
    exact_mod_cast (move i hi).le
  have f (i : H) : (V i).support = univ.filter (fun z => V i z ≠ z) := by ext; simp
  simp_rw [f] at l
  rw [κ.mean_count univ (fun z i => V i z ≠ z)] at l
  have e := l.trans (sum_le_sum (s:=univ) fun i _ => b i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have u : κ.prob (fun i => V i x ≠ x) = 1-κ.prob (fun i => V i x = x) :=
    κ.complement _
  rw [u] at e
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast Fin.pos x)
  linarith only [e]

lemma off_diagonal (symm : SymmetricOff P κ V) (hx : x ∉ P) (hy : y ∉ P)
    (ne : x ≠ y) (size : 10^6 ≤ (n:ℝ)-P.card) :
    κ.prob (fun w => V w x = y) ≤ 1/(2*10^5) := by
  let D := (insert x P)ᶜ
  have hc : (2:ℝ)*10^5 ≤ D.card := by
    unfold D
    rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ (insert x P)),
      card_insert_of_notMem hx,Nat.cast_succ]
    linarith only [size]
  let f := fun a => V a x
  have b : ∑ z ∈ D, κ.mass f z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => κ.prob_nonneg _)).trans_eq
      (κ.mass_sum f (fun _ _ => mem_univ _))
  have e : ∑ _z ∈ D, κ.prob (fun w => V w x = y) ≤ 1 := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) b
    intro z hz
    have h := mem_compl.mp hz
    exact symm.arrows hx hy ne hx (fun a => h (mem_insert_of_mem a))
      (fun a => h (mem_insert.mpr (.inl a.symm)))
  rw [sum_const,nsmul_eq_mul] at e
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*10^5),mul_comm]
  exact (mul_le_mul_of_nonneg_right hc (κ.prob_nonneg _)).trans e

lemma single_arrow (cmp : Compared κ V κ' V' b δ) (hb : 1 ≤ b) (x y : Fin n) :
    κ.prob (fun a => V a x = y) ≤ κ'.prob (fun a => V' a x = y)+δ := by
  have z := (abs_le.mp (cmp {x} (by simpa) (Equiv.swap x y))).2
  simp only [Agrees,mem_singleton,forall_eq,Equiv.swap_apply_left] at z
  linarith only [z]


def remaining (P : Finset (Fin n)) (g : A n) : ℝ :=
  ((Pᶜ.filter fun x => g.val x = x).card:ℝ)

lemma outside_count (P : Finset (Fin n)) :
    (Pᶜ.card:ℝ) = (n:ℝ)-P.card := by
  rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ P)]

lemma covered (f : Fixes P g.val) :
    remaining P g + (moved g).card = (n:ℝ)-P.card := by
  have e : moved g = Pᶜ.filter (fun x => ¬g.val x = x) := by
    ext x
    simp only [moved,Equiv.Perm.mem_support,mem_filter,mem_compl]
    exact ⟨fun h => ⟨fun j => h (f x j),h⟩,And.right⟩
  rw [e,remaining,←Nat.cast_add,card_filter_add_card_filter_not,outside_count]

lemma advance (symm : SymmetricOff P κ' V') (fix : ∀ w ∈ F', Fixes P (V' w))
    (move : ∀ w ∈ F', n < 4*(V' w).support.card)
    (size : 10^6 ≤ (n:ℝ)-P.card)
    (cmp : Compared κ V κ' V' b δ) (hb : 1 ≤ b) (tiny : δ ≤ 1/(2*10^5))
    (f : Fixes P g.val) :
    ∃ w ∈ F, (((Pᶜ.filter fun x => V w (g.val x) = x).card):ℝ) ≤
      4/5*remaining P g + ((n:ℝ)-P.card)/10^5 := by
  apply κ.choose_le
  rw [κ.mean_count Pᶜ (fun x w => V w (g.val x) = x)]
  have h (x) (hx : x ∈ Pᶜ) :
      κ.prob (fun w => V w (g.val x) = x) ≤ 4/5*bit (g.val x = x)+1/10^5 := by
    have a := mem_compl.mp hx
    apply (single_arrow cmp hb _ _).trans
    rcases eq_or_ne (g.val x) x with he|ne
    · rw [bit_yes he,he]
      linarith only [diagonal symm fix move a,tiny]
    have hz : g.val x ∉ P := fun p => ne (g.val.injective (f _ p))
    rw [bit_no ne]
    linarith only [off_diagonal symm hz a ne size,tiny]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,←mul_sum,bit_sum _ (fun x => g.val x = x),sum_const,nsmul_eq_mul,
    outside_count,remaining]
  exact le_of_eq (by ring)

lemma repeat_turn (symm : SymmetricOff P κ' V') (fix : ∀ w ∈ F', Fixes P (V' w))
    (move : ∀ w ∈ F', n < 4*(V' w).support.card)
    (size : 10^6 ≤ (n:ℝ)-P.card)
    (cmp : Compared κ V κ' V' b δ) (hb : 1 ≤ b) (tiny : δ ≤ 1/(2*10^5))
    (hr : 0 ≤ r)
    (word : ∀ w ∈ F, ∃ y ∈ ball S (4*r), y.val = V w ∧ Fixes P y.val) (j : ℕ) :
    ∃ g ∈ ball S (j*(4*r)), Fixes P g.val ∧
      remaining P g ≤ ((4/5:ℝ)^j+1/20000)*((n:ℝ)-P.card) := by
  induction j with
  | zero =>
    have f : Fixes P (1:A n).val := fun _ _ => rfl
    refine ⟨1,one_ball _ _,f,?_⟩
    rw [pow_zero]
    linarith only [covered f,size,Nat.cast_nonneg (α:=ℝ) (moved (1:A n)).card]
  | succ j ih =>
    obtain ⟨g,hg,f,u⟩ := ih
    obtain ⟨w,hw,e⟩ := advance symm fix move size cmp hb tiny f
    obtain ⟨y,hy,eq,a⟩ := word w hw
    refine ⟨y*g,?_,?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact mem_ball_mul (by positivity) (by positivity) hy hg
    · intro x hx
      change y.val (g.val x) = x
      rw [f x hx,a x hx]
    · have z : remaining P (y*g) ≤ 4/5*remaining P g + ((n:ℝ)-P.card)/10^5 := by
        rw [←eq] at e
        exact e
      rw [pow_succ]
      linarith only [u,z]


lemma heavy {μ : Law (ball S r)} (a : Blocks.Size n q) (hr : 0 ≤ r)
    (fix : Fixers S (2*r) u h) (size : (n:ℝ) ≤ 5*((n:ℝ)-P.card))
    (e : (above u P).Nonempty) (hb : 1 ≤ b)
    (ok : careful μ h u b (tolerance n b) P) :
    ∃ g ∈ ball S (128*r), Fixes P g.val ∧
      999/1000*((n:ℝ)-P.card) ≤ (moved g).card := by
  obtain ⟨s,t⟩ := tolerance_cond a b
  obtain ⟨c,w,z,cmp⟩ := (ok.close e).pick s (by positivity) t
  have pn : 10^7 ≤ (n:ℝ) := by
    linarith only [a.large.log,Real.log_le_self (Nat.cast_nonneg n)]
  have h1 : 10^6 ≤ (n:ℝ)-P.card := by linarith only [pn,size]
  have h2 : ((n:ℝ)^(b+5))⁻¹ ≤ 1/(2*10^5) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by linarith only [pn])
      (le_self_pow₀ a.large.one.le (by omega)))
  have keep (D) (hD : D ∈ above u P) (v : Sym n) :
      Fixes P (readout h D v) :=
    fun x j => readout_fixes fix (above_mem.mp hD).1 v ((above_mem.mp hD).2 j)
  obtain ⟨g,hg,f,rho⟩ := repeat_turn (cond_sym (invariant e h) z)
    (fun _ hw => keep _ (mem_product.mp (mem_filter.mp hw).1).1 _)
    (fun _ hw => readout_moves fix (above_mem.mp (mem_product.mp (mem_filter.mp hw).1).1).1 _)
    h1 cmp hb h2 (S:=S) hr (fun y hy => by
      obtain ⟨hd,hv⟩ := mem_product.mp (mem_filter.mp hy).1
      obtain ⟨g,hg,gx⟩ := readout_word fix (above_mem.mp hd).1 hr (by positivity) hv
      refine ⟨g,ball_mono (by linarith) hg,gx,?_⟩
      rw [gx]
      exact keep _ hd _) 32
  refine ⟨g,ball_mono (by norm_num;linarith) hg,f,?_⟩
  linarith only [rho,covered f,h1]

def ample (n u : ℕ) (g : A n) : Prop :=
  999/1000*((n:ℝ)-u) ≤ (moved g).card

structure HeavyFixers (S : Finset (A n)) (r : ℝ) (u : ℕ) (h : Finset (Fin n) → A n)
    : Prop extends Fixers S (128*r) u h where
  top : u ≤ n
  common : (Law.uniform (layer_ready top)).prob (fun U => ¬ample n u (h U)) ≤ 1/32


lemma supply {μ : Law (ball S r)} (a : Blocks.Size n q) (hr : 0 ≤ r) (far : Far S r)
    (idx : Nest.Range n k u j d) (law : μ.Mixes (Tuples n k) (precision n k))
    (e : d+2*b ≤ k) (hb : 1 ≤ b)
    (cost : (n:ℝ)^(3*b+2)*Nest.rate n k u j d ≤ 1/32*tolerance n b)
    (size : (n:ℝ) ≤ 5*((n:ℝ)-u))
    (fewer : j*log (n:ℝ) < volume S r) :
    ∃ H, HeavyFixers S r u H := by
  have np := Nat.cast_pos.mp a.large.pos
  obtain ⟨f,fix⟩ := far.fixing np hr fewer
  obtain ⟨f₀,fix₀⟩ := far.fixing np hr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr idx.ab.le) a.large.plus.le) fewer)
  let Good := careful μ f j b (tolerance n b)
  have select (U : Finset (Fin n)) :
      ∃ g : A n, U.card = u → g ∈ ball S (128*r) ∧ Fixes U g.val ∧
        n < 4*(moved g).card ∧ (Good U → ample n u g) := by
    by_cases cu : U.card = u
    · have fallback := fix₀.many U cu
      by_cases good : Good U
      · obtain ⟨g,hg,v,w⟩ := heavy a hr fix (by rw [cu];exact size)
          (above_ready (cu.le.trans idx.ab.le) idx.bn.le) hb good
        rw [cu] at w
        by_cases many : n < 4*(moved g).card
        · exact ⟨g,fun _ => ⟨hg,v,many,fun _ => w⟩⟩
        have hi : (moved g).card ≤ (moved (f₀ U)).card := by omega
        exact ⟨f₀ U,fun _ => ⟨ball_mono (by linarith) (fix₀.radius U cu),
          fix₀.fixes U cu,fallback,fun _ => w.trans (Nat.cast_le.mpr hi)⟩⟩
      exact ⟨f₀ U,fun _ => ⟨ball_mono (by linarith) (fix₀.radius U cu),
        fix₀.fixes U cu,fallback,fun e => (good e).elim⟩⟩
    exact ⟨1,fun e => (cu e).elim⟩
  choose H c using select
  refine ⟨H,⟨⟨fun U cu => (c U cu).1,fun U cu => (c U cu).2.1,
    fun U cu => (c U cu).2.2.1⟩,(idx.ab.trans idx.bn).le,?_⟩⟩
  refine le_trans ?_ (careful_fine idx e law (by unfold tolerance;positivity) cost f)
  exact Law.prob_mono _ fun U hu bad ok => bad ((c U (layer_mem.mp hu)).2.2.2 ok)

def target (n u : ℕ) (j : ℕ) := 999/1000*((n:ℝ)-u) ≤ j

lemma likely (f : HeavyFixers S r u h) (e : (above u P).Nonempty) :
    ((Law.uniform e).independent (randomPerm n)).prob
      (fun w => ¬target n u (idealTurn h w).support.card) ≤ 1/32 := by
  rw [Law.independent_prob]
  apply Law.cap
  intro D hd
  have size := (above_mem.mp hd).1
  have eq (v : Sym n) : (idealTurn h (D,v)).support.card =
      (moved (h (rename v D))).card := by
    have p := Equiv.Perm.support_conj (τ:=(h (rename v D)).val) (σ:=v⁻¹)
    rw [inv_inv] at p
    rw [idealTurn,readout,p,card_map]
  simp_rw [eq]
  let F := fun U => bit (¬ample n u (h U))
  change (randomPerm n).mean (fun v => F (rename v D)) ≤ 1/32
  rw [rename_mean,size]
  exact f.common



lemma good_size (likely : κ.prob (fun w => ¬target n u (V w).support.card) ≤ 1/32) :
    ∃ c : Fin (n+1), target n u c.val ∧
      3/4*((n:ℝ)+1)⁻¹ ≤ κ.prob (ofSize c V) := by
  let f := fun w => (⟨(V w).support.card, Nat.lt_succ_of_le
    (by simpa using card_le_univ (V w).support)⟩ : Fin (n+1))
  let OK := fun w => target n u (V w).support.card
  have h : 31/32 ≤ κ.prob OK := by
    rw [κ.complement] at likely
    unfold OK
    linarith only [likely]
  by_contra! no
  have b (c : Fin (n+1)) (_ : c ∈ univ) :
      κ.prob (fun w => f w = c ∧ OK w) ≤ 3/4*((n:ℝ)+1)⁻¹ := by
    by_cases a : target n u c.val
    · refine le_trans ?_ (no c a).le
      exact κ.prob_mono fun _ _ e => congrArg Fin.val e.1
    have z : κ.prob (fun w => f w = c ∧ OK w) = 0 := κ.zero_prob (fun w _ e => by
      apply a
      rw [←e.1]
      exact e.2)
    rw [z]
    positivity
  rw [κ.prob_cells f OK (fun _ _ => mem_univ _)] at h
  have e := h.trans (sum_le_sum b)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_left_comm,mul_inv_cancel₀ (by positivity)] at e
  norm_num at e

lemma transport (a : Blocks.Size n q) (l : Close κ V κ' V' b (tolerance n b))
    (h : κ'.prob (fun w => ¬target n u (V' w).support.card) ≤ 1/32) :
    ∃ c : Fin (n+1), target n u c.val ∧
      ∃ w : 0 < κ.prob (ofSize c V), ∃ z : 0 < κ'.prob (ofSize c V'),
      Transfer (κ.givenEvent w) V (κ'.givenEvent z) V' b
        (Joint.bank+Joint.bank) ((n:ℝ)^4)⁻¹ := by
  obtain ⟨c,k,hc⟩ := good_size h
  have p : 0 < ((n:ℝ)+1)⁻¹ := by positivity
  have cost := (tolerance_cond a b).2
  have t : 2*tolerance n b ≤ ((n:ℝ)+1)⁻¹/2 :=
    cost.trans (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ a.large.one.le)))
  have g : ((n:ℝ)+1)⁻¹/2 ≤ κ.prob (ofSize c V) := by
    linarith only [hc,(abs_le.mp (l.base c)).1,t]
  refine ⟨c,k,lt_of_lt_of_le (by positivity) g,lt_of_lt_of_le (by positivity) hc,_,
    by positivity,l.conditional _ _ (cost.trans (mul_le_mul_of_nonneg_right g (by positivity))),?_⟩
  have np := a.large.pos
  rw [pow_add]
  field_simp
  exact Joint.bank_le a.large.size


end Babai.Alt.Amplify

namespace Babai.Alt.Joint
open Classical Nest Cube Paths Arrows Finish Amplify Blocks
variable {n k d m t j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
  {S B : Finset (A n)} {v w g : A n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B}
  {h : Finset (Fin n) → A n}
  {H K : Type*} {F : Finset H} {F' : Finset K} {κ : Law F} {κ' : Law F'}
  {V : H → Sym n} {V' : K → Sym n} {c : Fin (n+1)}
variable {X : Tuples n 1}

lemma bank_pos : 0 < bank := by decide
attribute [local irreducible] bank

abbrev trials (n : ℕ) := depth n + depth n

theorem reach (a : Size n q) (size : (n:ℝ) ≤ 5*N) (e : N = (n:ℝ)-P.card)
    (l : Close κ V κ' V' (trials n) (tolerance n (trials n)))
    (fixed : ∀ w ∈ F', Fixes P (V' w)) (mass : 99/100*N ≤ 999/1000*((n:ℝ)-u))
    (good : κ'.prob (fun w => ¬target n u (V' w).support.card) ≤ 1/32)
    (symm : SymmetricOff P κ' V') (hx : Disjoint (labels X) P) :
    ∃ w ∈ pool F (bank+bank), 94/100*N <
      ((endpoints X (depth n) (produce V w)).card:ℝ) := by
  obtain ⟨c,high,w,z,comp⟩ := transport a l good
  have np : 0 < N := by linarith only [a.large.pos,size]
  have lo : 99/100 ≤ c.val/N := (le_div_iff₀ np).mpr (mass.trans high)
  have hi : c.val/N ≤ 1 := by
    obtain ⟨v,hv⟩ := (κ'.givenEvent z).nonempty
    obtain ⟨hv,d⟩ := mem_filter.mp hv
    change (V' v).support.card = c.val at d
    rw [div_le_one np,←d,e,←outside_count]
    exact Nat.cast_le.mpr (card_le_card (fun x hx => mem_compl.mpr fun l =>
      Equiv.Perm.mem_support.mp hx (fixed v hv x l)))
  have t : Paths.Model (tapes (κ'.givenEvent z) V' (bank+bank)) P N (c.val/N) := by
    apply tape_model (cond_sym symm z) (fun w hw => fixed w (mem_filter.mp hw).1) _
      e np (by positivity) hi
    intro y hy
    rw [mul_div_cancel₀ _ np.ne']
    exact Nat.cast_inj.mpr (mem_filter.mp hy).2
  have u := bank_budget a size (show N ≤ n by rw [e];simp) lo hi
  obtain ⟨y,hy,eq⟩ := light_reach t (bank_room a size) comp u bank_pos
    (Nat.cast_pos.mp a.large.pos) hx le_rfl le_rfl
  exact ⟨y,pool_mem.mpr (fun i => (mem_filter.mp (pool_mem.mp hy i)).1),eq⟩

def LongOrbit (S : Finset (A n)) (r : ℝ) (P : Finset (Fin n)) :=
  ∃ (X : Tuples n 1) (W : Fin (bank+bank) → A n),
    Disjoint (labels X) P ∧ (∀ i, W i ∈ ball S (4*r) ∧ Fixes P (W i).val) ∧
    94/100*((n:ℝ)-P.card) <
      ((endpoints X (depth n) (produce Subtype.val W)).card:ℝ)

lemma orbit (a : Size n q) (hr : 0 ≤ r) (f : HeavyFixers S r u h)
    (e : (above u P).Nonempty) (size : (n:ℝ) ≤ 5*((n:ℝ)-P.card))
    (mass : 99/100*((n:ℝ)-P.card) ≤ 999/1000*((n:ℝ)-u))
    {μ : Law (ball S r)}
    (c : careful μ h u (trials n) (tolerance n (trials n)) P) :
    LongOrbit S (33*r) P := by
  obtain ⟨X,hx⟩ := start_off (P:=P) (Nat.cast_lt (α:=ℝ) |>.mp
    (by linarith only [size,a.large.pos]))
  have t (D : Finset (Fin n)) (hD : D ∈ above u P) (v : Sym n) :
      Fixes P (readout h D v) :=
    fun x h => readout_fixes f.toFixers (above_mem.mp hD).1 v ((above_mem.mp hD).2 h)
  obtain ⟨w,hw,l⟩ := reach a size rfl (c.close e)
    (fun z hz => t _ (mem_product.mp hz).1 _)
    mass (likely f e)
    (invariant e h) hx
  have s (i) := mem_product.mp (pool_mem.mp hw i)
  choose W wh we using (fun i => readout_word f.toFixers
    (above_mem.mp (s i).1).1 hr (by positivity) (s i).2)
  have a' : produce Subtype.val W = produce (realTurn h) w := funext we
  refine ⟨X,W,hx,fun i => ⟨ball_mono (by linarith) (wh i),?_⟩,by rwa [a']⟩
  rw [we]
  exact t _ (s i).1 _

variable {W : Fin b → A n}
lemma enough_coverage {W : Fin (b+b) → A n} (hr : 0 ≤ r) (far : Far S r)
    (fix : ∀ i, Fixes P (W i).val) (hx : Disjoint (labels X) P)
    (large : 94/100*((n:ℝ)-P.card) < ((endpoints X L (produce Subtype.val W)).card:ℝ))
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
  linarith only [u,few,large,Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) P.card,Nat.cast_nonneg (α:=ℝ) D.card]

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
  exact enough_coverage hr far (fun i => (ok i).2) hx big sub few hv hw
    (fun i => congrFun a i) u (fun x h => congrFun l ⟨x,h⟩)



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

end Babai.Alt.Joint

