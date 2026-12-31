import Ten.WalkMain
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.GCongr

/-!
# Counting disagreements by growth of letter orbits

The orbit-potential proof here is adapted from Adam Thomas's
Six/CycleEnergy.lean and Six/CycleTriangle.lean in the
adam/faster-diameter branch at 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
We keep it separate from any previously proved diameter bound.
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
abbrev A (n : ℕ) := alternatingGroup (Fin n)

lemma half_le_log_two : 1/2 ≤ log 2 := by
  have p := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [log_inv] at p
  norm_num at p
  linarith

variable {n : ℕ} {H K : Subgroup (A n)} {x y : A n}

def orbit (H : Subgroup (A n)) (z : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun a => ∃ g ∈ H, g.val z = a)

@[simp] theorem mem_orbit (H : Subgroup (A n)) (z t : Fin n) :
    t ∈ orbit H z ↔ ∃ g ∈ H, g.val z = t := by
  classical
  simp [orbit]

def entropy (H : Subgroup (A n)) (z : Fin n) := log ((orbit H z).card:ℝ)
def energy (H : Subgroup (A n)) := ∑ z, entropy H z

lemma pos (H : Subgroup (A n)) (z : Fin n) : 1 ≤ ((orbit H z).card:ℝ) :=
  Nat.one_le_cast.mpr (card_pos.mpr ⟨z,(mem_orbit _ _ _).mpr ⟨1,H.one_mem,rfl⟩⟩)

lemma bounds (H : Subgroup (A n)) : 0 ≤ energy H ∧ energy H ≤ n*log (n:ℝ) := by
  refine ⟨sum_nonneg (fun z _ => log_nonneg (pos H z)),?_⟩
  have up (z : Fin n) (_ : z ∈ univ) : entropy H z ≤ log (n:ℝ) :=
    log_le_log (zero_lt_one.trans_le (pos H z))
      (by exact_mod_cast (show (orbit H z).card ≤ n by simpa using card_le_univ (orbit H z)))
  simpa [energy] using sum_le_sum up

lemma inc (le : H ≤ K) (z : Fin n) : orbit H z ⊆ orbit K z := by
  intro t ht
  obtain ⟨g,hg,e⟩ := (mem_orbit _ _ _).mp ht
  exact (mem_orbit _ _ _).mpr ⟨g,le hg,e⟩

lemma transport (hx : x ∈ K) (z : Fin n) : orbit K (x.val z) = orbit K z := by
  ext t
  rw [mem_orbit,mem_orbit]
  constructor
  · rintro ⟨g,hg,rfl⟩; exact ⟨g*x,K.mul_mem hg hx,rfl⟩
  rintro ⟨g,hg,rfl⟩
  exact ⟨g*x⁻¹,K.mul_mem hg (K.inv_mem hx),by simp⟩

lemma gain (le : H ≤ K) (hx : x ∈ K) (z : Fin n) (out : x.val z ∉ orbit H z) :
    1 ≤ 2*(entropy K z - entropy H z) +
      2*(entropy K (x.val z) - entropy H (x.val z)) := by
  have dis : Disjoint (orbit H z) (orbit H (x.val z)) := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨g,hg,he⟩ := (mem_orbit _ _ _).mp ht
    obtain ⟨k,hk,hk'⟩ := (mem_orbit _ _ _).mp hu
    apply out
    exact (mem_orbit _ _ _).mpr ⟨k⁻¹*g,H.mul_mem (H.inv_mem hk) hg,
      k.val.symm_apply_eq.mpr (he.trans hk'.symm)⟩
  have sub := union_subset (inc le z) ((inc le (x.val z)).trans (transport hx z).subset)
  have size := card_le_card sub
  rw [card_union_of_disjoint dis] at size
  have step {a b : Fin n} (h : 2*(orbit H a).card ≤ (orbit K a).card) :
      1 ≤ 2*(entropy K a - entropy H a) + 2*(entropy K b - entropy H b) := by
    have e := log_le_log (mul_pos (by norm_num : (0:ℝ)<2) (zero_lt_one.trans_le (pos H a)))
      (show 2*((orbit H a).card:ℝ) ≤ (orbit K a).card by exact_mod_cast h)
    rw [log_mul (by norm_num) (zero_lt_one.trans_le (pos H a)).ne'] at e
    have l := log_le_log (zero_lt_one.trans_le (pos H b)) (Nat.cast_le.mpr (card_le_card (inc le b)))
    unfold entropy
    linarith only [e,l,half_le_log_two]
  rcases le_total (orbit H z).card (orbit H (x.val z)).card with h|h
  · exact step (by omega)
  rw [add_comm]
  exact step (by rw [transport hx]; omega)

def changes (H : Subgroup (A n)) (x : A n) :=
  univ.filter (fun z => x.val z ∉ orbit H z)

lemma charge (le : H ≤ K) (hx : x ∈ K) :
    ((changes H x).card:ℝ) ≤ 4*(energy K-energy H) := by
  let g (z : Fin n) := 2*(entropy K z - entropy H z)
  have nn (z) : 0 ≤ g z := mul_nonneg (by norm_num)
    (sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le (pos H z))
      (Nat.cast_le.mpr (card_le_card (inc le z)))))
  have h := sum_le_sum (s:=changes H x) (fun z hz => gain le hx z (mem_filter.mp hz).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => add_nonneg (nn i) (nn (x.val i)))).trans_eq ?_)
  change ∑ z, (g z + g (x.val z)) = _
  rw [sum_add_distrib,Equiv.sum_comp x.val g]
  unfold g energy
  rw [←mul_sum,sum_sub_distrib]
  ring

variable {n l : ℕ} {H K : Subgroup (A n)} {x y : A n}

def misses (x y : A n) := univ.filter fun z => x.val (y.val z) ≠ y.val (x.val z)

lemma local_bound (hx : ∀ k ∈ K, x*k = k*x) (hy : ∀ h ∈ H, h*y = y*h)
    (comm : ∀ h ∈ H, ∀ k ∈ K, h*k = k*h) :
    (misses x y).card ≤ (changes H x).card + (changes K y).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  by_contra bad
  have a : x.val z ∈ orbit H z := by
    by_contra e
    exact bad (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩))
  have b : y.val z ∈ orbit K z := by
    by_contra e
    exact bad (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩))
  obtain ⟨g,hg,he⟩ := (mem_orbit _ _ _).mp a
  obtain ⟨k,hk,hk'⟩ := (mem_orbit _ _ _).mp b
  apply (mem_filter.mp hz).2
  calc
    x.val (y.val z) = x.val (k.val z) := by rw [hk']
    _ = k.val (x.val z) := congrArg (fun u : A n => u.val z) (hx k hk)
    _ = k.val (g.val z) := by rw [he]
    _ = g.val (k.val z) := congrArg (fun u : A n => u.val z) (comm g hg k hk).symm
    _ = g.val (y.val z) := by rw [hk']
    _ = y.val (g.val z) := congrArg (fun u : A n => u.val z) (hy g hg)
    _ = y.val (x.val z) := by rw [he]

lemma extend {D : Set (A n)} (h : ∀ x ∈ D, x*y = y*x) :
    ∀ x ∈ Subgroup.closure D, x*y = y*x := by
  have e : Subgroup.closure D ≤ Subgroup.centralizer ({y} : Set (A n)) := by
    refine (Subgroup.closure_le _).mpr ?_
    intro g hg
    exact Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl; exact (h _ hg).symm)
  exact fun _ hg => (Subgroup.mem_centralizer_iff.mp (e hg) y rfl).symm

theorem triangular (X Y : ℕ → A n)
    (cross : ∀ i j, i < j → j < l → X i * Y j = Y j * X i) :
    ∑ i ∈ range l, ((misses (X i) (Y i)).card:ℝ) ≤ 8*n*log (n:ℝ) := by
  let F (i : ℕ) := {x | ∃ j, j < i ∧ X j = x}
  let G (i : ℕ) := {y | ∃ j, i ≤ j ∧ j < l ∧ Y j = y}
  let H i := Subgroup.closure (F i)
  let K i := Subgroup.closure (G i)
  have step (i) (hi : i ∈ range l) :
      ((misses (X i) (Y i)).card:ℝ) ≤
        4*(energy (H (i+1)) - energy (H i)) + 4*(energy (K i) - energy (K (i+1))) := by
    have il := mem_range.mp hi
    have up : H i ≤ H (i+1) :=
      Subgroup.closure_mono (by rintro _ ⟨j,hj,rfl⟩; exact ⟨j,by omega,rfl⟩)
    have down : K (i+1) ≤ K i :=
      Subgroup.closure_mono (by rintro _ ⟨j,hj,hl,rfl⟩; exact ⟨j,by omega,hl,rfl⟩)
    have x : X i ∈ H (i+1) := Subgroup.subset_closure ⟨i,by omega,rfl⟩
    have y : Y i ∈ K i := Subgroup.subset_closure ⟨i,le_rfl,il,rfl⟩
    have a (j : ℕ) (hj : j ≤ i) : ∀ k ∈ K (i+1), X j*k = k*X j := by
      have t : ∀ k ∈ G (i+1), k*X j = X j*k := by
        rintro _ ⟨u,hu,hl,rfl⟩; exact (cross _ _ (by omega) hl).symm
      exact fun k hk => (extend t _ hk).symm
    have b : ∀ h ∈ H i, h*Y i = Y i*h := by
      apply extend
      rintro _ ⟨j,hj,rfl⟩; exact cross _ _ hj il
    have c : ∀ h ∈ H i, ∀ k ∈ K (i+1), h*k=k*h := by
      intro h hh k hk
      apply extend (D:=F i) _ h hh
      rintro _ ⟨j,hj,rfl⟩; exact a _ hj.le _ hk
    refine le_trans ?_ (add_le_add (charge up x) (charge down y))
    exact_mod_cast local_bound (a i le_rfl) b c
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_range_sub (fun i => energy (H i)),sum_range_sub' (fun i => energy (K i))]
  linarith only [(bounds (H 0)).1,(bounds (K l)).1,(bounds (H l)).2,(bounds (K 0)).2]

end Ten.LocalBreak
end

/-!
## Paths with unit steps in an integral length
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

def letter (T : Walk.Cost (A n)) := {g : A n | T.len g ≤ 1}
def spans (T : Walk.Cost (A n)) := Subgroup.closure (letter T) = ⊤

def path (T : Walk.Cost (A n)) (k : ℕ) (g : A n) : Prop :=
  ∃ w : List (A n), (∀ s ∈ w, T.len s ≤ 1) ∧ w.length ≤ k ∧ w.prod = g

theorem words (h : spans T) (g : A n) : ∃ k, path T k g := by
  have m : g ∈ Subgroup.closure (letter T) := by unfold spans at h;rw [h];trivial
  induction m using Subgroup.closure_induction with
  | mem g e => exact ⟨1,[g],by simpa using (show T.len g ≤ 1 from e),le_rfl,by simp⟩
  | one => exact ⟨0,[],by simp,le_rfl,rfl⟩
  | mul u v _ _ a b =>
    obtain ⟨_,w,p,_,rfl⟩ := a
    obtain ⟨_,t,q,_,rfl⟩ := b
    exact ⟨_,w++t,fun i e => (List.mem_append.mp e).elim (p i) (q i),le_rfl,
      List.prod_append⟩
  | inv u _ a =>
    obtain ⟨_,w,p,_,rfl⟩ := a
    refine ⟨_,w.reverse.map Inv.inv,?_,le_rfl,?_⟩
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      rw [T.symm]
      exact p a (List.mem_reverse.mp ha)
    · rw [List.prod_inv_reverse, List.map_reverse]

theorem path.bound (h : path T k g) : T.len g ≤ k := by
  obtain ⟨w,p,l,rfl⟩ := h
  refine le_trans ?_ l
  clear l
  induction w with
  | nil => exact (T.unit).le
  | cons a w ih =>
    rw [List.prod_cons,List.length_cons,Nat.add_comm]
    exact (T.mul a _).trans (Nat.add_le_add (p a (by simp))
      (ih (fun b h => p b (List.mem_cons_of_mem _ h))))

theorem path.append (a : path T k x) (b : path T l y) : path T (k+l) (x*y) := by
  obtain ⟨w,p,l₁,rfl⟩ := a
  obtain ⟨t,q,l₂,rfl⟩ := b
  exact ⟨w++t,fun i h => (List.mem_append.mp h).elim (p i) (q i),
    by rw [List.length_append]; omega,List.prod_append⟩

theorem path.cut (h : path T k g) (i : ℕ) :
    ∃ a b, path T i a ∧ path T (k-i) b ∧ a*b = g := by
  obtain ⟨w,p,l,rfl⟩ := h
  exact ⟨_,_,⟨w.take i,fun a h => p a (List.mem_of_mem_take h),
    by rw [List.length_take]; omega,rfl⟩,⟨w.drop i,fun a h => p a (List.mem_of_mem_drop h),
    by rw [List.length_drop]; omega,rfl⟩,by rw [← List.prod_append,List.take_append_drop]⟩

end Ten.LocalBreak
end

/-!
## Simplicity and a shortest conjugator

The simplicity and exchange steps follow Six/CycleSplits.lean at the same revision as the orbit argument. Here the length can come from a displacement gauge.
-/
open Real Finset Filter Equiv
open scoped Classical
noncomputable section
namespace Ten.LocalBreak
variable {n d e k B R l : ℕ} {x y g : A n} {T : Walk.Cost (A n)}

def signal (x a : A n) := a*x*a⁻¹

lemma exists_break (hn : 5 ≤ n) (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ g : A n, x*signal y g ≠ signal y g*x := by
  have := alternatingGroup.isSimpleGroup (α:=Fin n) (by rwa [Nat.card_fin])
  let K := Subgroup.normalClosure ({y} : Set (A n))
  have ny : y ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton y)
  have top : K = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_left (fun h => hy (show y ∈ (⊥ : Subgroup (A n)) from h ▸ ny))
  by_contra! h
  have cross : ∀ z ∈ K, z*x = x*z := by
    apply extend
    intro z hz
    obtain ⟨s,hs,he⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    have eq : s = y := hs
    subst s
    obtain ⟨g,rfl⟩ := isConj_iff.mp he
    exact (h g).symm
  have c : x ∈ Subgroup.center (A n) :=
    Subgroup.mem_center_iff.mpr (fun z => cross z (by rw [top]; trivial))
  rw [alternatingGroup.center_eq_bot (α:=Fin n) (by rw [Nat.card_fin]; omega)] at c
  exact hx c

lemma exchange (a b x y : A n) :
    signal x a⁻¹ * signal y b = signal y b * signal x a⁻¹ ↔
    x * signal y (a*b) = signal y (a*b) * x := by
  have e : Function.Injective (fun z : A n => a*z*a⁻¹) := by
    intro i j h; exact mul_left_cancel (mul_right_cancel h)
  rw [←e.eq_iff]
  simp only [signal,inv_inv,mul_inv_rev,mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left]

theorem shortest (hn : 5 ≤ n) (gen : spans T) (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ (d : ℕ) (a b : ℕ → A n),
      (∃ g, T.len g ≤ d ∧ x * signal y g ≠ signal y g * x) ∧
      (∀ i j, i < j → j < d →
        signal x (a i)⁻¹ * signal y (b j) = signal y (b j) * signal x (a i)⁻¹) ∧
      ∀ i < d, T.len (a i) ≤ d ∧ T.len (b i) ≤ d ∧
        signal x (a i)⁻¹*signal y (b i) ≠ signal y (b i)*signal x (a i)⁻¹ := by
  obtain ⟨z,hz⟩ := exists_break hn hx hy
  obtain ⟨k,hk⟩ := words gen z
  have e : ∃ d, ∃ g, path T d g ∧ x * signal y g ≠ signal y g * x :=
    ⟨_,z,hk,hz⟩
  let d := Nat.find e
  obtain ⟨g,p,f⟩ := Nat.find_spec e
  choose a b h using p.cut
  refine ⟨d,a,b,⟨g,p.bound,f⟩,?_,?_⟩
  · intro i j ij jd
    apply (exchange _ _ _ _).mpr
    by_contra ne
    exact Nat.find_min e (show i+(d-j)<d by omega)
      ⟨_,(h i).1.append (h j).2.1,ne⟩
  · intro i hi
    refine ⟨(h i).1.bound.trans hi.le,(h i).2.1.bound.trans (Nat.sub_le _ _),?_⟩
    apply mt (exchange _ _ _ _).mp
    rwa [(h i).2.2]

end Ten.LocalBreak
end

#print axioms Ten.LocalBreak.gain
#print axioms Ten.LocalBreak.charge
#print axioms Ten.LocalBreak.local_bound
#print axioms Ten.LocalBreak.extend
#print axioms Ten.LocalBreak.triangular
#print axioms Ten.LocalBreak.words
#print axioms Ten.LocalBreak.path.bound
#print axioms Ten.LocalBreak.path.append
#print axioms Ten.LocalBreak.path.cut
#print axioms Ten.LocalBreak.exists_break
#print axioms Ten.LocalBreak.exchange
#print axioms Ten.LocalBreak.shortest
