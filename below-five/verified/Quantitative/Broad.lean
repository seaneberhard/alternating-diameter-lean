import Improved.Trio

/-!
# Overlapping large fixed sets

These are the fixed-set and routing arguments of Reduction.Conjugates,
Orbits, Sections and Routes, with sharper powers of q = n^(1/1000).
Three conjugates leave at least q^411 fixed points. After intersecting
with the fixed set of one more conjugate we retain q^214 points, and a new
conjugate has q^802 fixed points in the large orbit. In the recursive
step, 213 + 802 ≥ 1001 + 14 leaves room for the last intersection.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n k d m j a b L : ℕ} {S B U : Finset (A n)} {g h v w : A n}
    {F D W P Q : Finset (Fin n)} {x y z : Fin n} {r s R ε p q e N : ℝ}
    {μ : Law B} {ν : Law U}

variable {H K : Subgroup (A n)} {u : H} {X : Tuples n 2}
    {E J : Finset (Fin n × Fin n)}

lemma all_three (μ : Law B) (g : A n) (E : Sym n → Prop) :
    (tapes μ (colour g) 3).prob (fun Y => ∀ i, E (Y i)) =
      (μ.prob (fun v => E (colour g v)))^3 := by
  rw [tapes_joint μ (colour g) (fun _ => E),prod_const,card_univ,Fintype.card_fin]

lemma third_power (t : Size n q) :
    1-(q^12)⁻¹ ≤ (1-(q^14)⁻¹)^3 ∧ (1+(q^14)⁻¹)^3 ≤ 1+(q^12)⁻¹ := by
  have p := sub_nonneg.mpr (t.small 14)
  have u := t.pos
  exact ⟨(fourth t).1.trans (pow_le_pow_of_le_one p
    (sub_le_self _ (by positivity)) (by decide)),
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by decide : 3 ≤ 4)).trans
      (fourth t).2⟩

lemma three_model (hn : 0 < (n:ℝ)) (g : A n) :
    Paths.Model (tapes (randomPerm n) (Many.turn g) 3) ∅ (n:ℝ) ((moved g).card/(n:ℝ)) := by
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

lemma three_turn (t : Size n q) (h : TestLaw μ Subtype.val k) (hL : 2*m+4 ≤ k) (g : A n) :
    Transfer μ (colour g) (randomPerm n) (Many.turn g) m 3 ((n:ℝ)^4)⁻¹ := by
  refine ⟨⟨_,by unfold precision;positivity,compare_turn h (by omega) g,?_⟩⟩
  rw [Nat.cast_ofNat,precision]
  have np := t.large.pos
  have a : 6 ≤ (n:ℝ) := by linarith [t.card]
  have b := pow_le_pow_right₀ t.large.one.le (by omega : m+4+1 ≤ 10*k)
  rw [pow_succ,pow_add] at b
  field_simp
  linarith only [b,mul_le_mul_of_nonneg_left a (show 0 ≤ (n:ℝ)^m*n^4 by positivity)]

lemma Size.three_steps (t : Size n q) :
    ∃ L : ℕ, 16*L+4 ≤ start n ∧ ((2*L:ℕ):ℝ) ≤ q ∧ (n:ℝ)^10 ≤ 2^L := by
  let l := log (n:ℝ)
  have h : 10000 ≤ l := t.large.L
  let L := ⌈20*l⌉₊
  have v : 16*L+4 ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    refine le_trans ?_ (start_sq n)
    have a : (L:ℝ) < 20*l+1 := Nat.ceil_lt_add_one (by linarith)
    linarith only [a,h,mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ l)]
  refine ⟨L,v,le_trans (Nat.cast_le.mpr (by omega)) t.levels,?_⟩
  rw [← Real.log_le_log_iff (pow_pos t.large.pos _) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [Nat.le_ceil (20*l),
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) L)]

lemma wide_common_size (t : Size n q) (u : Kernel μ univ q) (lo : q^804 ≤ ((fixed g).card:ℝ)) :
    (tapes μ (colour g) 3).prob (fun Y => ¬q^411 ≤ ((common Y).card:ℝ)) ≤ (q^10)⁻¹ := by
  let p := (fixed g).card/((univ : Finset (Fin n)).card:ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have h := t.pos
  have low : q^412 ≤ (univ : Finset (Fin n)).card*p^3 := by
    unfold p
    rw [card_univ,Fintype.card_fin]
    have np := t.large.pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right lo np.le) 3) np.le)
    rw [← t.total]
    field_simp
    exact le_of_eq (by ring)
  let P (x : Fin n) (Y : Tape n 3) := ∀ i, Y i x = x
  let ν := tapes μ (colour g) 3
  have a (x : Fin n) (hx : x ∈ univ) :
      (1-(q^12)⁻¹)*p^3 ≤ ν.prob (P x) := by
    rw [show ν.prob (P x) = _ from all_three μ g (fun v => v x = x)]
    refine (mul_le_mul_of_nonneg_right (third_power t).1 (pow_nonneg hp _)).trans ?_
    rw [←mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (t.small _)) hp)
    exact (u.hits hx (subset_univ (fixed g))).trans
      (μ.prob_mono fun _ _ e => Many.turn_apply.mpr (mem_fixed.mp e))
  have b (x : Fin n) (hx : x ∈ univ) (y : Fin n) (hy : y ∈ univ) (xy : x ≠ y) :
      ν.prob (fun Y => P x Y ∧ P y Y) ≤ (1+(q^12)⁻¹)*(p^3)^2 := by
    refine (ν.prob_mono (Q:=fun Y => ∀ i, Y i x = x ∧ Y i y = y)
      (fun Y _ e i => ⟨e.1 i,e.2 i⟩)).trans ?_
    rw [show ν.prob _ = _ from all_three μ g (fun v => v x = x ∧ v y = y)]
    have c : μ.prob (fun v => colour g v x = x ∧ colour g v y = y) ≤ (1+(q^14)⁻¹)*p^2 :=
      (μ.prob_mono (fun _ _ e => ⟨mem_fixed.mpr (Many.turn_apply.mp e.1),
        mem_fixed.mpr (Many.turn_apply.mp e.2)⟩)).trans (u.two hx hy xy (fixed g))
    apply (pow_le_pow_left₀ (μ.prob_nonneg _) c 3).trans
    rw [mul_pow,←pow_mul,mul_comm (2:ℕ) 3,pow_mul]
    exact mul_le_mul_of_nonneg_right (third_power t).2 (by positivity)
  have hc : 1 ≤ (q^12)⁻¹*((univ : Finset (Fin n)).card*p^3) :=
    (one_le_inv_mul₀ (pow_pos h _)).mpr ((pow_le_pow_right₀ t.one (by decide)).trans low)
  refine (ν.prob_mono ?_).trans ((Law.concentrated (P:=P)
    (by positivity) (t.small _) (by positivity) hc a b).trans ?_)
  · intro Y _ bad
    change _ ≤ |((common Y).card:ℝ)-_|
    apply le_trans _ (neg_le_abs _)
    linarith only [not_le.mp bad,low,t.step (by decide : 411 < 412),pow_pos h 411]
  field_simp
  linarith only [t.sliver (by decide : 0 < 2)]

lemma wide_pair_paths (t : Size n q) (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) (X : Tuples n 2) :
    ∃ (w : Fin 3 → A n) (L : ℕ), (∀ i, w i ∈ B) ∧
      q^411 ≤ ((common (produce (colour g) w)).card:ℝ) ∧
      (1-(q^6)⁻¹)*(n:ℝ)^2 < ((Trio.endpoints X L (produce (colour g) w)).card:ℝ) := by
  obtain ⟨L,le,small,length⟩ := t.three_steps
  have k := t.large.room (le_refl _)
  have z := t.large.start_low
  have a := wide_common_size t (t.exact_kernel law k (by omega)) lo
  have cmp := three_turn (m:=(2*L+2*L)*2) t (test_law law k) (by omega) g
  have b := t.first_rate small (t.few hi)
  obtain ⟨f,c⟩ := Trio.pair_estimate (X:=X) (L:=L) (three_model t.large.pos g)
    (t.room small) cmp (by omega) (by simp) le_rfl le_rfl b.1
  have d := (mul_le_mul_of_nonneg_left c (sq_nonneg (n:ℝ))).trans (t.second_rate length)
  obtain ⟨Y,hy,hm,he⟩ := Trio.many_endpoints
    (Good:=fun Y => q^411 ≤ ((common Y).card:ℝ))
    (sub_nonneg.mpr (t.small 8)) (mul_nonneg (sub_nonneg.mpr (t.small 6)) (sq_nonneg _))
    (b.2.trans f) (t.margin d a)
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hy
  exact ⟨w,L,pool_mem.mp hw,hm,he⟩

theorem wide_first_orbit (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s) (level : Level S r (start n))
    (hg : g ∈ ball S s) (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B ⊆ ball S (s+2*r), ∃ (F : Finset (Fin n)) (h : A n) (x y : Fin n),
      fixes B F ∧ q^411 ≤ (F.card:ℝ) ∧ h ∈ B ∧ (fixed h).card = (fixed g).card ∧
        DenseEdge (gen B) x y q := by
  obtain ⟨k,μ,law⟩ := level
  have := t.large.size
  let X : Tuples n 2 := Fin.castLEEmb (by omega)
  obtain ⟨w,L,hw,hf,he⟩ := wide_pair_paths t law lo hi X
  let Y := produce (colour g) w
  let B := univ.image fun i => back (w i) g
  refine ⟨B,?_,common Y,back (w 0) g,X 0,X 1,?_,hf,mem_image_of_mem _ (mem_univ _),
    back_card _ _,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact back_length hr hs (hw i) hg
  · intro v hv x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact common_mem.mp hx i
  have m (i : Fin 3) : ∃ v : gen B, v.val.val = Y i :=
    ⟨⟨back (w i) g, Subgroup.subset_closure (mem_image_of_mem _ (mem_univ i))⟩,rfl⟩
  have a : (Trio.endpoints X L Y).map view ⊆ orb (gen B) (view X) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
    obtain ⟨l,_,rfl⟩ := mem_image.mp ht
    exact dest_in m X l
  have c := card_le_card a
  rw [card_map] at c
  exact he.trans_le (Nat.cast_le.mpr c)

lemma wide_second_choice (t : Size n q) (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (e : DenseEdge H x y q) (hf : q^411 ≤ (F.card:ℝ)) (lo : q^804 ≤ ((fixed g).card:ℝ))
    (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ v ∈ B, Cross H (orb H x) (orb H (x,y)) (back v g) ∧
      q^214 ≤ ((intersect F (fixed g) v).card:ℝ) ∧
      q^802 ≤ ((orb H x ∩ fixed (back v g)).card:ℝ) := by
  have a := t.large.room (le_refl _)
  have b := t.large.start_low
  have u := t.exact_kernel law a (by omega)
  have c := crossing_single t (test_law law a) hi e
  have d := u.enough t (subset_univ _) (subset_univ _) hf lo (by decide : 14 ≤ 214) (by decide)
  have k := u.enough t (subset_univ _) (subset_univ _) ((e.first t).huge t)
    lo (by decide : 14 ≤ 802) (by decide)
  obtain ⟨v,hv,p,z,r⟩ := μ.avoid_three c d k (by norm_num)
  refine ⟨v,hv,not_not.mp p,not_not.mp z,?_⟩
  rw [show orb H x ∩ fixed (back v g) = intersect (orb H x) (fixed g) v by
    ext;rw [mem_inter,back_fixed,mem_intersect]]
  exact not_not.mp r

structure WideBase (S : Finset (A n)) (s q : ℝ) (B : Finset (A n)) (F : Finset (Fin n))
    (g : A n) (x : Fin n) : Prop where
  short : B ⊆ ball S s
  fixed : fixes B F
  many : q^214 ≤ (F.card:ℝ)
  dense : DenseSet (orb (gen B) x) q
  trans : double (gen B) x
  member : g ∈ B
  active : q^802 ≤ ((orb (gen B) x ∩ Alt.fixed g).card:ℝ)
  bound : ((Alt.fixed g).card:ℝ) ≤ q^990

theorem wide_data (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s) (level : Level S r (start n))
    (hg : g ∈ ball S s) (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B F h x, WideBase S (s+4*r) q B F h x := by
  obtain ⟨B,hb,F,h,x,y,f,a,bh,c,d⟩ := wide_first_orbit t hr hs level hg lo hi
  obtain ⟨_,μ,law⟩ := level
  rw [← c] at lo hi
  obtain ⟨v,hv,p,m,i⟩ := wide_second_choice t law d a lo hi
  let A' := insert (back v h) B
  have sub : gen B ≤ gen A' := Subgroup.closure_mono (fun _ hx => mem_insert_of_mem hx)
  have mem : back v h ∈ gen A' := Subgroup.subset_closure (mem_insert_self _ _)
  have conj : ∀ w ∈ gen B, back (back v h) w ∈ gen A' :=
    fun w hw => (gen A').mul_mem ((gen A').mul_mem ((gen A').inv_mem mem) (sub hw)) mem
  have more := orbit_mono sub x
  refine ⟨A',intersect F (fixed h) v,back v h,x,?_,?_,m,(d.first t).mono more,
    p.full t d sub conj,mem_insert_self _ _,
    i.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter more (Subset.refl _)))),?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|b
    · rw [show s+4*r = s+2*r+2*r by ring]
      exact back_length hr (by positivity) hv (hb bh)
    exact ball_mono (by linarith) (hb b)
  · intro z hz t ht
    rcases mem_insert.mp hz with rfl|b
    · exact mem_fixed.mp (back_fixed.mpr (mem_intersect.mp ht).2)
    exact f z b t (mem_intersect.mp ht).1
  rwa [back_card]

def WidePhase (S : Finset (A n)) (R q : ℝ) (D P : Finset (Fin n)) : Prop :=
  DenseSet D q ∧ ∃ (B : Finset (A n)) (μ : Law B) (g : A n),
    Kernel μ D q ∧ B ⊆ ball S R ∧ fixes B P ∧ g ∈ ball S R ∧ P ⊆ fixed g ∧
    (∀ x ∈ D, g.val x ∈ D) ∧ q^802 ≤ ((D ∩ fixed g).card:ℝ) ∧ ((fixed g).card:ℝ) ≤ q^990

lemma WidePhase.shift (a : WidePhase S R q D F) (b : R ≤ r) (p : 0 ≤ R)
    (hv : v ∈ ball S s) (hs : 0 ≤ s) (h : P ⊆ Many.back F v.val) :
    WidePhase S (r+2*s) q (Many.back D v.val) P := by
  obtain ⟨d,B,μ,g,k,m,f,w,fix,j,l,z⟩ := a
  refine ⟨by unfold DenseSet;rw [Many.back_card];exact d,
    shifted B v,resample μ v,back v g,k.shift _,?_,?_,
    back_length hs (p.trans b) hv (ball_mono b w),?_,?_,?_,by rwa [back_card]⟩
  · intro u hu
    obtain ⟨u,mem,rfl⟩ := mem_image.mp hu
    exact back_length hs (p.trans b) hv (ball_mono b (m mem))
  · intro u hu x hx
    obtain ⟨u,mem,rfl⟩ := mem_image.mp hu
    exact back_at.mpr (f _ mem _ (Many.back_mem.mp (h hx)))
  · exact fun x hx => back_fixed.mpr (fix (Many.back_mem.mp (h hx)))
  · intro x hx
    rw [Many.back_mem,back_val]
    exact j _ (Many.back_mem.mp hx)
  have eq : Many.back D v.val ∩ fixed (back v g) = Many.back (D ∩ fixed g) v.val := by
    ext;simp only [mem_inter,Many.back_mem,back_fixed]
  rwa [eq,Many.back_card]

lemma Reserve.wide_many (h : Reserve q F D k) (t : Size n q) (f : q^214 ≤ (F.card:ℝ)) :
    q^213 ≤ ((F ∩ D).card:ℝ) := by
  have e := h.mono (Nat.zero_le _)
  unfold Reserve at e
  rw [Nat.cast_zero,zero_mul,add_zero] at e
  linarith only [e,f,t.step (by decide : 213 < 214),pow_pos t.pos 213]

lemma wide_few_lost (t : Size n q) (u : Kernel μ D q) (hw : DenseSet W q)
    (gD : ∀ j ∈ D, g.val j ∈ D) (hi : ((fixed g).card:ℝ) ≤ q^990)
    (f : q^214 ≤ (F.card:ℝ)) :
    μ.prob (fun v => ¬((leftOut F D W (back v g)).card:ℝ) ≤ allowance F q) ≤ 1/100 := by
  have m := μ.markov (P:=fun v => ¬((leftOut F D W (back v g)).card:ℝ) ≤ allowance F q)
    (r:=allowance F q) (f:=fun v => ((leftOut F D W (back v g)).card:ℝ))
    (fun _ _ => by positivity) (fun _ _ h => (lt_of_not_ge h).le)
  unfold leftOut at m
  rw [μ.mean_count (F ∩ D) (fun x v => (back v g).val x ∉ W)] at m
  have p := t.pos
  have z := (pow_pos p _).trans_le f
  have a : 0 < allowance F q := by unfold allowance;positivity
  apply le_of_mul_le_mul_left _ a
  apply m.trans
  apply le_trans (sum_le_card_nsmul _ _ _ (fun x hx => u.escapes t hw (mem_inter.mp hx).2 gD hi))
  rw [nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card inter_subset_left)) (by positivity))
  unfold allowance
  field_simp
  linarith only [t.sliver (by decide : 0 < 4)]

lemma WideBase.phase (u : WideBase S s q B F g x) (t : Size n q) (hs : 0 ≤ s) :
    WidePhase S ((n:ℝ)^13*s) q (orb (gen B) x) F := by
  obtain ⟨μ,k⟩ := double_kernel t u.trans u.dense
  refine ⟨u.dense,_,μ,g,k,subball_short (by have := t.large.size;omega) hs u.short,
    fun _ m _ hx => u.fixed.gen (subball_mem m) hx,?_,?_,?_,u.active,u.bound⟩
  · exact ball_mono (le_mul_of_one_le_left hs (one_le_pow₀ t.large.one.le)) (u.short u.member)
  · exact fun _ e => mem_fixed.mpr (u.fixed _ u.member _ e)
  exact fun _ e => stays (Subgroup.subset_closure u.member) e

lemma wide_start_phase (t : Size n q) (level : Level S r (start n)) (hr : r ≤ R)
    (hg : g ∈ ball S R) (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    WidePhase S R q univ ∅ := by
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

theorem wide_prepare (t : Size n q) (orig : WidePhase S r q W F) (p : 0 ≤ r) (h : r ≤ R)
    (f : q^214 ≤ (F.card:ℝ)) (a : WidePhase S R q D P) (sub : P ⊆ F)
    (e : Reserve q F D k) (bq : (b:ℝ) ≤ q) (mk : m < k) :
    ∃ (D' : Finset (Fin n)) (X : Tuples n b), labels X ⊆ D ∧
      P ∪ labels X ⊆ F ∧ WidePhase S (7*R) q D' (P ∪ labels X) ∧ Reserve q F D' m := by
  obtain ⟨_,B,μ,g,u,hb,z,w,i,j,l,c⟩ := a
  have gain := u.enough t (inter_subset_right (s₁:=F)) (inter_subset_left (s₂:=fixed g))
    (e.wide_many t f) l (by decide : 14 ≤ 14) (by decide)
  have loss := wide_few_lost t u orig.1 j c f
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

lemma wide_route_one (t : Size n q) (a : WidePhase S R q D P) : Routes S R q D P 1 := by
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

theorem wide_routing (t : Size n q) (orig : WidePhase S r q W F) (p : 0 ≤ r)
    (f : q^214 ≤ (F.card:ℝ)) (h : r ≤ R) (a : WidePhase S R q D P) (sub : P ⊆ F)
    (e : Reserve q F D k) (hk : 1 ≤ k) (kq : (k:ℝ) ≤ q) :
    Routes S R q D P k := by
  induction k using Nat.strong_induction_on generalizing R D P with
  | ind k ih =>
    by_cases one : k = 1
    · subst k;exact wide_route_one t a
    obtain ⟨b,m,rfl,bl,ml,bk,mk⟩ : ∃ b m : ℕ, k = b+m ∧ 1 ≤ b ∧ 1 ≤ m ∧
        3*b ≤ 2*(b+m) ∧ 3*m ≤ 2*(b+m) := ⟨k/2,k-k/2,by omega,by omega,by omega,by omega,by omega⟩
    have bv : b < b+m := by omega
    have mv : m < b+m := by omega
    have bq := (Nat.cast_le.mpr bv.le).trans kq
    have mq := (Nat.cast_le.mpr mv.le).trans kq
    obtain ⟨Q,Z,z,s,d,x⟩ := wide_prepare t orig p h f a sub e bq mv
    exact routes_join t (p.trans h) d.1 bk mk kq
      (ih b bv h a sub (e.mono bv.le) bl bq) (ih m mv (by linarith) d s x ml mq) z

theorem wide_from_middle (t : Size n q) (hr : 0 ≤ r) (level : Level S r (start n))
    (hg : g ∈ ball S ((n:ℝ)^8*r))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^30*r) := by
  obtain ⟨B,F,h,x,d⟩ := wide_data t hr (by positivity) level hg lo hi
  have a := d.phase t (by positivity)
  obtain ⟨one,k,small,big⟩ := t.floor
  obtain ⟨p,u,l⟩ := scale_bounds t hr (by omega : ⌊q⌋₊ ≤ n)
  have c := wide_start_phase t level u (ball_mono p hg) lo hi
  have e := wide_routing t a (by positivity) d.many le_rfl c (empty_subset _)
    (reserve_full t small) one small
  exact big.trans ((e.volume k).trans (volume_le (ball_mono l)))

end Babai.Alt.Blocks
