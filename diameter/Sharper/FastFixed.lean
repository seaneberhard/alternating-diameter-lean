import RichVolume
import TrimFixed

/-! The endpoint with q^804 fixed letters.
The three-conjugate seed retains q^411 common letters. A fourth conjugate
leaves q^214 common letters and q^802 active ones. The system in PhaseShift
then permits z = 14 exactly. We keep the pair kernel, dyadic depth and
volume calculations of PhaseKernel, RouteBudget and PhaseShift with this
lower endpoint. -/
noncomputable section
open Real Filter GroupDiameter Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.FastFixed
open Diameter250.XIII
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n z a w p : ℕ} {S B : Finset (A n)} {F W : Finset (Fin n)}
    {g : A n} {x : Fin n} {r q : ℝ}

private lemma phase (hn : Room n) (t : Size n q) (hr : 0 < r) (hz : 14 ≤ z)
    (d : WideBase S ((1000*log (n:ℝ))^2*r+4*r) q B F g x) (reach : PairReach B x q)
    (low : volume S (q^(3*z+2)*r) ≤ q^z)
    (active : q^a ≤ ((orb (gen B) x ∩ fixed g).card:ℝ)) :
    ∃ (U : Finset (A n)) (μ : Babai.Law U) (h : A n),
      Kernel μ (orb (gen B) x) q ∧ U ⊆ ball S (q^(z+1)*r) ∧ fixes U F ∧
      h ∈ ball S (q^(z+1)*r) ∧ F ⊆ fixed h ∧
      (∀ y ∈ orb (gen B) x, h.val y ∈ orb (gen B) x) ∧
      q^a ≤ ((orb (gen B) x ∩ fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^990 := by
  have qp := t.pos
  have l := hn.plus
  have pp := zero_lt_one.trans_le (pathLength_one hn.toLarge)
  let D := (2*q^z+2)*(10^15*pathLength n)
  have dp : 0 ≤ D := by unfold D; positivity
  have sp : 0 ≤ (1000*log (n:ℝ))^2*r+4*r := by positivity
  have rp : 1 ≤ (repetitions n 1:ℝ) := by
    unfold repetitions
    rw [Nat.cast_one]
    exact Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have price := PhaseKernel.fixed_pair_price (z:=z) hn t hr.le
  have test : D*((1000*log (n:ℝ))^2*r+4*r) ≤ q^(3*z+2)*r :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left dp rp) sp).trans
      (price.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ t.one (by omega)) hr.le))
  have small : volume (mark B) D ≤ q^z :=
    (volume_mark dp sp d.short).trans ((volume_le (ball_mono test)).trans low)
  obtain ⟨μ,k⟩ := short_pair_kernel t d.trans d.dense reach (H:=q^z) (by positivity) small
  have base : (1000*log (n:ℝ))^2*r+4*r ≤ q^(z+1)*r := by
    have u := t.step (show 1 < z+1 by omega)
    have short := (Nat.le_ceil ((1000*log (n:ℝ))^2)).trans t.levels
    rw [pow_one] at u
    linarith only [mul_le_mul_of_nonneg_right short hr.le,mul_le_mul_of_nonneg_right u hr.le,le_mul_of_one_le_left hr.le t.one,hr]
  refine ⟨_,μ,g,k,?_,?_,ball_mono base (d.short d.member),
    fun _ e => mem_fixed.mpr (d.fixed _ d.member _ e),
    fun _ e => stays (Subgroup.subset_closure d.member) e,active,d.bound⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := (mem_markImage _ _).mp hv
    exact ball_mono price (mark_short (by positivity) sp d.short hw)
  intro v hv y hy
  obtain ⟨w,_,rfl⟩ := (mem_markImage _ _).mp hv
  exact d.fixed.gen w.property hy

private lemma depth (hn : Room n) (t : Size n q)
    (lo : 14 ≤ z) (hi : z ≤ 200) (zw : z ≤ 2*w) :
    ∃ i : ℕ, 4*((2:ℝ)^i) ≤ (q^w)^2 ∧ (2:ℝ)^i ≤ q^z ∧
      4*(i:ℝ) ≤ q^2 ∧ (⌈q^z⌉₊:ℝ)/10 < (2:ℝ)*(2:ℝ)^i ∧ 2^i+8 ≤ n := by
  have big := t.sliver (show 0 < z by omega)
  obtain ⟨i,lower,upper⟩ := exists_nat_pow_near
    (by linarith only [big] : (1:ℝ) ≤ q^z / 4) (by norm_num : (1:ℝ) < 2)
  rw [pow_succ] at upper
  have cut : 4*(2:ℝ)^i ≤ q^z := by linarith only [lower]
  have low : (2:ℝ)^i ≤ q^z := by linarith only [lower,big]
  have top : q^z ≤ (n:ℝ) := t.below (by omega)
  refine ⟨i,cut.trans ?_,low,?_,?_,?_⟩
  · rw [← pow_mul, Nat.mul_comm w 2]
    exact pow_le_pow_right₀ t.one zw
  · have index := Real.log_le_log (by positivity) (low.trans top)
    rw [Real.log_pow, t.root] at index
    have scale := t.step (by decide : 1 < 2)
    rw [pow_one] at scale
    linarith only [index, scale, t.pos, Real.log_le_sub_one_of_pos t.pos,
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) i)]
  · have round := Nat.ceil_lt_add_one (pow_nonneg t.pos.le z)
    linarith only [round,upper,big]
  · have room : 10000 ≤ (n:ℝ) := by exact_mod_cast hn.size
    have fit : (2:ℝ)^i + 8 ≤ (n:ℝ) := by linarith only [cut,top,room]
    exact_mod_cast fit

private lemma step (hn : Room n) (t : Size n q) (hr : 0 < r)
    (level : Level S r (start n)) (hg : g ∈ ball S ((1000*log (n:ℝ))^2*r))
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990)
    (orig : PhaseShift.Portable S (q^(z+1)*r) 0 q (q^w) a W F)
    (f : q^p ≤ (F.card:ℝ)) (hp : 214 ≤ p) (ha : 802 ≤ a) (hz : 14 ≤ z)
    (top : z ≤ 200) (zw : z ≤ 2*w) (budget : z+1002 ≤ p+a) :
    (⌈q^z⌉₊:ℝ)/10 ≤ volume S (q^(3*z+2)*r) := by
  have qp := t.pos
  obtain ⟨i,wide,width,dep,price,fit⟩ := depth hn t hz top zw
  have small := (Nat.le_ceil ((1000*log (n:ℝ))^2)).trans t.levels
  have big : q ≤ q^(z+1) := le_self_pow₀ t.one (by omega)
  have up := mul_le_mul_of_nonneg_right big hr.le
  have u := (le_mul_of_one_le_left hr.le t.one).trans up
  have root : PhaseShift.Portable S (q^(z+1)*r) 0 q (q^w) a univ ∅ := by
    obtain ⟨h,μ,c⟩ := level
    exact PhaseShift.base (by positivity) (PhaseShift.full t (by positivity)) (PhaseShift.full t t.pos)
      (t.exact_kernel c h (by have := t.large.start_low; omega)) (ball_mono u)
      (fun _ _ _ e => False.elim (notMem_empty _ e))
      (ball_mono ((mul_le_mul_of_nonneg_right small hr.le).trans up) hg)
      (empty_subset _) (fun _ _ => mem_univ _) (by rwa [univ_inter]) hi
  have sys := PhaseShift.system t (by positivity) orig f hp ha hz budget
  have reach := RouteSquare.reaches t (le_self_pow₀ t.one (by omega : w ≠ 0))
    (by positivity) sys ⟨le_rfl,root,reserve_full_fast t dep,empty_subset _,width⟩ wide
  refine (RouteBudget.volume_of_reaches price fit reach).trans (volume_le (ball_mono ?_))
  calc
    _ ≤ q*(q^z)^2*(q^(z+1)*r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by linarith only [t.big]) (pow_le_pow_left₀ (by positivity) width 2)
        (by positivity) qp.le
    _ = q^(3*z+2)*r := by
      rw [← mul_assoc,← pow_mul,← pow_succ',← pow_add,show z*2+1+(z+1) = 3*z+2 by omega]

/-- At the lower endpoint the reserve budget is 14 + 1002 = 214 + 802. -/
theorem endpoint (hn : Room n) (t : Size n q) (hc : SmallPins.constant (10^8) ≤ q)
    (hr : 0 < r) (level : Level S r (start n)) (hg : g ∈ ball S ((1000*log (n:ℝ))^2*r))
    (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^955) :
    q^14/10 ≤ volume S (q^44*r) := by
  have qp := t.pos
  by_cases low : volume S (q^44*r) ≤ q^14
  case neg => linarith only [not_le.mp low, pow_pos qp 14]
  have cap : ((fixed g).card:ℝ)*q^45 ≤ (n:ℝ) := by
    apply (mul_le_mul_of_nonneg_right hi (pow_pos qp 45).le).trans
    rw [← pow_add, show 955+45 = 1000 by decide,t.total]
  have seed := RichSeed.begin_seed (c:=411) (d:=123)
    (R:=(1000*log (n:ℝ))^2*r+4*r) t hr.le (by positivity) level hg
    (by linarith only [hr]) (by decide) (by decide) (by decide) lo cap
    (by decide) (by decide) hc
  obtain ⟨B,F,h,x,base,reach,f,active,dense⟩ := OrbitRun.run (m:=0) (p:=214) (w:=7)
    t hr.le (by positivity) level hg (by linarith only [hr]) lo cap
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) seed
  obtain ⟨U,μ,v,k,short,fix,mem,sub,stay,many,bound⟩ :=
    phase (z:=14) hn t hr (by decide) base reach low active
  have orig := PhaseShift.base (by positivity) dense base.dense k short fix mem sub stay many bound
  have h14 := step (z:=14) (a:=802) hn t hr level hg
    ((pow_le_pow_right₀ t.one (by decide : 802 ≤ 804)).trans lo)
    (hi.trans (pow_le_pow_right₀ t.one (by decide))) orig f
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (div_le_div_of_nonneg_right (Nat.le_ceil (q^14)) (by norm_num : (0:ℝ) ≤ 10)).trans h14

private theorem growth_of (hn : Room n) (t : Size n q) (hc : SmallPins.constant (10^8) ≤ q)
    (hr : 1 ≤ r) (level : Level S r (start n)) (hg : g ∈ ball S r) (ne : g ≠ 1)
    (large : n < 4*(moved g).card) (lo : q^804 ≤ ((fixed g).card:ℝ)) :
    (n:ℝ)^(14/1000:ℝ)/10 ≤ volume S ((n:ℝ)^(44/1000:ℝ)*r) := by
  have cap : 4*((fixed g).card:ℝ) ≤ 3*n := by
    have c : 4*(fixed g).card ≤ 3*n := by have := fixed_count g; omega
    exact_mod_cast c
  obtain ⟨h,mem,low,high⟩ := TrimFixed.trim t hr level hg ne cap
    (pow_nonneg t.pos.le 804) (pow_le_pow_right₀ t.one (by decide)) lo
  have p14 : (n:ℝ)^(14/1000:ℝ) = q^14 := by simpa using RichVolume.power t 14
  have p44 : (n:ℝ)^(44/1000:ℝ) = q^44 := by simpa using RichVolume.power t 44
  rw [p14,p44]
  exact endpoint hn t hc (zero_lt_one.trans_le hr) level mem low high

/-- This branch needs no generation hypothesis. -/
theorem growth : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {r : ℝ},
    1 ≤ r → Level S r (start n) → (∀ g ∈ ball S r, g ≠ 1 → n < 4*(moved g).card) →
    ¬XIII.Separated804 S r →
    (n:ℝ)^(14/1000:ℝ)/10 ≤ volume S ((n:ℝ)^(44/1000:ℝ)*r) := by
  filter_upwards [eventually_room, SmallTail.eventually_constant] with n hn hc
  intro S r hr level large bad
  obtain ⟨q,t⟩ := size_of_large hn.toLarge
  unfold XIII.Separated804 at bad
  push Not at bad
  obtain ⟨g,hg,ne,lo⟩ := bad
  rw [t.tight] at lo
  exact growth_of hn t (hc t) hr level hg ne (large g hg ne) lo

theorem alternative : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) →
      ¬XIII.Separated804 S r →
      diam S ≤ (n:ℝ)^6*r ∨ (n:ℝ)^(14/1000:ℝ)/10 ≤ volume S ((n:ℝ)^(44/1000:ℝ)*r) := by
  filter_upwards [eventually_room, growth] with n hn grow
  intro S gen r hr level bad
  by_cases large : ∀ g ∈ ball S r, g ≠ 1 → n < 4*(moved g).card
  · exact .inr (grow hr level large bad)
  push Not at large
  obtain ⟨g,hg,ne,small⟩ := large
  have law := level.restrict (show 3 ≤ start n by have := hn.start_low; omega)
  exact .inl (XIII.small_six hn.toLarge gen hr law hg ne small)

theorem exit : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) →
      ¬XIII.Separated804 S r → diam S ≤ (n:ℝ)^(6354/1000:ℝ)*r := by
  filter_upwards [eventually_room, alternative, XIII.end_big] with n hn alt big
  intro S gen r hr level bad
  have pos := zero_lt_one.trans_le hr
  rcases alt gen hr level bad with done | growth
  · apply done.trans
    rw [← Real.rpow_natCast (n:ℝ) 6]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num)) pos.le
  have up : r ≤ (n:ℝ)^(44/1000:ℝ)*r :=
    le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le (by norm_num))
  have low : 200000001 ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_ofNat]
    exact (show 200000001 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      ((le_self_pow₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
        (by decide : (2:ℕ) ≠ 0)).trans (start_sq n))
  have high : (n:ℝ)^(9/1000:ℝ) ≤ (n:ℝ)^(14/1000:ℝ)/10 := by
    have h : 10 ≤ log (n:ℝ)^10 :=
      (show 10 ≤ log (n:ℝ) by linarith only [hn.L]).trans
        (le_self_pow₀ (by linarith only [hn.L]) (by decide))
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10),mul_comm]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (hn.power (by norm_num))
  apply (XIII.high_exit hn big gen (hr.trans up) (level.radius up) low le_rfl
    (high.trans growth)).trans
  rw [←mul_assoc, ←rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le

end Diameter250.Faster.Independent.FastFixed
end
