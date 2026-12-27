import EdgeSetup
import TrimPalette
import TrimWitness

/-!
Count original period classes before constructing the palette.
On the common letters their indices are multiples of b, so the
bound on a single class gives b n ≤ 2 M² for M = floor(n^.804).
The shorter allowance then covers the preliminary power and the
three or four periods needed for the observation interval.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster.Independent.EdgeWitness
open EdgeSetup

variable {n : ℕ} {S : Finset (A n)} {R r : ℝ}

private lemma common_count {u : A n} {b M : ℕ} (g : Reduced u b)
    (bound : ∀ d : ℕ, 0 < d → d ≤ n → (colour u d).card ≤ M) :
    b*n ≤ 2*M^2 := by
  obtain ⟨E,he,good⟩ := g.common
  have shorter (x : Fin n) (hx : x ∉ E) : period (u^b) x ≤ M/b := by
    rw [Nat.le_div_iff_mul_le g.pos,mul_comm,good x hx]
    exact (period_le_colour u x).trans (bound _ (period_pos _ _) (period_le _ _))
  have num : (univ \ E).card ≤ M * (Icc 1 (M/b)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f:=period (u^b))
      (fun x hx => mem_Icc.mpr ⟨period_pos _ _,shorter x (mem_sdiff.mp hx).2⟩) M ?_
    intro d hd
    have sub : ((univ \ E).filter fun x => period (u^b) x = d) ⊆ colour u (b*d) := by
      intro x hx
      obtain ⟨inside,eq⟩ := mem_filter.mp hx
      exact mem_colour.mpr (by rw [←good x (mem_sdiff.mp inside).2,eq])
    apply (card_le_card sub).trans
    by_cases small : b*d ≤ n
    · exact bound _ (Nat.mul_pos g.pos (mem_Icc.mp hd).1) small
    rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun x hx =>
      small ((mem_colour.mp hx).symm.le.trans (period_le _ _))))]
    exact Nat.zero_le _
  rw [Nat.card_Icc,Nat.add_sub_cancel] at num
  have sub := card_sdiff_add_card_eq_card (subset_univ E)
  rw [card_univ,Fintype.card_fin] at sub
  have size : n ≤ 2*(M*(M/b)) := by omega
  calc
    _ ≤ b*(2*(M*(M/b))) := Nat.mul_le_mul_left _ size
    _ = 2*M*(M/b*b) := by ring
    _ ≤ 2*M*M := Nat.mul_le_mul_left _ (Nat.div_mul_le_self M b)
    _ = _ := by ring

theorem short_family (hn : Room n) (hr : 0 ≤ R) (initial : OrderPromotion.Witness S R)
    (paid : (n:ℝ)^(161/100:ℝ)*R ≤ r) (tight : Tight S r) :
    ∃ (u : A n) (b m : ℕ), u ∈ ball S R ∧ Reduced u b ∧
      Palette (u^b) (maxPow n/b) m ∧
      ShortPowers S r (u^b) (maxPow n/b) ∧
      (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ) ∧ maxPow n/b ≤ n^3 := by
  have np : 0 < n := by have := hn.size; omega
  obtain ⟨u,hu,ord⟩ := initial
  have upper : maxPow n ≤ n^3 := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow, ←rpow_natCast (n:ℝ) 3]
    unfold maxPow
    exact (Nat.floor_le (by positivity)).trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have enough : n ≤ maxPow n := by
    rw [maxPow, Nat.le_floor_iff (by positivity)]
    exact (rpow_one _).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have nontriv (a : ℕ) (ha : 0 < a) (ha' : a ≤ maxPow n) : u^a ≠ 1 := by
    intro eq
    exact ord.not_ge ((Nat.le_of_dvd ha (orderOf_dvd_of_pow_eq_one eq)).trans
      (ha'.trans upper))
  have powers : ShortPowers S r u (maxPow n) := by
    intro a _ ha
    rw [maxPow, Nat.le_floor_iff (by positivity)] at ha
    exact ball_mono ((mul_le_mul_of_nonneg_right ha hr).trans paid) (mem_ball_pow hr hu)
  obtain ⟨b,g⟩ := balance hn u
  let M := ⌊(n:ℝ)^(804/1000:ℝ)⌋₊
  have bound (d : ℕ) (pos : 0 < d) (small : d ≤ n) : (colour u d).card ≤ M := by
    apply Nat.le_floor
    have letters : (colour u d).card ≤ (fixed (u^d)).card :=
      card_le_card (colour_fixed (dvd_refl d))
    have cut := small.trans enough
    exact (Nat.cast_le.mpr letters).trans
      (tight _ (powers _ pos cut) (nontriv _ pos cut)).le
  have init : n ≤ maxPow n/b := by
    rw [Nat.le_div_iff_mul_le g.pos, mul_comm n b]
    apply (common_count g bound).trans
    rw [maxPow,Nat.le_floor_iff (by positivity),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have two : (2:ℝ) ≤ log (n:ℝ)^10 :=
      (by linarith only [hn.long] : (2:ℝ) ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10:ℕ) ≠ 0))
    have mtop : (M:ℝ) ≤ (n:ℝ)^(804/1000:ℝ) := Nat.floor_le (by positivity)
    apply (mul_le_mul two (pow_le_pow_left₀ (by positivity) mtop 2)
      (by positivity) (by positivity)).trans
    rw [← rpow_mul_natCast hn.pos.le]
    exact hn.power (by norm_num)
  have le (a : ℕ) (ha : a ≤ maxPow n/b) : b*a ≤ maxPow n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le g.pos).mp ha
  obtain ⟨m,f⟩ := palette_exists g.balance init np (fun a ha ha' => by
    rw [← pow_mul]
    exact nontriv _ (Nat.mul_pos g.pos ha) (le a ha'))
  have short : ShortPowers S r (u^b) (maxPow n/b) := by
    intro a ha ha'
    rw [← pow_mul]
    exact powers _ (Nat.mul_pos g.pos ha) (le a ha')
  obtain ⟨a,ha,ha',eq⟩ := f.witness
  have bound := (tight _ (short a ha ha') (f.nontriv a ha ha')).le
  rw [eq] at bound
  exact ⟨u,b,m,hu,g,f,short,bound,(Nat.div_le_self _ _).trans upper⟩

variable {m b t q N : ℕ} {u : A n}
variable (g : Reduced u b) (f : Palette (u^b) N m) (hn : Room n)
  (tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ))

include g f hn tight in
theorem long_cut (incl : maxPow n/b ≤ N) : (m/b+1)^2 ≤ N := by
  by_cases e : b ≤ m
  · apply le_trans _ incl
    rw [Nat.le_div_iff_mul_le g.pos]
    have step : (m/b+1)*b ≤ 2*m := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self m b
      omega
    apply le_trans _ (show (2*m)^2 ≤ maxPow n from ?_)
    · apply le_trans _ (Nat.pow_le_pow_left step 2)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (le_self_pow₀ g.pos (by decide))
    rw [maxPow,Nat.le_floor_iff (by positivity)]
    push_cast
    rw [mul_pow]
    have hp : (2:ℝ)^2 ≤ log (n:ℝ)^10 :=
      le_trans (by linarith only [hn.long])
        (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (10:ℕ) ≠ 0))
    apply (mul_le_mul hp (pow_le_pow_left₀ (by positivity) tight 2)
      (by positivity) (by positivity)).trans
    rw [←rpow_mul_natCast hn.pos.le]
    exact hn.power (by norm_num)
  rw [Nat.div_eq_of_lt (lt_of_not_ge e),zero_add,one_pow]
  have := f.enough
  have := g.pos
  have := g.top
  omega

include g f hn in
private theorem log_bounds (sc : Trial n m t q) :
    log (b:ℝ) + log (t:ℝ) ≤ log (m:ℝ) + 1/10000*log (n:ℝ) ∧
    log (t:ℝ) + log (m:ℝ) ≤ 10001/10000*log (n:ℝ) := by
  have np := hn.pos
  have mp := sc.mp
  have lp := hn.plus
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr g.pos
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr sc.range.pos
  have near : (b:ℝ)*t ≤ 18*log (n:ℝ)*m := by
    apply le_of_mul_le_mul_right _ mp
    apply le_trans (b:=(b:ℝ)*(9*log n*n)) (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left sc.above (by positivity))
    have a : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast TrimPalette.joint g f
    linarith only [mul_le_mul_of_nonneg_left a lp.le]
  have first := log_le_log (by positivity) near
  have second := log_le_log (by positivity) sc.above
  rw [log_mul bp.ne' tp.ne',log_mul (by positivity) mp.ne',
    log_mul (by norm_num) lp.ne'] at first
  rw [log_mul tp.ne' mp.ne',log_mul (by positivity) np.ne',
    log_mul (by norm_num) lp.ne'] at second
  exact ⟨by linarith only [first,hn.long,hn.logs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)],
    by linarith only [second,hn.long,hn.logs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]⟩

include g f in
theorem fee (h : Data n m) (incl : maxPow n/b ≤ N) :
    span n m true ^ quotaH n m ≤ N := by
  let t := span n m true
  have hn := h.room
  have sc := h.long
  have np := hn.pos
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr g.pos
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr sc.range.pos
  obtain ⟨near,up⟩ := log_bounds g f hn sc
  have cut (k : ℕ) (fit : (k:ℝ)*log (t:ℝ)+log (b:ℝ) ≤ 161/100*log (n:ℝ)) :
      t^k ≤ N := by
    apply le_trans _ incl
    rw [Nat.le_div_iff_mul_le g.pos,maxPow,Nat.le_floor_iff (by positivity)]
    push_cast
    rw [←log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) bp.ne',log_pow,log_rpow hn.pos]
    exact fit
  unfold quotaH
  split
  · apply cut 3
    unfold t
    push_cast
    linarith only [near,up,sc.lower,hn.plus]
  · rename_i low
    apply cut 4
    unfold t
    push_cast
    linarith only [near,up,low,hn.plus]


end Diameter250.Faster.Independent.EdgeWitness
end
