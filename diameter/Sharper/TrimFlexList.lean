import Faster.LongList
import TrimDecode

/-!
The counting argument of Faster.Commute and the telescope of TrimList
with the number of period classes supplied independently of the trial.
-/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code Diameter250.XIII
namespace Diameter250.Faster.Independent.TrimFlexList

section
open Finset Equiv Equiv.Perm Classical
variable {n N m k q : ℕ} {w : A n} {S B : Finset (A n)}
    {μ : Babai.Law B} {r s t R : ℝ}

private lemma record_bound {a b u W V : A n}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hR : 12*s + 2*t + 4*r ≤ R)
    (ha : a ∈ ball S (6*s)) (hb : b ∈ ball S (6*s))
    (hu : u ∈ ball S (r+2*t)) (hW : W ∈ ball S r) (hV : V ∈ ball S r) :
    word a b u W V ∈ ball S R := by
  refine ball_mono hR ?_
  rw [show 12*s + 2*t + 4*r = 6*s + (r+6*s) + (r+2*t+2*r) by ring]
  exact mem_ball_mul (by positivity) (by positivity)
    (mem_ball_mul (by positivity) (by positivity) ha (mem_ball_mul hr (by positivity) hV hb))
    (conjugate_length (by positivity) hr hu hW)

private lemma decode_card {U F : Finset (A n)}
    (h : Draw μ m k q)
    {H : ℕ} (low : 2 ≤ H) (rate : TrimRate.RateAt n m k q H)
    (f : Palette w N m) (hB : B ⊆ ball S r)
    (hiso : Tight S (12*s)) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hR : 12*s + 2*t + 4*r ≤ R)
    (hU : U ⊆ ball S (6*s)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (r+2*t)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : 1000000*(heavy w 1000000 (TrimRate.cap m H)).card ≤ n)
    (hg : n ≤ 100000000*(goodLetters w k).card) :
    U.card * (U.card * F.card) ≤ n^2 * (ball S R).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) x p :=
    Readable U w (TrimRate.cap m H) k q d.1 d.2.1 d.2.2 p x
  rw [← card_product, ← card_product]
  refine list_code (μ:=μ.independent μ) h.trial.room X _ (goodLetters w k) hg E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx x hx'
    simp only [X,mem_product] at hx
    simp only [goodLetters,mem_sdiff,shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx'
    exact TrimDecode.decode h low rate f hc hx.1 hx.2.1 (hf u hx.2.2) hh hx'
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact record_bound hr hs ht hR (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact Diameter250.Code.recover hiso hs hU hx.1 hx.2.1 hy.1 hy.2.1

private lemma log_count {x y a b d c : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (h : x^2 * b ≤ (y*c) * (d^2*a)) :
    2*log x ≤ log y + log a - log b + (2*log d + log c) := by
  have e := Real.log_le_log (mul_pos (pow_pos hx 2) hb) h
  rw [log_mul (pow_pos hx 2).ne' hb.ne', log_pow,
    log_mul (mul_pos hy hc).ne' (mul_pos (pow_pos hd 2) ha).ne',
    log_mul hy.ne' hc.ne', log_mul (pow_pos hd 2).ne' ha.ne', log_pow,
    Nat.cast_ofNat] at e
  linarith only [e]

/-- The larger centraliser is charged once through the conjugate count.
The two factors on the left both come from the smaller centraliser. -/
theorem commuter_step (hn : Room n) (f : Palette w N m) (up : N ≤ n^3)
    (pw : ShortPowers S r w N) (h : Draw μ m k q)
    {H : ℕ} (low : 2 ≤ H) (rate : TrimRate.RateAt n m k q H)
    (hB : B ⊆ ball S r)
    (hh : 1000000*(heavy w 1000000 (TrimRate.cap m H)).card ≤ n)
    (hs : n ≤ 100000000*(goodLetters w k).card)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (hR : 12*s + 2*t + 4*r ≤ R)
    (sep : Tight S (14*t)) :
    2*cent S w s ≤ cent S w t + volume S R - volume S t + (2*log n + log (rootFactor n : ℝ)) := by
  have s0 := hr.trans hrs
  have t0 := s0.trans hst
  have pr : Prepared S t w N :=
    ⟨hn,t0,sep,f.balanced,up,pw.mono (hrs.trans hst)⟩
  obtain ⟨j,hj,hj',he⟩ := f.witness
  let U := commuters S (6*s) w
  let F := conjugates S t (w^j)
  have hU : U ⊆ ball S (6*s) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ v ∈ U, v*w = w*v := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (r+2*t) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact conjugate_length hr t0 (pw j hj hj') hz
  have hf : ∀ v ∈ F, (fixed v).card = m := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact (fixed_conjugate z _).trans he
  have decode := decode_card h low rate f hB (sep.mono (by linarith : 12*s ≤ 14*t))
    hr s0 t0 hR hU hc hF hf hh hs
  have count : U.card^2 * (ball S t).card ≤
      ((commuters S (6*t) w).card * rootFactor n) * (n^2 * (ball S R).card) := by
    calc
      _ ≤ U.card^2 * ((commuters S (6*t) w).card * (rootFactor n * F.card)) :=
        Nat.mul_le_mul_left _ (pr.conjugates_bound hj hj')
      _ = ((commuters S (6*t) w).card * rootFactor n) * (U.card * (U.card * F.card)) := by
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ decode
  have root : 0 < (rootFactor n : ℝ) := by
    have np : 0 < n := Nat.cast_pos.mp hn.pos
    unfold rootFactor
    positivity
  refine log_count (commuter_pos S w s) (commuter_pos S w t)
    (Vtlean.NonVN.card_pos S R) (Vtlean.NonVN.card_pos S t) hn.pos root ?_
  exact_mod_cast count

end

variable {n m b d l N : ℕ} {S : Finset (A n)} {r : ℝ} {u : A n}

private theorem fees (hn : Room n) (low : (start n:ℝ) ≤ volume S r) :
    log (rootFactor n:ℝ) + (2*log n + log (rootFactor n:ℝ)) ≤
      26/1000000 * volume S r := by
  have root : log (rootFactor n:ℝ) ≤ 12*log (n:ℝ)^2 + 2*log (n:ℝ) := by
    have lp := hn.plus
    have c := Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log (n:ℝ))
    unfold rootFactor
    push_cast
    rw [Real.log_pow,Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right c.le lp.le]
  have base : (1000 * log (n:ℝ))^2 ≤ volume S r := (Nat.le_ceil _).trans low
  linarith only [base,root,hn.plus,mul_le_mul_of_nonneg_right hn.L hn.plus.le]

private lemma commuter_mono {s t : ℝ} {w : A n} (hst : s ≤ t) :
    (commuters S (6*s) w).card ≤ (commuters S (6*t) w).card := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨len,comm⟩ := mem_commuters.mp ha
  exact mem_commuters.mpr
    ⟨ball_mono (mul_le_mul_of_nonneg_left hst (by norm_num)) len,comm⟩

theorem long_list (f : Palette (u^b) N m) (hn : Room n) (up : N ≤ n^3)
    (ch : ∃ t q H, Trial n m t q ∧ 2 ≤ H ∧ TrimRate.RateAt n m t q H ∧
      n ≤ 100000000*(goodLetters (u^b) t).card ∧
      1000000*(heavy (u^b) 1000000 (TrimRate.cap m H)).card ≤ n)
    (hr : 0 ≤ r)
    (pw : ShortPowers S r (u^b) N) (h : Level S r (start n))
    (sep : Tight S (14*stage r 219)) (cost : Calm S r)
    (T : Fin l → Fin n) (hd : 0 < d) (hd' : d ≤ n) :
    ((listImages S r T (colour u d)).card:ℝ) ≤ exp (598/100000*volume S r) := by
  let w := u^b
  let D := listImages S r T (colour u d)
  by_cases empty : D.card = 0
  · change (D.card:ℝ) ≤ _
    rw [empty,Nat.cast_zero]
    exact (exp_pos _).le
  have dp : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
  change (D.card:ℝ) ≤ _
  rw [← Real.log_le_iff_le_exp dp]
  have inner (i : ℕ) : r ≤ innerStage r i := by
    have a := (stage_start hr).trans (innerStage_mono hr (Nat.zero_le i))
    linarith only [a,hr]
  have incl (i : ℕ) : innerStage r i ≤ stage r i := by
    linarith only [stage_add r i,hr]
  have large (i : ℕ) : r ≤ stage r i := (inner i).trans (incl i)
  have sep' (i : ℕ) (hi : i ≤ 219) : Tight S (14*stage r i) :=
    sep.mono (mul_le_mul_of_nonneg_left (stage_mono hr hi) (by norm_num))
  have sub : colour u d ⊆ fixed (w^d) := by
    unfold w
    rw [← pow_mul,mul_comm b d]
    exact colour_fixed (dvd_mul_right d b)
  have dn := hd'.trans f.enough
  obtain ⟨t,q,cut,sc,low,rate,hs,hh⟩ := ch
  obtain ⟨μ,hm⟩ := draw h sc
  let E := fun i => volume S (stage r i)
  let H := fun i => log (stabCount S (innerStage r i) T:ℝ)
  let C := fun i => cent S w (stage r i)
  let O := (reachable S T r).card
  have init := (ball_le_stab_mul S hr T).trans
    (Nat.mul_le_mul_right O (stabCount_mono S T (stage_start hr)))
  have pos (i : ℕ) : 0 < (stabCount S (innerStage r i) T:ℝ) :=
    Nat.cast_pos.mpr (stabCount_pos _ _ _)
  have op : 0 < (O:ℝ) := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr ⟨T,mem_reachable.mpr ⟨1,one_ball S r,one_smul _ _⟩⟩
  have root : 0 < (rootFactor n:ℝ) := by
    have np := hn.pos
    unfold rootFactor
    push_cast
    positivity
  refine telescope (E:=E) (H:=H) (C:=C) (O:=log (O:ℝ)) (U:=volume S r)
    (A:=log (rootFactor n:ℝ)) (B:=2*log n + log (rootFactor n:ℝ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (volume_nonneg S r) (fees hn h.size)
  · have a := Real.log_le_log (Vtlean.NonVN.card_pos S r) (Nat.cast_le.mpr init)
    rw [Nat.cast_mul, Real.log_mul (pos 0).ne' op.ne'] at a
    exact a
  · intro i _
    have a := stab_mul_le_ball S hr (hr.trans (inner i)) T
    rw [stage_add r i] at a
    unfold H E volume
    rw [← Real.log_mul (pos i).ne' op.ne']
    exact Real.log_le_log (mul_pos (pos i) op) (by exact_mod_cast a)
  · intro i hi
    have pr : Prepared S (innerStage r i) w N :=
      ⟨hn,hr.trans (inner i),
        (sep' i (by omega)).mono (mul_le_mul_of_nonneg_left (incl i) (by norm_num)),
        f.balanced,up,pw.mono (inner i)⟩
    have a := stab_step pr hr (inner i) T (D:=D) hd dn (pw d hd dn)
      (Finset.filter_subset _ _) (fun _ hy =>
        funext fun k => mem_fixed.mp (sub ((Finset.mem_filter.mp hy).2 k)))
    have b' := a.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (stabCount_mono S T (stage_step hr i))
        (commuter_mono (S:=S) (w:=w) (incl i))))
    unfold H C cent
    have cp := commuter_pos S w (stage r i)
    rw [← Real.log_mul (pos i).ne' dp.ne', ← Real.log_mul (pos (i+1)).ne' cp.ne',
      ← Real.log_mul (mul_pos (pos (i+1)) cp).ne' root.ne']
    exact Real.log_le_log (mul_pos (pos i) dp) (by exact_mod_cast b')
  · intro i hi
    exact commuter_step hn f up pw hm low rate (fun _ h => h) hh hs hr (large i)
      (stage_mono hr (show i ≤ i+12 by omega)) (stage_far hr i) (sep' _ (by omega))
  · intro i _ hi
    have a := commuter_step hn f up pw hm low rate (fun _ h => h) hh hs hr (large i)
      le_rfl (stage_near hr i) (sep' i (by omega))
    unfold C E
    linarith only [a]
  · exact fun _ _ ij => volume_le (ball_mono (stage_mono hr ij))
  · exact fun i => volume_le (ball_mono (large i))
  exact stage_cost cost

end Diameter250.Faster.Independent.TrimFlexList
end
