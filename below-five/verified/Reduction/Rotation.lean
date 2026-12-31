import Reduction.OrbitTools

/-!
# Circle estimates for the graph argument

Successive multiples of a step, stopped at the first approximate return.
-/
noncomputable section
open Real Finset Classical
namespace Babai.Alt.Slot.Build
variable {ε L u v θ M : ℝ} {i l h₀ t₀ : ℕ}

lemma log_ratio (a : 0 < u) (b : 0 < v) (e : u ≤ (1+ε)*v) :
    log u-log v ≤ ε := by
  rw [←log_div a.ne' b.ne']
  exact (log_le_sub_one_of_pos (div_pos a b)).trans
    (by linarith only [(div_le_iff₀ b).mpr e])

lemma relative_log (a : 0 < v) (b : 0 ≤ ε) (c : ε ≤ 1/2) (e : |u-v| ≤ ε*v) :
    0 < u ∧ |log u - log v| ≤ 2*ε := by
  have d : v ≤ 2*u := by
    linarith only [(abs_le.mp e).1,mul_le_mul_of_nonneg_right c a.le]
  have f : 0 < u := by linarith only [d,a]
  refine ⟨f,abs_le.mpr ⟨?_,?_⟩⟩
  · have y : v ≤ (1+2*ε)*u := by
      linarith only [(abs_le.mp e).1,mul_le_mul_of_nonneg_left d b]
    linarith only [log_ratio a f y]
  exact (log_ratio f a (ε:=ε) (by linarith only [(abs_le.mp e).2])).trans (by linarith only [b])

lemma root_ratio (a : 0 < v) : √v = exp (-(log v)/2)*v := by
  rw [sqrt_eq_rpow,rpow_def_of_pos a]
  conv_rhs => rhs;rw [←exp_log a]
  rw [←exp_add]
  congr 1
  ring

def dropoff (m : ℝ) := exp ((1-m)/2)

lemma dropoff_pos (m : ℝ) : 0 < dropoff m := exp_pos _

lemma dropoff_bound (b : 30 ≤ m) : dropoff m ≤ 1/10^6 := by
  rw [←log_le_log_iff (dropoff_pos _) (by norm_num),dropoff,log_exp,
    log_div (by norm_num) (by norm_num),log_one,log_pow,Nat.cast_ofNat]
  have w := Real.log_le_log (by norm_num) (show (10:ℝ) ≤ (101/100:ℝ)^232 by norm_num)
  rw [Real.log_pow] at w
  push_cast at w
  linarith only [b,w,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<101/100)]

def turns (L θ : ℝ) (i : ℕ) : ℤ := ⌊((i:ℝ)*θ)/L⌋
def place (L θ : ℝ) (i : ℕ) := (i:ℝ)*θ - turns L θ i * L
def loops (L θ M : ℝ) (i : ℕ) :=
  0 < i ∧ ∃ q : ℤ, |(i:ℝ)*θ - q*L| ≤ M

lemma place_zero (L θ : ℝ) : place L θ 0 = 0 := by simp [place,turns]

lemma place_range (e : 0 < L) (θ : ℝ) (i : ℕ) :
    0 ≤ place L θ i ∧ place L θ i < L := by
  have a := (le_div_iff₀ e).mp (Int.floor_le ((i:ℝ)*θ/L))
  have b := (div_lt_iff₀ e).mp (Int.lt_floor_add_one ((i:ℝ)*θ/L))
  unfold place turns
  exact ⟨sub_nonneg.mpr a,by linarith only [b]⟩

lemma place_diff (il : i < l) (b : |place L θ l-place L θ i| ≤ M) :
    loops L θ M (l-i) := by
  refine ⟨by omega,turns L θ l-turns L θ i,?_⟩
  rw [Nat.cast_sub il.le,Int.cast_sub,show ((l:ℝ)-i)*θ-((turns L θ l:ℝ)-turns L θ i)*L =
    place L θ l-place L θ i by unfold place;ring]
  exact b

lemma bin_diff (m : 0 < M) (a : 0 ≤ u) (b : 0 ≤ v)
    (f : ⌊u/M⌋₊ = ⌊v/M⌋₊) : |u-v| ≤ M := by
  have a₀ := (le_div_iff₀ m).mp (Nat.floor_le (div_nonneg a m.le))
  have a₁ := (div_lt_iff₀ m).mp (Nat.lt_floor_add_one (u/M))
  have b₀ := (le_div_iff₀ m).mp (Nat.floor_le (div_nonneg b m.le))
  have b₁ := (div_lt_iff₀ m).mp (Nat.lt_floor_add_one (v/M))
  rw [f] at a₀ a₁
  exact abs_sub_le_iff.mpr ⟨by linarith only [a₁,b₀],by linarith only [a₀,b₁]⟩

lemma loop_found (e : 0 < L) (m : 0 < M) (θ : ℝ) :
    ∃ i ≤ ⌈L/M⌉₊, loops L θ M i := by
  let N := ⌈L/M⌉₊
  let f (i : ℕ) := ⌊place L θ i/M⌋₊
  have z : Set.MapsTo f ↑(range (N+1)) ↑(range N) := by
    intro i _
    obtain ⟨a,b⟩ := place_range e θ i
    exact mem_range.mpr ((Nat.floor_lt (div_nonneg a m.le)).mpr
      ((div_lt_div_of_pos_right b m).trans_le (Nat.le_ceil _)))
  obtain ⟨i,hi,l,hl,q,d⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range N).card < (range (N+1)).card) z
  have u := bin_diff m (place_range e θ i).1 (place_range e θ l).1 d
  have a : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
  have b : l ≤ N := Nat.le_of_lt_succ (mem_range.mp hl)
  change ∃ i ≤ N, _
  rcases lt_or_gt_of_ne q with c|c
  · rw [abs_sub_comm] at u
    exact ⟨l-i,by omega,place_diff c u⟩
  exact ⟨i-l,by omega,place_diff c u⟩

structure Spin (L θ M : ℝ) (l : ℕ) : Prop where
  wide : 30 ≤ M
  low : 2*M < θ
  high : θ+2*M < L
  count : l+1 ≤ ⌈L/M⌉₊
  stop : loops L θ M (l+1)
  early : ∀ i ≤ l, ¬loops L θ M i

lemma spin (e : 30 ≤ M) (a : 2*M < θ) (b : θ+2*M < L) :
    ∃ l, Spin L θ M l := by
  obtain ⟨i,hi,u⟩ := loop_found (by linarith : 0<L) (by linarith : 0<M) θ
  have q : ∃ i, loops L θ M i := ⟨i,u⟩
  have v := Nat.find_spec q
  have p := v.1
  have y : Nat.find q - 1 + 1 = Nat.find q := by omega
  exact ⟨Nat.find q-1,e,a,b,y.le.trans ((Nat.find_min' q u).trans hi),y.symm ▸ v,
    fun j hj => Nat.find_min q (by omega)⟩

namespace Spin
variable (o : Spin L θ M l)
include o

lemma pos : 0 < L := by linarith only [o.wide,o.low,o.high]

lemma between (e : 0 < i) (c : i ≤ l) :
    M < place L θ i ∧ M < L-place L θ i := by
  obtain ⟨a,b⟩ := place_range o.pos θ i
  constructor
  · by_contra! d
    exact o.early i c ⟨e,turns L θ i,by change |place L θ i| ≤ M;rwa [abs_of_nonneg a]⟩
  by_contra! d
  apply o.early i c
  refine ⟨e,turns L θ i+1,?_⟩
  rw [Int.cast_add,Int.cast_one,show (i:ℝ)*θ-((turns L θ i:ℝ)+1)*L =
    place L θ i-L by unfold place;ring,abs_of_neg (sub_neg.mpr b)]
  linarith only [d]

lemma apart {a b : ℕ} (c : a ≤ l) (d : b ≤ l) (q : a ≠ b) :
    M < |place L θ a-place L θ b| := by
  by_contra! s
  rcases lt_or_gt_of_ne q with e|e
  · rw [abs_sub_comm] at s
    exact o.early (b-a) (by omega) (place_diff e s)
  exact o.early (a-b) (by omega) (place_diff e s)

lemma step (i : ℕ) : place L θ (i+1) = place L θ i + θ ∨
    place L θ (i+1) = place L θ i + θ - L := by
  let w : ℤ := turns L θ (i+1)-turns L θ i
  have z : place L θ (i+1) = place L θ i + θ - w*L := by
    unfold place w
    rw [Int.cast_sub,Nat.cast_succ]
    ring
  obtain ⟨a,b⟩ := place_range o.pos θ i
  obtain ⟨c,d⟩ := place_range o.pos θ (i+1)
  have u : (-1:ℝ) < w := lt_of_mul_lt_mul_right (by
    linarith only [z,a,d,o.low,o.wide] : -1*L < (w:ℝ)*L) o.pos.le
  have v : (w:ℝ) < 2 := lt_of_mul_lt_mul_right (by
    linarith only [z,b,c,o.high,o.wide] : (w:ℝ)*L < 2*L) o.pos.le
  have u' : -1 < w := by exact_mod_cast u
  have v' : w < 2 := by exact_mod_cast v
  rcases (by omega : w = 0 ∨ w = 1) with h|h
  · left;simpa only [h,Int.cast_zero,zero_mul,sub_zero] using z
  right;simpa only [h,Int.cast_one,one_mul] using z

end Spin

namespace Spin
variable (o : Spin L θ M l)
include o

lemma final_angle : |place L θ l + θ - L| ≤ M := by
  obtain ⟨q,v⟩ := o.stop.2
  let w : ℤ := q-turns L θ l
  have z : |place L θ l + θ - w*L| ≤ M := by
    rw [show place L θ l + θ - w*L = ((l+1:ℕ):ℝ)*θ-q*L by
      unfold place w
      rw [Int.cast_sub,Nat.cast_succ]
      ring]
    exact v
  obtain ⟨a,b⟩ := place_range o.pos θ l
  have u : (0:ℝ) < w := lt_of_mul_lt_mul_right (by
    linarith only [(abs_le.mp z).2,a,o.low,o.wide] : 0*L < (w:ℝ)*L) o.pos.le
  have e : (w:ℝ) < 2 := lt_of_mul_lt_mul_right (by
    linarith only [(abs_le.mp z).1,b,o.high,o.wide] : (w:ℝ)*L < 2*L) o.pos.le
  have u' : 0 < w := by exact_mod_cast u
  have e' : w < 2 := by exact_mod_cast e
  simpa only [show w=1 by omega,Int.cast_one,one_mul] using z

lemma expense : (l:ℝ)*M ≤ L := by
  have p : 0 < M := by linarith only [o.wide]
  have c : ((l+1:ℕ):ℝ) ≤ ⌈L/M⌉₊ := Nat.cast_le.mpr o.count
  rw [Nat.cast_succ] at c
  have d := Nat.ceil_lt_add_one (div_nonneg o.pos.le p.le)
  exact (le_div_iff₀ p).mp (by linarith only [c,d])

lemma length : (l:ℝ) ≤ L := by
  linarith only [o.expense,Nat.cast_nonneg (α:=ℝ) l,
    mul_le_mul_of_nonneg_left o.wide (Nat.cast_nonneg (α:=ℝ) l)]

end Spin

lemma dropoff_anti (e : u ≤ v) : dropoff v ≤ dropoff u :=
  exp_le_exp.mpr (by linarith only [e])

lemma dropoff_shift (e : 30 ≤ M) (m : ℝ) : 2*dropoff (m+M) ≤ dropoff m := by
  have x := (exp_le_exp.mpr (by linarith only : -M/2 ≤ (1-M)/2)).trans (dropoff_bound e)
  have y := mul_le_mul_of_nonneg_left x (dropoff_pos m).le
  unfold dropoff at *
  rw [show (1-(m+M))/2 = (1-m)/2 + -M/2 by ring,exp_add]
  linarith only [y,exp_pos ((1-m)/2)]

lemma pack_sum (e : 30 ≤ M) (U : Finset ℕ) (f : ℕ → ℝ)
    (low : ∀ i ∈ U, m ≤ f i) (sep : ∀ i ∈ U, ∀ l ∈ U, i ≠ l → M < |f i-f l|) :
    ∑ i ∈ U, dropoff (f i) ≤ 2*dropoff m := by
  induction U using Finset.strongInductionOn generalizing m with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨i,hi,b⟩ := exists_min_image U f h
      have lo : ∀ j ∈ U.erase i, m+M ≤ f j := by
        intro j hj
        obtain ⟨ne,d⟩ := mem_erase.mp hj
        have q := sep j d i hi ne
        rw [abs_of_nonneg (sub_nonneg.mpr (b j d))] at q
        linarith only [low i hi,q]
      have u := ih _ (erase_ssubset hi) lo (fun j hj l hl =>
        sep j (mem_of_mem_erase hj) l (mem_of_mem_erase hl))
      rw [←sum_erase_add _ _ hi]
      linarith only [u,dropoff_shift e m,dropoff_anti (low i hi)]
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact mul_nonneg (by norm_num) (dropoff_pos _).le

end Babai.Alt.Slot.Build
end
