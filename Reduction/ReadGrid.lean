import Reduction.StartColumns

/-! §4 of the reading proof. The grid uses the first positive return of
addition by s, with no coprimality assumption. Its last point gives the
scale for separating two rows. -/

noncomputable section
open Real
namespace Babai.Alt.Reading.Grid

def index (N s i : ℕ) := (i * s) % N

variable {N s b i : ℕ} {H L d ρ m : ℝ}

lemma next_index (N s i : ℕ) :
    index N s (i + 1) = (index N s i + s) % N := by
  unfold index
  rw [Nat.succ_mul, Nat.add_mod (i*s) s, Nat.add_mod ((i*s)%N) s, Nat.mod_mod]

/-- The first return happens at step t+1. Every earlier step is one
of the two strict cases used for the row and column operations. -/
theorem first_return (hs : 0 < s) (hsN : s < N) :
    ∃ t < N, index N s t = N - s ∧ index N s (t+1) = 0 ∧
      ∀ i < t, 0 < index N s (i+1) ∧ index N s (i+1) < N ∧
        ((index N s i + s < N ∧ index N s (i+1) = index N s i + s) ∨
         (N < index N s i + s ∧ index N s (i+1) + N = index N s i + s)) := by
  have hN := hs.trans hsN
  have step (i : ℕ) :
      (index N s i + s < N ∧ index N s (i+1) = index N s i + s) ∨
      (N ≤ index N s i + s ∧ index N s (i+1) + N = index N s i + s) := by
    rw [next_index]
    rcases lt_or_ge (index N s i + s) N with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · have hb : index N s i < N := Nat.mod_lt _ hN
      refine Or.inr ⟨h, ?_⟩
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
  have back : index N s (N-1+1) = 0 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
    simp [index]
  have existsBack : ∃ t, index N s (t+1) = 0 := ⟨_, back⟩
  let t := Nat.find existsBack
  have endAt : index N s (t+1) = 0 := Nat.find_spec existsBack
  have bound : t ≤ N - 1 := Nat.find_min' existsBack back
  refine ⟨t, by omega, ?_, endAt, ?_⟩
  · rcases step t with h | h <;> omega
  · intro i hi
    have nz : index N s (i+1) ≠ 0 := Nat.find_min existsBack hi
    refine ⟨Nat.pos_of_ne_zero nz, Nat.mod_lt _ hN, ?_⟩
    rcases step i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h.2⟩

/-- Number of intervals and their actual width. -/
theorem mesh (hH : 10000 ≤ H) (hL : 100000*H ≤ L) :
    let N := ⌈L/H⌉₊
    let ρ := L/(N:ℝ)
    0 < N ∧ (99/100)*H ≤ ρ ∧ ρ ≤ H ∧ (N:ℝ)*ρ = L := by
  let N := ⌈L/H⌉₊
  have hHp : 0 < H := by linarith
  have hLp : 0 < L := by linarith
  have hp : 0 < L/H := div_pos hLp hHp
  have a : L ≤ (N:ℝ)*H := (div_le_iff₀ hHp).mp (Nat.le_ceil _)
  have b : ((N:ℝ)-1)*H < L := (lt_div_iff₀ hHp).mp
    (by linarith only [show (N:ℝ) < L/H+1 from Nat.ceil_lt_add_one hp.le])
  have hn : 0 < (N:ℝ) := hp.trans_le (Nat.le_ceil _)
  refine ⟨Nat.cast_pos.mp hn, (le_div_iff₀ hn).mpr ?_, (div_le_iff₀ hn).mpr ?_, ?_⟩
  · change 99/100*H*N ≤ L
    linarith
  · change L ≤ H*N
    linarith
  · change (N:ℝ)*(L/N) = L
    field_simp

/-- For d < 1 the real ceiling is zero as log d / ρ is strictly above -1. -/
theorem stride (hH : 10000 ≤ H) (hρ : 99/100*H ≤ ρ) (hρH : ρ ≤ H)
    (hn : (N:ℝ)*ρ = L) (hd : 1/30 ≤ d) (hu : d < exp (L - 3*H)) :
    let s := ⌈log d / ρ⌉₊ + 1
    0 < s ∧ s < N ∧ ρ ≤ (s:ℝ)*ρ - log d ∧ (s:ℝ)*ρ - log d < 2*ρ := by
  have hp : 0 < ρ := by linarith
  have dp : 0 < d := by linarith
  have low : -ρ < log d := by
    apply (lt_log_iff_exp_lt dp).mpr
    rw [exp_neg, ← one_div]
    exact (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<30)
      (by linarith only [Real.add_one_le_exp ρ, hH, hρ] : 30 < exp ρ)).trans_le hd
  have high : log d < L - 3*H := (log_lt_iff_lt_exp dp).mpr hu
  let x := log d / ρ
  have cx : (⌈x⌉₊:ℝ) < x+1 := by
    rcases le_or_gt 0 x with h | h
    · exact Nat.ceil_lt_add_one h
    · have z : ⌈x⌉₊ ≤ 0 := Nat.ceil_le.mpr (by simpa using h.le)
      rw [Nat.eq_zero_of_le_zero z, Nat.cast_zero]
      have : -1 < x := (lt_div_iff₀ hp).mpr (by linarith)
      linarith
  have lo : log d ≤ (⌈x⌉₊:ℝ)*ρ := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hi : ((⌈x⌉₊:ℝ)-1)*ρ < log d := (lt_div_iff₀ hp).mp
    (show (⌈x⌉₊:ℝ)-1 < x by linarith)
  have sN : (⌈x⌉₊:ℝ)+1 < (N:ℝ) := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    linarith
  refine ⟨Nat.succ_pos _, ?_, ?_, ?_⟩
  · exact_mod_cast sN
  · change ρ ≤ ((⌈x⌉₊+1:ℕ):ℝ)*ρ - log d
    push_cast
    linarith
  · change ((⌈x⌉₊+1:ℕ):ℝ)*ρ - log d < 2*ρ
    push_cast
    linarith

private lemma mesh_exp (hρ : 9900 ≤ ρ) : (10:ℝ)^18 ≤ exp ρ := by
  have h : (1000:ℝ) ≤ exp (ρ/6) := by linarith only [add_one_le_exp (ρ/6), hρ]
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) h 6
  rw [← exp_nat_mul, show ((6:ℕ):ℝ)*(ρ/6) = ρ by push_cast; ring] at p
  exact le_trans (by norm_num) p

/-- All allowed sizes at the final index satisfy the two requirements
for the last pair test, including the factor 10^6 of size uncertainty. -/
theorem terminal (hH : 10000 ≤ H) (hρ : 99/100*H ≤ ρ) (hρH : ρ ≤ H)
    (hn : (N:ℝ)*ρ = L) (hs : 0 < s) (hbs : b+s=N) (hd : 0 < d)
    (lo : ρ ≤ (s:ℝ)*ρ - log d) (hi : (s:ℝ)*ρ - log d < 2*ρ)
    (ml : exp (b*ρ) / 10^6 ≤ m) (mu : m ≤ 10^6*exp (b*ρ)) :
    m ≤ exp L / 10 ∧ exp (-4*H) ≤ m*d/exp L ∧ m*d/exp L ≤ 1/10^10 := by
  have hp : 0 < ρ := by linarith
  have hh := mesh_exp (show 9900 ≤ ρ by linarith)
  have bs : (b:ℝ) + s = N := by exact_mod_cast hbs
  have hL : L = (b:ℝ)*ρ + s*ρ := by rw [← add_mul, bs, hn]
  have fact : exp L = exp (b*ρ) * exp (s*ρ) := by rw [hL,exp_add]
  have hB := exp_pos (b*ρ)
  have es : (10:ℝ)^18 ≤ exp (s*ρ) := by
    have h1 : (1:ℝ) ≤ s := by exact_mod_cast hs
    exact hh.trans (exp_le_exp.mpr (by nlinarith))
  have md : 0 < exp (b*ρ)*d := mul_pos hB hd
  have high : (10:ℝ)^18 * (exp (b*ρ)*d) ≤ exp L := by
    have h := mul_le_mul_of_nonneg_right (hh.trans (exp_le_exp.mpr lo)) md.le
    rw [exp_sub, exp_log hd] at h
    rw [fact]
    exact h.trans_eq (by field_simp)
  have low : exp (-4*H) * exp L ≤ (exp (b*ρ)*d)/10^6 := by
    have e : -4*H + L + ρ ≤ b*ρ + log d := by linarith
    have a := exp_le_exp.mpr e
    rw [exp_add,exp_add,exp_add,exp_log hd] at a
    linarith only [a, mul_le_mul_of_nonneg_left hh
      (mul_pos (exp_pos (-4*H)) (exp_pos L)).le,
      mul_pos (exp_pos (-4*H)) (exp_pos L)]
  refine ⟨?_, (le_div_iff₀ (exp_pos L)).mpr ?_, (div_le_iff₀ (exp_pos L)).mpr ?_⟩
  · rw [fact]
    linarith only [mu, hB, mul_le_mul_of_nonneg_left es hB.le]
  · linarith only [low, mul_le_mul_of_nonneg_right ml hd.le]
  · linarith only [high, md, mul_le_mul_of_nonneg_right mu hd.le]

/-- Input and output size invariant, independent of the number of steps. -/
def Fits (ρ m : ℝ) (b : ℕ) : Prop :=
  exp (b*ρ) / 10^6 ≤ m ∧ m ≤ 10^6 * exp (b*ρ)

/-- Incorporating the *actual* size m in the ceiling prevents the
factor of 10^6 from being raised to the number of steps. -/
def matrices (ρ m d : ℝ) (b s : ℕ) : ℕ :=
  ⌈exp (((b:ℝ)+s)*ρ)/(m*d)⌉₊

theorem matrix_bounds (hρ : 9900 ≤ ρ) (hd : 0 < d)
    (lo : ρ ≤ (s:ℝ)*ρ - log d) (hi : (s:ℝ)*ρ - log d < 2*ρ)
    (hm : Fits ρ m b) :
    let M := (matrices ρ m d b s : ℝ)
    let E := exp (((b:ℝ)+s)*ρ)
    exp ρ / 10^6 ≤ M ∧ M ≤ 1 + 10^6*exp (2*ρ) ∧
    E ≤ M*(m*d) ∧ M*(m*d) ≤ 101/100*E := by
  let E := exp (((b:ℝ)+s)*ρ)
  let M := (matrices ρ m d b s : ℝ)
  have mb := exp_pos (b*ρ)
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm.1
  have md := mul_pos mp hd
  have eq : E = exp (b*ρ) * exp (s*ρ-log d) * d := by
    unfold E
    rw [add_mul, exp_add, exp_sub, exp_log hd]
    field_simp
  have scale : exp ρ / 10^6 * (m*d) ≤ E := by
    have h := mul_le_mul hm.2 (exp_le_exp.mpr lo) (exp_pos ρ).le
      (by positivity : 0 ≤ 10^6*exp (b*ρ))
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right h hd.le]
  have cap : E ≤ 10^6 * exp (2*ρ) * (m*d) := by
    have h := mul_le_mul hm.1 (exp_le_exp.mpr hi.le) (exp_pos _).le mp.le
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_right h hd.le]
  have ce : E ≤ M*(m*d) := (div_le_iff₀ md).mp (Nat.le_ceil _)
  have ep : 0 < E := exp_pos _
  have ct : (M-1)*(m*d) < E := (lt_div_iff₀ md).mp
    (by linarith only [show M < E/(m*d)+1 from Nat.ceil_lt_add_one (div_pos ep md).le])
  have mh : 100*(m*d) ≤ E := by
    linarith only [scale, md, mul_le_mul_of_nonneg_right (mesh_exp hρ) md.le]
  refine ⟨(mul_le_mul_iff_left₀ md).mp (scale.trans ce), ?_, ce, ?_⟩
  · change M ≤ 1+10^6*exp (2*ρ)
    apply (mul_le_mul_iff_left₀ md).mp
    linarith only [ct,cap]
  · change M*(m*d) ≤ 101/100*E
    linarith only [ct,mh]

/-- The first branch samples mM tests in each of exp L columns. The
second samples M tests in each of m columns. Here j is the next index. -/
def Branch (N s b j : ℕ) (L m M c a : ℝ) : Prop :=
  (b+s < N ∧ j = b+s ∧ c = exp L ∧ a = m*M) ∨
  (N < b+s ∧ j+N = b+s ∧ c = m ∧ a = M)

/-- Both branches fit the same input conditions of select_columns. -/
theorem step_size {c a : ℝ} {j : ℕ}
    (hρ : 9900 ≤ ρ) (hn : (N:ℝ)*ρ = L) (hsN : s < N)
    (hd : 0 < d) (lo : ρ ≤ (s:ℝ)*ρ - log d) (hi : (s:ℝ)*ρ - log d < 2*ρ)
    (hm : Fits ρ m b) (hj : 0 < j)
    (br : Branch N s b j L m (matrices ρ m d b s) c a) :
    let T := c*a*(d/exp L)
    exp (j*ρ) ≤ T ∧ T ≤ 101/100*exp (j*ρ) ∧ 1 ≤ T ∧ a*(d/exp L) ≤ 1/36000 := by
  let T := c*a*(d/exp L)
  let M := (matrices ρ m d b s : ℝ)
  have hρp : 0 < ρ := by linarith
  have jl := exp_pos (j*ρ)
  have nl := exp_pos L
  obtain ⟨_,_,below,above⟩ := matrix_bounds hρ hd lo hi hm
  have size : exp (j*ρ) ≤ T ∧ T ≤ 101/100*exp (j*ρ) ∧
      exp (j*ρ) * exp ρ / 10^6 ≤ c := by
    rcases br with ⟨step,hj',hc,ha⟩ | ⟨_,step,hc,ha⟩
    · have eq : T = M*(m*d) := by
        unfold T M
        rw [hc,ha]
        field_simp
      have cast : (j:ℝ) = b+s := by exact_mod_cast hj'
      refine ⟨by rw [eq,cast]; exact below, by rw [eq,cast]; exact above, ?_⟩
      have gap : (j:ℝ)+1 ≤ N := by exact_mod_cast (show j+1 ≤ N by omega)
      have gap' : j*ρ+ρ ≤ L := by
        linarith only [hn, mul_le_mul_of_nonneg_right gap hρp.le]
      rw [hc, ← exp_add]
      linarith only [exp_le_exp.mpr gap',nl]
    · have eq : T * exp L = M*(m*d) := by
        unfold T M
        rw [hc,ha]
        field_simp
      have cast : (j:ℝ)+N = b+s := by exact_mod_cast step
      have resize : exp (((b:ℝ)+s)*ρ) = exp (j*ρ) * exp L := by
        rw [← cast, add_mul, hn, exp_add]
      refine ⟨(mul_le_mul_iff_left₀ nl).mp ?_, (mul_le_mul_iff_left₀ nl).mp ?_, ?_⟩
      · rw [eq, ← resize]
        exact below
      · rw [eq,mul_assoc, ← resize]
        exact above
      · have gap : (j:ℝ)+1 ≤ b := by exact_mod_cast (show j+1 ≤ b by omega)
        have gap' : j*ρ+ρ ≤ b*ρ := by
          linarith only [mul_le_mul_of_nonneg_right gap hρp.le]
        rw [hc, ← exp_add]
        exact (div_le_div_of_nonneg_right (exp_le_exp.mpr gap') (by positivity)).trans hm.1
  have big := mesh_exp hρ
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have one : 1 ≤ exp (j*ρ) := by
    have hc : ρ ≤ j*ρ := by nlinarith
    linarith only [big, exp_le_exp.mpr hc]
  refine ⟨size.1, size.2.1, one.trans size.1, ?_⟩
  have cp : 0 < c := lt_of_lt_of_le (by positivity : 0 < exp (j*ρ)*exp ρ/10^6) size.2.2
  apply (mul_le_mul_iff_right₀ cp).mp
  rw [← mul_assoc]
  change T ≤ c*(1/36000)
  linarith only [size.2.1,size.2.2,jl,mul_le_mul_of_nonneg_left big jl.le]

open Opening

/-- The geometric choice of sizes supplies the numerical premises of
the existing finite column-selection lemma. Any closure sandwiched
between the minus and plus columns then has the next admissible size. -/
theorem select_step {Ω I J : Type} [Fintype I] [Fintype J] {B : Finset Ω}
    (μ : Law B) (X Y : J → I → Ω → Prop) (D : Ω → ℝ) {j : ℕ}
    (hρ : 9900 ≤ ρ) (hn : (N:ℝ)*ρ = L) (hsN : s < N)
    (hd : 0 < d) (lo : ρ ≤ (s:ℝ)*ρ - log d) (hi : (s:ℝ)*ρ - log d < 2*ρ)
    (hm : Fits ρ m b) (hj : 0 < j)
    (br : Branch N s b j L m (matrices ρ m d b s) (Fintype.card J) (Fintype.card I))
    (sub : ∀ w ∈ B, ∀ y x, X y x w → Y y x w)
    (lower : ∀ y x, 9/10*(d/exp L) ≤ μ.prob (X y x))
    (upper : ∀ y x, μ.prob (Y y x) ≤ 30*(d/exp L))
    (pairs : ∀ u v : J × I, u ≠ v →
      μ.prob (fun w => Y u.1 u.2 w ∧ Y v.1 v.2 w) ≤ (60*(d/exp L))^2)
    (close : ∀ w ∈ B, columns X w ≤ D w ∧ D w ≤ columns Y w) :
    ∃ w ∈ B, Fits ρ (D w) j := by
  obtain ⟨tl,tu,ht,small⟩ := step_size hρ hn hsN hd lo hi hm hj br
  obtain ⟨w,hw,hl,hu⟩ := select_columns μ X Y rfl ht small sub lower upper pairs
  obtain ⟨l,u⟩ := close w hw
  refine ⟨w,hw,?_,?_⟩
  · linarith only [tl,hl,l,exp_pos (j*ρ)]
  · linarith only [tu,hu,u,exp_pos (j*ρ)]

/-- There are enough distinct choices from the two-column array. -/
theorem matrix_room {t : ℕ} (hρ : 9900 ≤ ρ) (ht : 100000*ρ ≤ (t:ℝ))
    (hd : 0 < d) (lo : ρ ≤ (s:ℝ)*ρ-log d) (hi : (s:ℝ)*ρ-log d < 2*ρ)
    (hm : Fits ρ m b) : matrices ρ m d b s < 2^(t-2) := by
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    have a := add_one_le_exp (-log 2)
    rw [exp_neg, exp_log (by norm_num : (0:ℝ)<2)] at a
    linarith
  have ht' : (2:ℝ) ≤ t := by linarith
  have t2 : 2 ≤ t := by exact_mod_cast ht'
  have e : 3*ρ ≤ ((t-2:ℕ):ℝ)*log 2 := by
    rw [Nat.cast_sub t2]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr ht'), hρ, ht]
  have p := exp_le_exp.mpr e
  rw [show 3*ρ=2*ρ+ρ by ring, exp_add,exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2)] at p
  have one : 1 ≤ exp (2*ρ) := by linarith only [add_one_le_exp (2*ρ),hρ]
  have a : (matrices ρ m d b s : ℝ) ≤ 1+10^6*exp (2*ρ) := (matrix_bounds hρ hd lo hi hm).2.1
  have f := mul_le_mul_of_nonneg_left (mesh_exp hρ) (exp_pos (2*ρ)).le
  apply (Nat.cast_lt (α:=ℝ)).mp
  push_cast
  linarith only [a,f,one,p]

/-- End-to-end arithmetic of the nonsingleton branch. Every step is
strictly on one side of the seam, and the last point works for *every*
size consistent with the uncertainty allowed to the closure operation. -/
theorem discrete_scales (hH : 10000 ≤ H) (hL : 100000*H ≤ L)
    (hd : 1/30 ≤ d) (hu : d < exp (L - 3*H)) :
    let N := ⌈L/H⌉₊
    let ρ := L/(N:ℝ)
    let s := ⌈log d / ρ⌉₊ + 1
    ∃ t < N, (t:ℝ)*H ≤ 2*L ∧ index N s t = N - s ∧
      index N s (t+1) = 0 ∧
      (∀ i < t, 0 < index N s (i+1) ∧ index N s (i+1) < N ∧
        ((index N s i + s < N ∧ index N s (i+1) = index N s i + s) ∨
         (N < index N s i + s ∧ index N s (i+1) + N = index N s i + s))) ∧
      (∀ m : ℝ, Fits ρ m (index N s t) →
        m ≤ exp L / 10 ∧ exp (-4*H) ≤ m*d/exp L ∧ m*d/exp L ≤ 1/10^10) := by
  let N := ⌈L/H⌉₊
  let ρ := L/(N:ℝ)
  let s := ⌈log d / ρ⌉₊ + 1
  obtain ⟨_,hρ,hρH,hn⟩ := mesh hH hL
  obtain ⟨hs,hsN,lo,hi⟩ := stride hH hρ hρH hn hd hu
  obtain ⟨t,ht,hb,he,hsteps⟩ := first_return hs hsN
  refine ⟨t,ht,?_,hb,he,hsteps,?_⟩
  · have tt : (t:ℝ) < N := by exact_mod_cast ht
    have a := mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg (α:=ℝ) N)
    have b := mul_le_mul_of_nonneg_right tt.le (show 0 ≤ H by linarith)
    change (N:ℝ)*ρ=L at hn
    change 99/100*H ≤ ρ at hρ
    change (N:ℝ)*(99/100*H) ≤ N*ρ at a
    linarith only [hn, a, b, hH, hL]
  · intro m hm
    have final : index N s t + s = N := by rw [hb, Nat.sub_add_cancel hsN.le]
    exact terminal hH hρ hρH hn hs final (by linarith only [hd]) lo hi hm.1 hm.2

#print axioms discrete_scales
#print axioms matrix_room
#print axioms select_step

end Babai.Alt.Reading.Grid
end

