import Radius

/-!
# A large orbit from four permutations

The two paths with identical strings can carry an extra mass of at
most 1−p² at the next step. When just the two next letters are equal,
no new endpoint collision is possible. Retaining both savings yields
an orbit larger than 94% of the available labels from just four
permutations, provided the moved fraction is at least 0.99.
-/

noncomputable section
open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {L K : ℕ} {l l' : List (Fin (a+a))} {B D : Finset (Tape n (a+a))}
  {ν : Law B} {μ : Law D} {Y Z : Tape n (a+a)} {X : Tuples n 1}

variable {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'} {δ : ℝ}
  {Good : Tape n (a+a) → Prop} {A : ℝ}

variable {ha : 0 < a} {g₁ g₂ : List (Fin (a+a)) × List (Fin (a+a)) → ℝ}

lemma Model.joint_fine (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : 2*(j+1)+4 ≤ m) (ha : 0 < a) (hp : 99/100 ≤ p) :
    joint ν ha X (j+1) ≤ p^2*joint ν ha X j + 2*e + 1/50*((a:ℝ)^(j+1))⁻¹ := by
  let g₁ := fun q : List (Fin (a+a)) × List (Fin (a+a)) => p^2*ν.prob (Together X q.1 q.2)+2*e
  let w := fun q : List (Fin (a+a)) × List (Fin (a+a)) => 1/50*bit (q.1 = q.2)
  have d : (pairs ha (j+1)).mean w ≤ 1/50*((a:ℝ)^(j+1))⁻¹ := by
    unfold w
    rw [Law.scale]
    exact mul_le_mul_of_nonneg_left (same_string ha _).le (by norm_num)
  refine (add_letters_le (g₁:=g₁) (g₂:=fun _ => 0) ha j
    (fun z => ν.prob (Together X z.1 z.2)) w ?_ d).trans_eq ?_
  · intro l a₁ r a₂ i c
    simp only [g₁,w,mul_zero,add_zero]
    by_cases q : tag j i::l = tag j c::r
    · rw [bit_yes q]
      have low : 49/50 ≤ p^2 := by nlinarith only [hp]
      have hi := ν.prob_le_one (Together X l r)
      have z : ν.prob (Together X (tag j i::l) (tag j c::r)) ≤ ν.prob (Together X l r) :=
        ν.prob_mono fun _ _ v => ⟨(show _ ∧ _ from v.1).1,(show _ ∧ _ from v.2).1⟩
      linarith only [u.pos,hi,z,mul_le_mul_of_nonneg_right low (ν.prob_nonneg (Together X l r))]
    rw [bit_no q,mul_zero,add_zero]
    refine le_trans ?_ (h.tagged u hx len a₁ a₂ i c q)
    exact ν.prob_mono fun _ _ v =>
      ⟨⟨(show _ ∧ _ from v.1).1,v.2⟩,move_of_clean v.1⟩
  simp only [g₁,joint,Law.mean_add,Law.scale,Law.const,mul_zero,add_zero]

lemma Model.second_fine (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : 2*(j+1)+4 ≤ m) (ha : 0 < a) :
    second ν ha X (j+1) ≤ (1-(a:ℝ)⁻¹)*single N e * (p^2*joint ν ha X j + 2*e) +
      (a:ℝ)⁻¹ * second ν ha X j := by
  let g₁ := fun q : List (Fin (a+a)) × List (Fin (a+a)) =>
    single N e * (p^2*ν.prob (Together X q.1 q.2)+2*e)
  let g₂ := fun q : List (Fin (a+a)) × List (Fin (a+a)) => ν.prob (Meet X q.1 q.2) - g₁ q
  refine (add_letters_le (g₁:=g₁) (g₂:=g₂) ha j (fun z => ν.prob (Meet X z.1 z.2))
    (fun _ => 0) ?_ ((Law.const _ _).le)).trans_eq ?_
  · intro l a₁ r a₂ i c
    simp only [g₂,add_zero]
    by_cases q : i = c
    · subst c
      rw [bit_yes rfl,one_mul,add_sub_cancel]
      exact ν.prob_mono fun _ _ a => a.reduce
    rw [bit_no q,zero_mul,add_zero]
    have z : fits m 1 l (tag j c::r) := by
      rw [fits,List.length_cons,length_eq a₁,length_eq a₂];omega
    have ne := (tag j).injective.ne q
    exact (h.final_move u hx z ne).trans (mul_le_mul_of_nonneg_left
      (h.tagged u hx len a₁ a₂ i c (fun eq => ne (List.cons.inj eq).1)) (u.prob h.pos))
  simp only [g₂,g₁,joint,second,Law.mean_add,Law.mean_sub,Law.scale,Law.const,add_zero]
  ring

end Babai.Alt.Paths
end

noncomputable section -- Babai.PathLightBudget
/-! Solving the path recurrences. The negative geometric correction
pays for equal strings without a loss proportional to path length. -/

open Real
namespace Babai.Alt.Paths
variable {j a L : ℕ} {p e N δ s : ℝ} {B C : ℕ → ℝ}

structure LightBudget (a L : ℕ) (p e N δ : ℝ) : Prop where
  bank : (a:ℝ) = 2
  lo : 99/100 ≤ p
  hi : p ≤ 1
  size : 1 ≤ N
  pos : 0 < e
  tiny : 10^5 * ((L:ℝ)+1) * e ≤ (p^2)^L
  strings : N*((a:ℝ)^L)⁻¹ ≤ (p^2)^L/10^5
  transfer : N*δ ≤ (p^2)^L/10^5

namespace LightBudget
variable (h : LightBudget a L p e N δ)
include h

lemma pp : 0 ≤ p := by linarith only [h.lo]

lemma sq_le : p^2 ≤ 1 := pow_le_one₀ h.pp h.hi

lemma letter : 49/25*(a:ℝ)⁻¹ ≤ p^2 := by
  have t : 0 < (a:ℝ) := by linarith only [h.bank]
  have r : 49/50 ≤ p^2 := by nlinarith only [h.lo]
  rw [← div_eq_mul_inv,div_le_iff₀ t]
  linarith only [mul_le_mul_of_nonneg_right r t.le,h.bank]

lemma clean_mass (b : B 0 ≤ 1)
    (step : ∀ i < L, B (i+1) ≤ p^2*B i + 2*e + 1/50*((a:ℝ)^(i+1))⁻¹) (l : j ≤ L) :
    B j ≤ 1021/1000*(p^2)^j - ((a:ℝ)^j)⁻¹*21/1000 + 2*j*e := by
  induction j with
  | zero => norm_num;linarith only [b]
  | succ j ih =>
    have u := mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg p)
    have v := mul_le_mul_of_nonneg_left h.letter (show 0 ≤ ((a:ℝ)^j)⁻¹ by positivity)
    have w := mul_le_mul_of_nonneg_right h.sq_le
      (show 0 ≤ 2*(j:ℝ)*e by have := h.pos;positivity)
    apply le_trans (step j l)
    rw [pow_succ (a:ℝ),mul_inv,pow_succ' (p^2),Nat.cast_succ]
    linarith only [u,v,w,show 0 ≤ ((a:ℝ)^j)⁻¹*(a:ℝ)⁻¹ by positivity]

lemma before (b : B 0 ≤ 1)
    (step : ∀ i < L, B (i+1) ≤ p^2*B i + 2*e + 1/50*((a:ℝ)^(i+1))⁻¹) (l : j < L) :
    p^2*B j + 2*e ≤ 1022/1000*(p^2)^(j+1) := by
  have u := mul_le_mul_of_nonneg_left (h.clean_mass b step l.le) (sq_nonneg p)
  have v := mul_le_mul_of_nonneg_right h.sq_le
    (show 0 ≤ 2*(j:ℝ)*e by have := h.pos;positivity)
  have w := mul_le_mul_of_nonneg_right
    (show (j:ℝ) ≤ L by exact_mod_cast l.le) h.pos.le
  have z := h.tiny.trans (pow_le_pow_of_le_one (sq_nonneg p) h.sq_le l)
  rw [pow_succ' (p^2)] at z ⊢
  linarith only [u,v,w,z,h.pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) h.pos.le,
    show 0 ≤ p^2*((a:ℝ)^j)⁻¹ by positivity]

lemma collisions (b : B 0 ≤ 1) (c : C 0 ≤ 1) (sp : 0 ≤ s)
    (step : ∀ i < L, B (i+1) ≤ p^2*B i + 2*e + 1/50*((a:ℝ)^(i+1))⁻¹)
    (next : ∀ i < L, C (i+1) ≤ (1-(a:ℝ)⁻¹)*s*(p^2*B i+2*e) + (a:ℝ)⁻¹*C i)
    (l : j ≤ L) :
    C j ≤ 105/100*s*(p^2)^j + ((a:ℝ)^j)⁻¹ := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,inv_one]
    exact c.trans (le_add_of_nonneg_left (by positivity))
  | succ j ih =>
    have u := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ (a:ℝ)⁻¹ by positivity)
    have v := mul_le_mul_of_nonneg_left (h.before b step l) sp
    have w := mul_le_mul_of_nonneg_right h.letter (show 0 ≤ s*(p^2)^j by positivity)
    have r : 0 ≤ s*(p^2)^j*(a:ℝ)⁻¹ := by positivity
    apply le_trans (next j l)
    rw [pow_succ (a:ℝ),mul_inv,pow_succ' (p^2)]
    rw [pow_succ' (p^2)] at v
    have y : (a:ℝ)⁻¹ = 1/2 := by rw [h.bank];norm_num
    rw [y] at u w r ⊢
    linarith only [u,v,w,r]

end LightBudget
end Babai.Alt.Paths
end

noncomputable section -- Babai.PathMargin
/-! Converting the mass and collision estimates into a strict margin. -/

open Real
namespace Babai.Alt.Paths
variable {j a L : ℕ} {p e N δ s : ℝ} {B C : ℕ → ℝ}

namespace LightBudget
variable (h : LightBudget a L p e N δ)
include h

lemma low_error : e ≤ 1/10^5 := by
  have d := h.tiny.trans (pow_le_one₀ (sq_nonneg _) h.sq_le)
  linarith only [d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) h.pos.le]

lemma ordered : 0 ≤ p-e := by linarith only [h.lo,h.low_error]

lemma first_est (j : ℕ) : p^j-j*e ≤ (p-e)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have a := mul_le_mul_of_nonneg_right ih h.ordered
    have b := mul_le_mul_of_nonneg_right (pow_le_one₀ h.pp h.hi (n:=j)) h.pos.le
    have c := mul_le_mul_of_nonneg_left (show p-e ≤ 1 by linarith only [h.pos,h.hi])
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h.pos.le)
    linarith only [a,b,c]

lemma first_ok : 999/1000*p^L ≤ (p-e)^L - δ := by
  have d : δ ≤ (p^2)^L/10^5 := by
    rcases le_total δ 0 with a|a
    · exact a.trans (by positivity)
    exact le_trans (le_mul_of_one_le_left a h.size) h.transfer
  have t := h.tiny.trans (pow_le_pow_left₀ (sq_nonneg _) (show p^2 ≤ p by
    rw [sq];exact mul_le_of_le_one_right h.pp h.hi) L)
  have u := pow_le_pow_left₀ (sq_nonneg _) (show p^2 ≤ p by
    rw [sq];exact mul_le_of_le_one_right h.pp h.hi) L
  linarith only [d,u,t,h.first_est L,h.pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) h.pos.le]

lemma margin {v : ℝ}
    (hv : v ≤ 105/100*((1+e)/N)*(p^2)^L + ((a:ℝ)^L)⁻¹ + δ) :
    94/100*N*v < (999/1000*p^L)^2 := by
  have np : 0 < N := by linarith only [h.size]
  have a := mul_le_mul_of_nonneg_left hv np.le
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,mul_comm N (105/100),
    mul_assoc _ N _,mul_div_cancel₀ _ np.ne'] at a
  have d : 0 < (p^2)^L := by
    have : 0 < p := by linarith only [h.lo]
    positivity
  rw [mul_pow,←pow_mul,Nat.mul_comm L 2,pow_mul]
  linarith only [h.strings,h.transfer,a,d,mul_le_mul_of_nonneg_right h.low_error d.le]

end LightBudget
end Babai.Alt.Paths
end

noncomputable section -- Babai.Banks
/-! Dimensions and error budget for paths on one label. -/

open Real Finset
namespace Babai.Alt.Joint
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}

def bank : ℕ := 2
def depth (n : ℕ) : ℕ := ⌈3*log (n:ℝ)⌉₊

lemma bank_real : (bank:ℝ) = 2 := by norm_num [bank]

lemma depth_le (h : 10000 ≤ log (n:ℝ)) : (depth n:ℝ) ≤ 4*log (n:ℝ) := by
  linarith only [h,show (depth n:ℝ) < 3*log (n:ℝ)+1 from
    Nat.ceil_lt_add_one (by linarith only [h])]


lemma bank_words (h : 1000*log q = log (n:ℝ)) (hq : 0 < q) :
    q^1780 ≤ (bank:ℝ)^depth n := by
  have hq' : 3/5 ≤ log (2:ℝ) := by
    have w := Real.log_le_log (by positivity) (show (11/10:ℝ)^7 ≤ 2 by norm_num)
    rw [Real.log_pow] at w
    push_cast at w
    have b := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 11/10)
    norm_num at b
    linarith only [w,b]
  rw [bank_real,←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  push_cast
  have l : 3*log (n:ℝ) ≤ (depth n:ℝ) := Nat.le_ceil _
  linarith only [l,h,Nat.cast_nonneg (α:=ℝ) (depth n),
    mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α:=ℝ) (depth n))]

lemma depth_lower (h : 10000 ≤ log (n:ℝ)) (root : log (n:ℝ) = 1000*log q)
    (hq : 0 < q) (lo : 99/100 ≤ p) :
    (q^760)⁻¹ ≤ (p^2)^depth n := by
  have low : 19/20 ≤ p := by linarith only [lo]
  have d : (depth n:ℝ) < 3*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by linarith)
  have c : log (20/19:ℝ) ≤ 1/16 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20/19)]
  have w : ((20/19:ℝ)^2)^depth n ≤ q^760 := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith only [h,d,root,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (depth n))]
  apply (inv_anti₀ (by positivity) w).trans
  rw [←inv_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num; nlinarith only [low]) _

lemma bank_le (h : 10000 ≤ n) : ((bank+bank:ℕ):ℝ) ≤ n := by
  exact_mod_cast (by unfold bank; omega : bank + bank ≤ n)

end Babai.Alt.Joint
end

noncomputable section -- Babai.OneReach
/-! Passing the improved two-path estimate to a large orbit. -/

open Real Finset
namespace Babai.Alt.Paths
open Classical Nest
variable {n b d m j k u a : ℕ} {P Q U W : Finset (Fin n)} {x y z : Fin n}
  {i c : Fin b} {v w : Sym n} {g : A n} {p e r s M N : ℝ}

variable {L K : ℕ} {l l' : List (Fin (a+a))} {B D : Finset (Tape n (a+a))}
  {ν : Law B} {μ : Law D} {Y Z : Tape n (a+a)} {X : Tuples n 1}

variable {T T' : Type*} {F : Finset T} {F' : Finset T'}
  {V : T → Sym n} {V' : T' → Sym n} {κ : Law F} {κ' : Law F'} {δ : ℝ}
  {Good : Tape n (a+a) → Prop} {A : ℝ}

variable {ha : 0 < a} {g₁ g₂ : List (Fin (a+a)) × List (Fin (a+a)) → ℝ}

lemma Model.second_light (h : Model ν P N p) (u : Room m N e)
    (hx : Disjoint (labels X) P) (len : 2*L+4 ≤ m)
    (r : LightBudget a L p e N δ) (ha : 0 < a) :
    second ν ha X L ≤ 105/100*single N e*(p^2)^L + ((a:ℝ)^L)⁻¹ := by
  refine r.collisions (B:=joint ν ha X) (C:=second ν ha X) ?_ ?_ (u.prob h.pos)
    (fun i hi => h.joint_fine u hx (by omega) ha r.lo)
    (fun i hi => h.second_fine u hx (by omega) ha) le_rfl
  · exact Law.cap _ _ _ fun _ _ => ν.prob_le_one _
  exact Law.cap _ _ _ fun _ _ => ν.prob_le_one _

theorem light_reach (h : Model (tapes κ' V' (a+a)) P N p) (u : Room m N e)
    (t : Transfer κ V κ' V' k (a+a) δ) (r : LightBudget a L p e N δ)
    (ha : 0 < a) (hn : 1 ≤ n) (hx : Disjoint (labels X) P)
    (len : 2*L+4 ≤ m) (hk : L+L ≤ k) :
    ∃ w ∈ pool F (a+a), 94/100*N < ((endpoints X L (produce V w)).card:ℝ) := by
  obtain ⟨f,c⟩ := t.scores hn ha X (by omega : (L+L)*1 ≤ k)
  have d := (sub_le_sub_right (h.first_ge u hx (show L ≤ m by omega) r.ordered ha) δ).trans f
  have b := r.margin (c.trans (add_le_add_left (h.second_light u hx len r ha) _))
  have pp := h.nonneg
  have np := h.pos
  obtain ⟨_,hy,_,he⟩ := many_endpoints
    (Good:=fun _ => True) (by positivity) (M:=94/100*N) (by positivity)
    (r.first_ok.trans d) (by rwa [Law.zero_prob _ (fun _ _ g => g trivial),add_zero])
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hy
  exact ⟨w,hw,he⟩

end Babai.Alt.Paths
end

noncomputable section -- Babai.ChooseBank
/-! Instantiating the path bounds in the terminal range. -/

open Real Finset
namespace Babai.Alt.Joint
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Blocks Paths

lemma low_depth (h : Size n q) : (depth n:ℝ) ≤ q := by
  refine (depth_le h.large.L).trans (le_trans ?_ h.levels)
  apply le_trans _ (Nat.le_ceil (log (n:ℝ)^4))
  have z := le_self_pow₀ (by linarith [h.large.L] : 1 ≤ log (n:ℝ))
    (by decide : 3 ≠ (0:ℕ))
  linarith only [mul_le_mul_of_nonneg_right z h.large.plus.le,
    mul_le_mul_of_nonneg_right h.large.L h.large.plus.le,h.large.plus]

lemma bank_room (h : Size n q) (size : (n:ℝ) ≤ 5*N) :
    Room (2*depth n+4) N (q^900)⁻¹ := by
  have v := h.pos
  refine ⟨by positivity,h.small _,?_⟩
  push_cast
  have qn := mul_le_mul_of_nonneg_left size (show 0 ≤ (q^900)⁻¹ by positivity)
  have eq : (q^900)⁻¹*(n:ℝ) = q^100 := by rw [←h.total];field_simp
  linarith only [qn,eq,low_depth h,h.step (by decide : 1 < 100),h.big]

lemma bank_budget (h : Size n q) (size : (n:ℝ) ≤ 5*N) (le : N ≤ n)
    (lo : 99/100 ≤ p) (hi : p ≤ 1) :
    Paths.LightBudget bank (depth n) p (q^900)⁻¹ N ((n:ℝ)^4)⁻¹ := by
  have e := depth_lower h.large.L h.root h.pos lo
  have v := h.pos
  have w : N*(q^1780)⁻¹ ≤ (p^2)^depth n/10^5 := by
    apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (q^1780)⁻¹)).trans
    apply le_trans _ (div_le_div_of_nonneg_right e (by norm_num : (0:ℝ) ≤ 10^5))
    rw [←h.total]
    field_simp
    linarith only [h.sliver (by decide : 0 < 20)]
  have s : 1 ≤ N := by linarith [h.card]
  refine ⟨by rw [bank_real],lo,hi,s,by positivity,le_trans ?_ e,?_,?_⟩
  · field_simp
    linarith only [low_depth h,h.big,h.step (by decide : 1 < 140)]
  · exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (bank_words h.root.symm h.pos)) (zero_le_one.trans s)).trans w
  have g : q^1780 ≤ (n:ℝ)^4 := by
    rw [←h.total,←pow_mul]
    exact pow_le_pow_right₀ (by linarith only [h.big]) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) g)
    (zero_le_one.trans s)).trans w

end Babai.Alt.Joint
end

