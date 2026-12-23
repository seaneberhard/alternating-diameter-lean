import Reduction.Laws

noncomputable section -- Babai.Triple
/-! Pair and triple events. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

def pair (x y : Fin n) (hxy : x ≠ y) : Tuples n 2 :=
  ⟨![x,y],by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm]⟩

def triple (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Tuples n 3 :=
  ⟨![x,y,z],by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm,hxz,hxz.symm,hyz,hyz.symm]⟩

lemma pair_eq {a b : Fin n} {h : x ≠ y} {h' : a ≠ b} :
    u • pair x y h = pair a b h' ↔ u.val x = a ∧ u.val y = b := by
  constructor
  · intro he
    exact ⟨congrArg (fun p : Tuples n 2 => p 0) he,congrArg (fun p : Tuples n 2 => p 1) he⟩
  intro he
  apply Function.Embedding.ext
  intro i
  fin_cases i
  · exact he.1
  · exact he.2

lemma triple_eq {a b c : Fin n} {h : x ≠ y} {i : x ≠ z} {j : y ≠ z}
    {h' : a ≠ b} {i' : a ≠ c} {j' : b ≠ c} :
    u • triple x y z h i j = triple a b c h' i' j' ↔
      u.val x = a ∧ u.val y = b ∧ u.val z = c := by
  constructor
  · intro he
    exact ⟨congrArg (fun p : Tuples n 3 => p 0) he,congrArg (fun p : Tuples n 3 => p 1) he,
      congrArg (fun p : Tuples n 3 => p 2) he⟩
  intro he
  apply Function.Embedding.ext
  intro t
  fin_cases t
  · exact he.1
  · exact he.2.1
  · exact he.2.2

theorem map_triple (hS : Subgroup.closure (S : Set (A n)) = ⊤) (hn : 5 ≤ n)
    {a b c : Fin n} (h : x ≠ y) (i : x ≠ z) (j : y ≠ z)
    (h' : a ≠ b) (i' : a ≠ c) (j' : b ≠ c) :
    ∃ u ∈ ball S ((n:ℝ)^3), u.val x = a ∧ u.val y = b ∧ u.val z = c := by
  have htr := transitive (n:=n) (k:=3) hn
  obtain ⟨g,hg⟩ := @MulAction.exists_smul_eq (A n) (Tuples n 3) _ htr
    (triple x y z h i j) (triple a b c h' i' j')
  obtain ⟨u,hu,he⟩ := fixed_transport hS 3 (triple x y z h i j) g
  exact ⟨u,hu,triple_eq.mp (he.trans hg)⟩

end Babai.Alt
end

noncomputable section -- Babai.Events
/-! A common level-three law controls all prescribed pairs and triples. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {B : Finset (A n)} {μ : Law B} {ε : ℝ}

/-- Marginalisation preserves the actual error parameter and the law itself. -/
lemma marginal (h : μ.Mixes (Tuples n k) ε) (hk : k+2 ≤ n) (hj : j ≤ k) :
    μ.Mixes (Tuples n j) ε := by
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb (by omega)⟩
  have htr := transitive (n:=n) (k:=j) (by omega)
  let p := MulActionHom.embMap (A n) (Fin n) (Fin.castLEEmb hj)
  exact @Law.Mixes.quotient (A n) (Tuples n j) (Tuples n k)
    _ _ _ _ _ _ _ _ _ _ htr h p p.map_smul

def event₂ (x y a b : Fin n) (u : A n) : ℝ :=
  if u.val x = a ∧ u.val y = b then 1 else 0

def event₃ (x y z a b c : Fin n) (u : A n) : ℝ :=
  if u.val x = a ∧ u.val y = b ∧ u.val z = c then 1 else 0

lemma pair_lower (h : μ.Mixes (Tuples n 2) ε) {a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b) :
    (1-ε) * (n.descFactorial 2 : ℝ)⁻¹ ≤ μ.mean (event₂ x y a b) := by
  have ht := (abs_le.mp (Law.mixes_iff.mp h (pair x y hxy) (pair a b hab))).1
  have he : (fun u : A n => if u • pair x y hxy = pair a b hab then (1:ℝ) else 0) =
      event₂ x y a b := by
    ext u
    simp only [pair_eq,event₂]
  erw [he,tuple_card] at ht
  linarith only [ht]

lemma triple_upper (h : μ.Mixes (Tuples n 3) ε) {a b c : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    μ.mean (event₃ x y z a b c) ≤ (1+ε) * (n.descFactorial 3 : ℝ)⁻¹ := by
  have ht := (abs_le.mp (Law.mixes_iff.mp h (triple x y z hxy hxz hyz)
    (triple a b c hab hac hbc))).2
  have he : (fun u : A n => if u • triple x y z hxy hxz hyz = triple a b c hab hac hbc
      then (1:ℝ) else 0) = event₃ x y z a b c := by
    ext u
    simp only [triple_eq,event₃]
  erw [he,tuple_card] at ht
  linarith only [ht]

lemma precision_small (hn : 100 ≤ n) (hk : 1 ≤ k) : precision n k ≤ 1/100 := by
  have h : (100:ℝ) ≤ n := by exact_mod_cast hn
  rw [precision,one_div]
  exact inv_anti₀ (by norm_num) (h.trans (le_self_pow₀ (by linarith) (by omega)))

/-- Numerical margin for the conditioned support count. -/
lemma count_margin {N m P : ℝ} (hn : 10000 ≤ N) (hm : 4 ≤ m) (hs : 4*m ≤ N) (hp : 0 < P) :
    m * (m * ((1+1/100) * ((N-2)*P)⁻¹)) <
      (3/10*m-1) * ((1-1/100) * P⁻¹) := by
  have haux : 101*m^2 < (3/10*m-1) * (99*(N-2)) := by
    by_cases ht : 25 ≤ m
    · have ha : 26/100*m ≤ 3/10*m-1 := by linarith
      have hb : 395*m ≤ 99*(N-2) := by linarith
      nlinarith only [mul_le_mul ha hb (by linarith) (by linarith),sq_pos_of_pos (by linarith : 0 < m)]
    · have ha : 1/20*m ≤ 3/10*m-1 := by linarith
      have hb : 3000*m ≤ 99*(N-2) := by linarith
      nlinarith only [mul_le_mul ha hb (by linarith) (by linarith),sq_pos_of_pos (by linarith : 0 < m)]
  have h' : 0 < N-2 := by linarith
  field_simp
  linarith only [haux]

end Babai.Alt
end

noncomputable section -- Babai.Probability
/-! Event calculus for the finitely supported laws used in the diameter argument. -/

open Real
namespace Babai
universe u v w
variable {G : Type u} {H : Type v} {I : Type w}
  {B : Finset G} {C : Finset H} {r s : ℝ}

open Classical in
def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma bit_yes {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
@[simp] lemma bit_no {P : Prop} (h : ¬P) : bit P = 0 := by simp [bit,h]
lemma bit_pos (P : Prop) : 0 ≤ bit P := by unfold bit;split <;> norm_num
lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit;split <;> norm_num
lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bit_yes hp,bit_yes (h hp)]
  rw [bit_no hp];exact bit_pos _

lemma bit_sum (D : Finset I) (P : I → Prop) [DecidablePred P] :
    ∑ i ∈ D, bit (P i) = ((D.filter P).card:ℝ) := by
  simp only [bit,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

namespace Law
variable (μ : Law B) (ν : Law C) {P Q : G → Prop} {f g : G → ℝ}

def prob (P : G → Prop) := μ.mean fun x => bit (P x)

lemma mean_add (f g : G → ℝ) :
    μ.mean (fun x => f x + g x) = μ.mean f + μ.mean g :=
  map_add μ.mean f g

lemma mean_sub (f g : G → ℝ) :
    μ.mean (fun x => f x - g x) = μ.mean f - μ.mean g :=
  map_sub μ.mean f g

lemma scale (a : ℝ) (f : G → ℝ) :
    μ.mean (fun x => a * f x) = a * μ.mean f :=
  map_smul μ.mean a f

lemma linear_sum (D : Finset I) (f : I → G → ℝ) :
    μ.mean (fun x => ∑ i ∈ D, f i x) = ∑ i ∈ D, μ.mean (f i) := by
  rw [← map_sum]
  congr 1
  ext x
  simp only [Finset.sum_apply]

lemma mean_count (D : Finset I) (P : I → G → Prop) [∀ x, DecidablePred fun i => P i x] :
    μ.mean (fun x => ((D.filter fun i => P i x).card:ℝ)) = ∑ i ∈ D, μ.prob (P i) := by
  simpa only [prob,bit_sum] using μ.linear_sum D (fun i x => bit (P i x))

lemma prob_nonneg (P : G → Prop) : 0 ≤ μ.prob P :=
  μ.lower _ 0 (fun _ _ => bit_pos _)

lemma prob_le_one (P : G → Prop) : μ.prob P ≤ 1 :=
  μ.cap _ 1 (fun _ _ => bit_le _)

lemma prob_mono (h : ∀ x ∈ B, P x → Q x) : μ.prob P ≤ μ.prob Q :=
  μ.mono fun x hx => bit_mono (h x hx)

lemma prob_congr (h : ∀ x ∈ B, P x ↔ Q x) : μ.prob P = μ.prob Q :=
  μ.congr fun x hx => congrArg bit (propext (h x hx))

lemma complement (P : G → Prop) : μ.prob (fun x => ¬P x) = 1 - μ.prob P := by
  have e : (fun x => bit (¬P x)) = fun x => 1 - bit (P x) := by
    ext x;by_cases h : P x <;> simp [h]
  rw [prob,e,mean_sub,const,prob]

lemma split_le {T : G → Prop} (h : ∀ x ∈ B, T x → P x ∨ Q x) :
    μ.prob T ≤ μ.prob P + μ.prob Q := by
  rw [prob,prob,prob,← mean_add]
  apply μ.mono
  intro x hx
  by_cases ht : T x
  · rw [bit_yes ht]
    rcases h x hx ht with hp|hq
    · rw [bit_yes hp];exact le_add_of_nonneg_right (bit_pos _)
    rw [bit_yes hq];exact le_add_of_nonneg_left (bit_pos _)
  rw [bit_no ht];exact add_nonneg (bit_pos _) (bit_pos _)

lemma union (D : Finset I) (Q : I → G → Prop)
    (h : ∀ x ∈ B, P x → ∃ i ∈ D, Q i x) :
    μ.prob P ≤ ∑ i ∈ D, μ.prob (Q i) := by
  unfold prob
  rw [← μ.linear_sum D (fun i x => bit (Q i x))]
  apply μ.mono
  intro x hx
  by_cases hp : P x
  · obtain ⟨i,hi,he⟩ := h x hx hp
    exact (bit_mono (fun _ => he)).trans
      (Finset.single_le_sum (f:=fun j => bit (Q j x)) (fun _ _ => bit_pos _) hi)
  rw [bit_no hp]
  exact Finset.sum_nonneg (fun _ _ => bit_pos _)

lemma union_bound (D : Finset I) (Q : I → G → Prop)
    (h : ∀ x ∈ B, P x → ∃ i ∈ D, Q i x) (hb : ∀ i ∈ D, μ.prob (Q i) ≤ r) :
    μ.prob P ≤ D.card*r := by
  apply (μ.union D Q h).trans
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul D (fun i => μ.prob (Q i)) r hb

lemma markov (hf : ∀ x ∈ B, 0 ≤ f x) (h : ∀ x ∈ B, P x → r ≤ f x) :
    r * μ.prob P ≤ μ.mean f := by
  rw [prob,← scale]
  apply μ.mono
  intro x hx
  by_cases hp : P x
  · rw [bit_yes hp,mul_one];exact h x hx hp
  rw [bit_no hp,mul_zero];exact hf _ hx

lemma swap (f : G → H → ℝ) :
    μ.mean (fun x => ν.mean (f x)) = ν.mean (fun y => μ.mean (fun x => f x y)) := by
  rw [μ.weighted,ν.weighted]
  simp_rw [μ.weighted,ν.weighted,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _))

def independent : Law (B ×ˢ C) where
  mean :=
    { toFun := fun f => μ.mean (fun x => ν.mean (fun y => f (x,y)))
      map_add' := by
        intro f g
        simp only [Pi.add_apply,mean_add]
      map_smul' := by
        intro a f
        simp only [Pi.smul_apply,smul_eq_mul,scale,RingHom.id_apply] }
  cap f c h := μ.cap _ _ (fun x hx => ν.cap _ _ (fun y hy => h _ (Finset.mem_product.mpr ⟨hx,hy⟩)))

lemma independent_prob (P : G × H → Prop) :
    (μ.independent ν).prob P = μ.mean (fun x => ν.prob fun y => P (x,y)) := rfl

lemma independent_swap (P : G × H → Prop) :
    (μ.independent ν).prob P = (ν.independent μ).prob (fun x => P x.swap) :=
  μ.swap ν (fun x y => bit (P (x,y)))

lemma conditional {T : G × H → Prop}
    (hs : 0 ≤ s) (hP : μ.prob P ≤ r)
    (hT : ∀ x ∈ B, ¬ P x → ν.prob (fun y => T (x,y)) ≤ s) :
    (μ.independent ν).prob T ≤ r + s := by
  rw [independent_prob]
  refine le_trans ?_ (add_le_add_left hP s)
  rw [prob,← μ.const s,← mean_add]
  apply μ.mono
  intro x hx
  by_cases hp : P x
  · rw [bit_yes hp];exact (ν.prob_le_one _).trans (le_add_of_nonneg_right hs)
  rw [bit_no hp,zero_add];exact hT x hx hp

end Law
end Babai
end

noncomputable section -- Babai.Query
/-! Comparison with all permutations, for arbitrary real-valued functions
of a prescribed set of forward images. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n k d a b : ℕ} {B : Finset (A n)} {μ : Law B}
  {U V : Finset (Fin n)} {ε L t x : ℝ}

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)
abbrev randomPerm (n : ℕ) := Law.uniform (univ_nonempty (α:=Sym n))

def Queries (U : Finset (Fin n)) (f : Sym n → ℝ) :=
  ∀ v w, (∀ i ∈ U, v i = w i) → f v = f w

lemma randomPerm_mean (n : ℕ) (f : Sym n → ℝ) :
    (randomPerm n).mean f = unif f := by
  change ((univ : Finset (Sym n)).card:ℝ)⁻¹ * ∑ x, f x = _
  rw [card_univ];rfl

lemma query_diff {f : Sym n → ℝ} (h : μ.Mixes (Tuples n k) ε)
    (hk : k+2 ≤ n) (hu : U.card ≤ k) (hf : Queries U f) (pos : ∀ v, 0 ≤ f v) :
    |μ.mean (fun v => f v.val) - (randomPerm n).mean f| ≤ ε * (randomPerm n).mean f := by
  let e := U.equivFin.symm
  let P : Tuples n U.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hA := transitive (n:=n) (k:=U.card) (by omega)
  have hG : MulAction.IsPretransitive (Sym n) (Tuples n U.card) := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (A n) x y
    exact ⟨g.val,hg⟩
  choose w hw using (fun y : Tuples n U.card => MulAction.exists_smul_eq (Sym n) P y)
  let F (y : Tuples n U.card) := f (w y)
  have q (v : Sym n) : f v = F (v • P) := by
    apply hf
    intro i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have a : P j = i := congrArg Subtype.val hj
    rw [← a]
    exact DFunLike.congr_fun (hw (v • P)).symm j
  have a : f = fun v => F (v • P) := funext q
  rw [randomPerm_mean,a,unif_orbit]
  exact (marginal h hk hu) F (fun _ => pos _) P

lemma query_error {f : Sym n → ℝ} (h : μ.Mixes (Tuples n k) ε)
    (hk : k+2 ≤ n) (hu : U.card ≤ k) (hf : Queries U f) (he : 0 ≤ ε)
    (size : ∀ v, |f v| ≤ L) :
    |μ.mean (fun v => f v.val) - (randomPerm n).mean f| ≤ ε * (2*L) := by
  have e := query_diff (f:=fun v => f v+L) h hk hu
    (fun v w he => congrArg (·+L) (hf v w he)) (fun v => by linarith [(abs_le.mp (size v)).1])
  have c := (randomPerm n).cap f L (fun v _ => (abs_le.mp (size v)).2)
  rw [μ.mean_add,(randomPerm n).mean_add,μ.const,(randomPerm n).const,add_sub_add_right_eq_sub] at e
  exact e.trans (mul_le_mul_of_nonneg_left (by linarith) he)

end Babai.Alt
end

noncomputable section -- Babai.Information
/-! Finite observations of a finitely supported law. Zero-weight sample
points may be retained in the ambient support. Logs are natural. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
open Classical
variable {I J : Type*} (μ : Law B)

def mass (f : G → X) (a : X) := μ.prob (fun x => f x = a)

def info (f : G → X) := μ.mean fun x => -log (μ.mass f (f x))

lemma mass_nn (f : G → X) (a : X) : 0 ≤ μ.mass f a := μ.prob_nonneg _
lemma mass_le (f : G → X) (a : X) : μ.mass f a ≤ 1 := μ.prob_le_one _

lemma mass_point (f : G → X) (x : G) : μ.weight x ≤ μ.mass f (f x) := by
  change μ.prob (fun y => y = x) ≤ _
  exact μ.prob_mono (fun _ _ h => congrArg f h)

lemma mono_pos {f g : G → ℝ}
    (h : ∀ x ∈ B, 0 < μ.weight x → f x ≤ g x) : μ.mean f ≤ μ.mean g := by
  rw [μ.weighted,μ.weighted]
  refine sum_le_sum fun x hx => ?_
  rcases (μ.weight_nonneg x).eq_or_lt with z|p
  · rw [← z,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hx p) p.le

lemma congr_pos {f g : G → ℝ}
    (h : ∀ x ∈ B, 0 < μ.weight x → f x = g x) : μ.mean f = μ.mean g :=
  le_antisymm (μ.mono_pos fun x hx p => (h x hx p).le)
    (μ.mono_pos fun x hx p => (h x hx p).ge)

lemma push_sum (f : G → X) {D : Finset X} (hd : ∀ x ∈ B, f x ∈ D) (w : X → ℝ) :
    ∑ a ∈ D, μ.mass f a * w a = μ.mean (fun x => w (f x)) := by
  let g (a : X) (x : G) := w a * bit (f x = a)
  have h (a : X) : μ.mass f a * w a = μ.mean (g a) := by
    rw [mul_comm]
    exact (μ.scale _ _).symm
  simp_rw [h]
  rw [← μ.linear_sum]
  exact μ.congr (fun x hx => by simp [g,bit,mul_ite,hd x hx])

lemma mass_sum (f : G → X) {D : Finset X} (hd : ∀ x ∈ B, f x ∈ D) :
    ∑ a ∈ D, μ.mass f a = 1 := by
  simpa using (μ.push_sum f hd (fun _ => 1)).trans (μ.const _)

lemma info_nonneg (f : G → X) : 0 ≤ μ.info f :=
  μ.lower _ _ (fun _ _ => neg_nonneg.mpr (log_nonpos (μ.mass_nn _ _) (μ.mass_le _ _)))

lemma info_eq {f : G → X} {g : G → Y}
    (h : ∀ x ∈ B, ∀ y ∈ B, f x = f y ↔ g x = g y) : μ.info f = μ.info g := by
  apply μ.congr
  intro x hx
  exact congrArg (fun t => -log t) (μ.prob_congr (fun y hy => h y hy x hx))

lemma info_zero (f : G → X) (h : ∀ x ∈ B, ∀ y ∈ B, f x = f y) :
    μ.info f = 0 := by
  refine (μ.congr (g:=fun _ => 0) (fun x hx => ?_)).trans (μ.const _)
  have e : μ.mass f (f x) = 1 :=
    (μ.congr (fun y hy => bit_yes (h y hy x hx))).trans (μ.const _)
  simp [e]

lemma mass_join (f : G → X) (g : G → Y) (a : X) (b : Y) :
    μ.mass (fun x => (f x,g x)) (a,b) ≤ μ.mass f a :=
  μ.prob_mono fun _ _ h => congrArg Prod.fst h

lemma mass_join_sum (f : G → X) (g : G → Y) (a : X)
    {D : Finset Y} (hd : ∀ x ∈ B, g x ∈ D) :
    ∑ b ∈ D, μ.mass (fun x => (f x,g x)) (a,b) = μ.mass f a := by
  unfold mass prob
  rw [← μ.linear_sum D (fun b x => bit ((f x,g x) = (a,b)))]
  apply μ.congr
  intro x hx
  by_cases e : f x = a <;> simp [bit,e,hd x hx]

end Law
end Babai
end

noncomputable section -- Babai.LogLoss
/-! Log loss on a finite set. All inequalities are valid in the presence
of unused symbols and deterministic observations. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
open Classical
variable {I J : Type*} (μ : Law B)

private lemma log_loss_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < p → 0 < q) : p * (-log p + log q) ≤ q - p := by
  rcases hp.eq_or_lt with z|p'
  · rw [← z,zero_mul,sub_zero]
    exact hq
  have q' := h p'
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos q' p')) p'.le
  rw [log_div q'.ne' p'.ne',mul_sub,mul_sub,mul_div_cancel₀ _ p'.ne',mul_one] at b
  linarith

theorem log_loss (f : G → X) {D : Finset X} (hd : ∀ x ∈ B, f x ∈ D) (w : X → ℝ)
    (hn : ∀ a ∈ D, 0 ≤ w a) (hp : ∀ a ∈ D, 0 < μ.mass f a → 0 < w a)
    (hs : ∑ a ∈ D, w a ≤ 1) :
    μ.info f + μ.mean (fun x => log (w (f x))) ≤ 0 := by
  rw [info,← μ.mean_add,← μ.push_sum f hd (fun a => -log (μ.mass f a) + log (w a))]
  refine (sum_le_sum (s:=D) fun a ha =>
    log_loss_one (μ.mass_nn f a) (hn a ha) (hp a ha)).trans ?_
  rw [sum_sub_distrib,μ.mass_sum _ hd]
  exact sub_nonpos.mpr hs

lemma mass_hit (f : G → X) {a : X} (h : 0 < μ.mass f a) :
    ∃ x ∈ B, 0 < μ.weight x ∧ f x = a := by
  by_contra! none
  apply h.not_ge
  exact (μ.mono_pos (g:=fun _ => 0)
    (fun x hx p => (bit_no (none x hx p)).le)).trans_eq (μ.const _)

theorem log_loss_scaled (f : G → X) {D : Finset X} (hd : ∀ x ∈ B, f x ∈ D) (w : X → ℝ)
    (hn : ∀ a ∈ D, 0 ≤ w a) (hp : ∀ x ∈ B, 0 < μ.weight x → 0 < w (f x))
    (hc : 0 < c) (hs : ∑ a ∈ D, w a ≤ c) :
    μ.info f + μ.mean (fun x => log (w (f x))) ≤ log c := by
  have b := μ.log_loss f hd (fun a => w a / c) (fun a ha => div_nonneg (hn a ha) hc.le)
    (fun a _ h => by
      obtain ⟨x,hx,p,rfl⟩ := μ.mass_hit _ h
      exact div_pos (hp x hx p) hc)
    (by simpa only [div_eq_mul_inv,sum_mul] using (div_le_one hc).mpr hs)
  have eq := μ.congr_pos (f:=fun x => log (w (f x)/c))
    (fun x hx p => log_div (hp x hx p).ne' hc.ne')
  rw [eq,μ.mean_sub,μ.const] at b
  linarith

lemma info_card (f : G → X) {D : Finset X} (hd : ∀ x ∈ B, f x ∈ D) (hc : 0 < c)
    (hs : (D.card:ℝ) ≤ c) : μ.info f ≤ log c := by
  have h := μ.log_loss_scaled f hd (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ _ => zero_lt_one) hc (by simpa)
  simpa [μ.const] using h

end Law
end Babai
end

noncomputable section -- Babai.Tilt
/-! The equality case of the log-loss estimate by direct reweighting. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
open Classical
variable {I J : Type*} (μ : Law B)

variable {U : G → ℝ} {s : ℝ}

def tilt (hn : ∀ x ∈ B, 0 ≤ U x) (hs : ∑ x ∈ B, U x = s) (hp : 0 < s) : Law B where
  mean :=
    { toFun := fun f => s⁻¹ * ∑ x ∈ B, U x * f x
      map_add' := by intros; simp [sum_add_distrib,mul_add]
      map_smul' := by
        intro c f
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        rw [mul_left_comm c, mul_sum B _ c]
        exact congrArg (s⁻¹*·) (sum_congr rfl (fun _ _ => mul_left_comm _ _ _)) }
  cap := by
    intro f c h
    change s⁻¹ * ∑ x ∈ B, U x * f x ≤ c
    rw [inv_mul_le_iff₀ hp,← hs,sum_mul]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hn x hx)

variable {hn : ∀ x ∈ B, 0 ≤ U x} {hs : ∑ x ∈ B, U x = s} {hp : 0 < s}

lemma tilt_weight {x : G} (hx : x ∈ B) :
    (tilt hn hs hp).weight x = s⁻¹ * U x := by
  change s⁻¹ * ∑ y ∈ B, U y * (if y = x then (1:ℝ) else 0) = _
  simp [mul_ite,hx]

lemma tilt_pos {x : G} (hx : x ∈ B) (p : 0 < (tilt hn hs hp).weight x) :
    0 < U x := by
  rw [tilt_weight hx] at p
  exact pos_of_mul_pos_right p (inv_nonneg.mpr hp.le)

theorem tilt_eq (hn : ∀ x ∈ B, 0 ≤ U x) (hs : ∑ x ∈ B, U x = s) (hp : 0 < s) :
    let ν := tilt hn hs hp
    ν.info id + ν.mean (fun x => log (U x)) = log s := by
  intro ν
  rw [info,← ν.mean_add]
  refine (ν.congr_pos (g:=fun _ => log s) ?_).trans (ν.const _)
  intro x hx p
  change -log ((tilt hn hs hp).weight x) + log (U x) = _
  rw [tilt_weight hx,log_mul (inv_ne_zero hp.ne') (tilt_pos hx p).ne',log_inv]
  ring

end Law
end Babai
end

noncomputable section -- Babai.IID
/-! Independent finite samples indexed by Fin m. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

open Classical
variable {D : Finset X} {m : ℕ}

def pool (B : Finset G) (m : ℕ) := Fintype.piFinset (fun _ : Fin m => B)

lemma pool_card (B : Finset G) (m : ℕ) : (pool B m).card = B.card ^ m := by
  simp [pool,Fintype.card_piFinset]

lemma pool_mem {x : Fin m → G} : x ∈ pool B m ↔ ∀ i, x i ∈ B :=
  Fintype.mem_piFinset

lemma pool_ready (h : B.Nonempty) (m : ℕ) : (pool B m).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ => h

lemma bit_all (f : Fin m → Prop) : bit (∀ i, f i) = ∏ i, bit (f i) := by
  by_cases h : ∀ i, f i
  · rw [bit_yes h,prod_eq_one (fun i _ => bit_yes (h i))]
  rw [bit_no h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (bit_no hi)).symm

namespace Law
variable (μ : Law B)

lemma iid_sum (m : ℕ) : ∑ x ∈ pool B m, ∏ i, μ.weight (x i) = 1 := by
  rw [pool,← sum_pow' B μ.weight m,μ.sum_weight,one_pow]

def iid (m : ℕ) : Law (pool B m) :=
  tilt (fun _ _ => prod_nonneg (fun _ _ => μ.weight_nonneg _)) (μ.iid_sum m) zero_lt_one

lemma iid_product (f : Fin m → G → ℝ) :
    (μ.iid m).mean (fun x => ∏ i, f i (x i)) = ∏ i, μ.mean (f i) := by
  change (1:ℝ)⁻¹ * (∑ x ∈ pool B m, (∏ i, μ.weight (x i)) * ∏ i, f i (x i)) = _
  rw [inv_one,one_mul]
  simp_rw [← prod_mul_distrib,μ.weighted]
  exact sum_prod_piFinset B (fun i x => μ.weight x*f i x)

lemma iid_prob (P : Fin m → G → Prop) :
    (μ.iid m).prob (fun x => ∀ i, P i (x i)) = ∏ i, μ.prob (P i) := by
  simp_rw [prob,bit_all]
  exact μ.iid_product (fun i x => bit (P i x))

lemma uniform_product (hb : B.Nonempty) (f : Fin m → G → ℝ) :
    (uniform (pool_ready hb m)).mean (fun x => ∏ i, f i (x i)) =
      ∏ i, (uniform hb).mean (f i) := by
  change ((pool B m).card:ℝ)⁻¹ * (∑ x ∈ pool B m, ∏ i, f i (x i)) =
    ∏ i, (B.card:ℝ)⁻¹ * ∑ x ∈ B, f i x
  rw [pool_card,Nat.cast_pow,← inv_pow,pool,sum_prod_piFinset B f,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin]

lemma uniform_iid (hb : B.Nonempty) (P : Fin m → G → Prop) :
    (uniform (pool_ready hb m)).prob (fun x => ∀ i, P i (x i)) =
      ∏ i, (uniform hb).prob (P i) := by
  simp_rw [prob,bit_all]
  exact uniform_product hb (fun i x => bit (P i x))

lemma independent_iid (hd : D.Nonempty) (P : G × X → Prop) (m : ℕ) :
    ((μ.iid m).independent (uniform (pool_ready hd m))).prob
      (fun z => ∀ i, P (z.1 i,z.2 i)) = (μ.independent (uniform hd)).prob P ^ m := by
  rw [independent_prob,independent_prob]
  have e (v : Fin m → G) : (uniform (pool_ready hd m)).prob (fun x => ∀ i, P (v i,x i)) =
      ∏ i, (uniform hd).prob (fun x => P (v i,x)) :=
    uniform_iid hd (fun i x => P (v i,x))
  rw [(μ.iid m).congr (fun v _ => e v),μ.iid_product (fun _ v =>
    (uniform hd).prob (fun x => P (v,x))),prod_const,card_univ,Fintype.card_fin]

end Law
end Babai
end

noncomputable section -- Babai.Posterior
/-! The least expected log loss is conditional entropy. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
open Classical
variable {I J : Type*} (μ : Law B)

def posterior (f : G → X) (g : G → Y) (a : X) (b : Y) :=
  μ.mass (fun x => (f x,g x)) (a,b) / μ.mass f a

def given (f : G → X) (g : G → Y) :=
  μ.info (fun x => (f x,g x)) - μ.info f

lemma post_nn (f : G → X) (g : G → Y) (a : X) (b : Y) :
    0 ≤ μ.posterior f g a b := div_nonneg (μ.mass_nn _ _) (μ.mass_nn _ _)

lemma post_le (f : G → X) (g : G → Y) (a : X) (b : Y) :
    μ.posterior f g a b ≤ 1 := by
  rcases (μ.mass_nn f a).eq_or_lt with z|p
  · simp [posterior,← z]
  exact (div_le_one p).mpr (μ.mass_join _ _ _ _)

lemma post_pos (f : G → X) (g : G → Y) {x : G} (h : 0 < μ.weight x) :
    0 < μ.posterior f g (f x) (g x) :=
  div_pos (h.trans_le (μ.mass_point (fun x => (f x,g x)) x))
    (h.trans_le (μ.mass_point f x))

lemma post_sum (f : G → X) (g : G → Y) (a : X)
    {D : Finset Y} (hd : ∀ x ∈ B, g x ∈ D) :
    ∑ b ∈ D, μ.posterior f g a b ≤ 1 := by
  simp only [posterior,div_eq_mul_inv,← sum_mul,μ.mass_join_sum _ _ _ hd]
  rcases (μ.mass_nn f a).eq_or_lt with z|p
  · simp [← z]
  rw [mul_inv_cancel₀ p.ne']

lemma chain (f : G → X) (g : G → Y) :
    μ.given f g = μ.mean (fun x => -log (μ.posterior f g (f x) (g x))) := by
  rw [given,info,info,← μ.mean_sub]
  apply μ.congr_pos
  intro x _ p
  rw [posterior,log_div (p.trans_le (μ.mass_point (fun z => (f z,g z)) x)).ne'
    (p.trans_le (μ.mass_point f x)).ne']
  ring

lemma given_nonneg (f : G → X) (g : G → Y) : 0 ≤ μ.given f g := by
  rw [chain]
  exact μ.lower _ _ (fun _ _ => neg_nonneg.mpr (log_nonpos (μ.post_nn _ _ _ _) (μ.post_le _ _ _ _)))

lemma predict (f : G → X) (g : G → Y) {D : Finset Y} (hd : ∀ x ∈ B, g x ∈ D)
    (w : X → Y → ℝ) (hn : ∀ a ∈ B.image f, ∀ b ∈ D, 0 ≤ w a b)
    (hp : ∀ x ∈ B, 0 < μ.weight x → 0 < w (f x) (g x))
    (hs : ∀ a ∈ B.image f, ∑ b ∈ D, w a b ≤ 1) :
    μ.given f g ≤ μ.mean (fun x => -log (w (f x) (g x))) := by
  have hpos (x : G) (hx : x ∈ B) (p : 0 < μ.weight x) :
      0 < μ.mass f (f x) * w (f x) (g x) :=
    mul_pos (p.trans_le (μ.mass_point _ _)) (hp x hx p)
  have h := μ.log_loss (fun x => (f x,g x))
    (D:=B.image f ×ˢ D) (fun _ hx => mem_product.mpr ⟨mem_image_of_mem _ hx,hd _ hx⟩)
    (fun z => μ.mass f z.1 * w z.1 z.2)
    (fun _ hz => mul_nonneg (μ.mass_nn _ _) (hn _ (mem_product.mp hz).1 _ (mem_product.mp hz).2))
    (fun z _ p => by
      obtain ⟨x,hx,q,rfl⟩ := μ.mass_hit _ p
      exact hpos x hx q)
    (by
      rw [sum_product,← μ.mass_sum f (D:=B.image f) (fun _ hx => mem_image_of_mem _ hx)]
      refine sum_le_sum fun a ha => ?_
      change ∑ y ∈ D, μ.mass f a * w a y ≤ _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (μ.mass_nn _ _) (hs _ ha))
  have e := μ.congr_pos (f:=fun x => log (μ.mass f (f x)*w (f x) (g x)))
    (fun x hx p => log_mul (p.trans_le (μ.mass_point f x)).ne' (hp x hx p).ne')
  have sub (b : G → ℝ) : μ.mean (fun x => -b x) = -μ.mean b := map_neg μ.mean _
  rw [e,μ.mean_add] at h
  have neg : μ.info f = -μ.mean (fun x => log (μ.mass f (f x))) := sub _
  rw [given,neg,sub]
  linarith

end Law
end Babai
end

noncomputable section -- Babai.Condition
/-! Refining the side information decreases conditional entropy.
A bound on each fibre's number of possible outputs is sufficient. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
open Classical
variable {I J : Type*} (μ : Law B)

include μ in
lemma nonempty : B.Nonempty := by
  by_contra h
  obtain rfl := not_nonempty_iff_eq_empty.mp h
  have := μ.sum_weight
  rw [sum_empty] at this
  exact zero_ne_one this

lemma given_eq {f : G → X} {g : G → Y} {f' : G → I} {g' : G → J}
    (u : ∀ x ∈ B, ∀ y ∈ B, f x = f y ↔ f' x = f' y)
    (v : ∀ x ∈ B, ∀ y ∈ B, f x = f y ∧ g x = g y ↔ f' x = f' y ∧ g' x = g' y) :
    μ.given f g = μ.given f' g' := by
  have h : μ.info (fun x => (f x,g x)) = μ.info (fun x => (f' x,g' x)) :=
    μ.info_eq (fun x hx y hy => by simpa only [Prod.mk.injEq] using v x hx y hy)
  rw [given,given,h,μ.info_eq u]

lemma given_mono (f : G → X) (p : G → I) (g : G → Y)
    (refines : ∀ x ∈ B, ∀ y ∈ B, f x = f y → p x = p y) :
    μ.given f g ≤ μ.given p g := by
  obtain ⟨x₀,_⟩ := μ.nonempty
  let lift (a : X) := if h : ∃ x ∈ B, f x = a then p h.choose else p x₀
  have e (x : G) (hx : x ∈ B) : lift (f x) = p x := by
    have h : ∃ y ∈ B, f y = f x := ⟨_,hx,rfl⟩
    rw [show lift (f x) = p h.choose from dite_eq_left h]
    exact refines _ h.choose_spec.1 x hx h.choose_spec.2
  rw [μ.chain p g]
  refine (μ.predict f g (D:=B.image g) (fun _ hx => mem_image_of_mem _ hx)
    (fun a => μ.posterior p g (lift a)) (fun _ _ _ _ => μ.post_nn _ _ _ _) ?_
    (fun _ _ => μ.post_sum _ _ _ (fun _ hx => mem_image_of_mem _ hx))).trans_eq ?_
  · intro x hx q
    rw [e x hx]
    exact μ.post_pos _ _ q
  exact μ.congr fun x hx => by rw [e x hx]

lemma given_size (f : G → X) (g : G → Y) (d : X → Finset Y)
    (h : ∀ x ∈ B, g x ∈ d (f x))
    (hc : 0 < c) (size : ∀ x ∈ B, ((d (f x)).card:ℝ) ≤ c) :
    μ.given f g ≤ log c := by
  let w (a : X) (b : Y) := bit (b ∈ d a) * c⁻¹
  have e (x : G) (hx : x ∈ B) : w (f x) (g x) = c⁻¹ := by
    simp [w,h x hx]
  refine (μ.predict f g (D:=B.image g) (fun _ hx => mem_image_of_mem _ hx)
    w (fun _ _ _ _ => mul_nonneg (bit_pos _) (by positivity))
    (fun x hx _ => (e _ hx).symm ▸ inv_pos.mpr hc) ?_).trans_eq ?_
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    unfold w
    rw [← sum_mul,bit_sum _ (fun y => y ∈ d (f x)),← div_eq_mul_inv]
    apply (div_le_one hc).mpr
    exact le_trans (Nat.cast_le.mpr (card_le_card (fun _ hz => (mem_filter.mp hz).2))) (size x hx)
  exact (μ.congr (fun x hx => by rw [e x hx,log_inv,neg_neg])).trans (μ.const _)

end Law
end Babai
end

noncomputable section -- Babai.Coordinate
/-! Finite families of observed coordinates, with and without side information. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
open Classical
variable {I J : Type*} (μ : Law B)

def seen (z : I → G → X) (s : Finset I) (x : G) : s → X := fun i => z i x

lemma seen_eq {z : I → G → X} {s : Finset I} {x y : G} :
    seen z s x = seen z s y ↔ ∀ i ∈ s, z i x = z i y := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  intro h
  exact funext fun i => h i i.2

lemma seen_sub {z : I → G → X} {s t : Finset I} (h : t ⊆ s) {x y : G}
    (e : seen z s x = seen z s y) : seen z t x = seen z t y :=
  seen_eq.mpr fun i hi => seen_eq.mp e i (h hi)

lemma seen_add [DecidableEq I] {z : I → G → X} {s : Finset I} {i : I} {x y : G} :
    seen z (insert i s) x = seen z (insert i s) y ↔
      seen z s x = seen z s y ∧ z i x = z i y := by
  simp [seen_eq,and_comm]

lemma seen_empty (z : I → G → X) : μ.info (seen z ∅) = 0 :=
  μ.info_zero _ (fun _ _ _ _ => seen_eq.mpr (by simp))

lemma info_insert [DecidableEq I] (z : I → G → X) (s : Finset I) (i : I) :
    μ.info (seen z (insert i s)) = μ.info (seen z s) + μ.given (seen z s) (z i) := by
  rw [given,add_sub_cancel]
  exact μ.info_eq fun _ _ _ _ => by rw [seen_add,Prod.mk.injEq]

lemma given_empty (f : G → Y) (z : I → G → X) : μ.given f (seen z ∅) = 0 := by
  rw [given,sub_eq_zero]
  exact μ.info_eq fun _ _ _ _ => by simp [seen_eq]

lemma given_insert [DecidableEq I] (f : G → Y) (z : I → G → X) (s : Finset I) (i : I) :
    μ.given f (seen z (insert i s)) = μ.given f (seen z s) +
      μ.given (fun x => (f x, seen z s x)) (z i) := by
  have e : μ.info (fun x => (f x, seen z (insert i s) x)) =
      μ.info (fun x => ((f x, seen z s x), z i x)) :=
    μ.info_eq fun _ _ _ _ => by simp only [Prod.mk.injEq,seen_add,and_assoc]
  rw [given,given,given,e]
  ring

lemma leave_out [DecidableEq I] (f : G → Y) (z : I → G → X) (s : Finset I)
    (side : I → G → J)
    (h : ∀ i ∈ s, ∀ x ∈ B, ∀ y ∈ B,
      side i x = side i y → f x = f y ∧ ∀ j ∈ s, j ≠ i → z j x = z j y) :
    ∑ i ∈ s, μ.given (side i) (z i) ≤ μ.given f (seen z s) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,given_empty]
  | @insert i s hi ih =>
    rw [sum_insert hi,given_insert,add_comm]
    refine add_le_add (ih ?_) (μ.given_mono _ _ _ ?_)
    · intro j hj x hx y hy he
      have q := h j (mem_insert_of_mem hj) x hx y hy he
      exact ⟨q.1,fun a ha => q.2 a (mem_insert_of_mem ha)⟩
    intro x hx y hy he
    have q := h i (mem_insert_self _ _) x hx y hy he
    exact Prod.ext q.1 (seen_eq.mpr fun a ha =>
      q.2 a (mem_insert_of_mem ha) (by rintro rfl;exact hi ha))

end Law
end Babai
end

noncomputable section -- Babai.LogLists
/-! A posterior test with bounded list size even at observations of zero mass. -/

open Real Finset
namespace Babai
universe u v w
variable {G : Type u} {X : Type v} {Y : Type w}
  {B C : Finset G} {a b c ε δ : ℝ}

namespace Law
open Classical
variable (μ : Law B) {D : Finset X} {F : Finset Y} {W : ℝ}

lemma uniform_pair (hb : B.Nonempty) (hd : D.Nonempty) (f : G × X → ℝ) :
    (uniform (hb.product hd)).mean f =
      (uniform hb).mean (fun g => (uniform hd).mean fun x => f (g,x)) := by
  change ((B ×ˢ D).card:ℝ)⁻¹ * (∑ z ∈ B ×ˢ D, f z) =
    (B.card:ℝ)⁻¹ * ∑ g ∈ B, (D.card:ℝ)⁻¹ * ∑ x ∈ D, f (g,x)
  rw [card_product,Nat.cast_mul,sum_product,← mul_sum,mul_inv, mul_assoc]

lemma reindex_uniform (hb : B.Nonempty) (σ : G → G)
    (hσ : ∀ x ∈ B, σ x ∈ B) (hinj : Set.InjOn σ B) (f : G → ℝ) :
    (uniform hb).mean (fun g => f (σ g)) = (uniform hb).mean f := by
  have e : B.image σ = B := eq_of_subset_of_card_le (image_subset_iff.mpr hσ)
    (card_image_of_injOn hinj).ge
  exact congrArg ((B.card:ℝ)⁻¹ * ·) ((sum_image hinj).symm.trans (congrArg (fun s => ∑ x ∈ s, f x) e))

def likely (f : G → X) (g : G → Y) (F : Finset Y) (W : ℝ) (a : X) :=
  F.filter (fun y => W⁻¹ ≤ μ.posterior f g a y)

lemma likely_size (f : G → X) (g : G → Y) (hF : ∀ x ∈ B, g x ∈ F) (hw : 0 < W)
    (a : X) : ((μ.likely f g F W a).card:ℝ) ≤ W := by
  let L := μ.likely f g F W a
  have h : ∑ _y ∈ L, W⁻¹ ≤ ∑ y ∈ F, μ.posterior f g a y := by
    refine le_trans (sum_le_sum (s:=L) (g:=μ.posterior f g a)
      (fun _ hy => (mem_filter.mp hy).2)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => μ.post_nn _ _ _ _)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at h
  exact (div_le_one hw).mp (h.trans (μ.post_sum _ _ _ hF))

lemma likely_loss (f : G → X) (g : G → Y) (hF : ∀ x ∈ B, g x ∈ F) :
    log W * μ.prob (fun x => g x ∉ μ.likely f g F W (f x)) ≤ μ.given f g := by
  rw [μ.chain,prob,← μ.scale]
  apply μ.mono_pos
  intro x hx hp
  by_cases h : g x ∉ μ.likely f g F W (f x)
  · rw [bit_yes h,mul_one]
    have a : μ.posterior f g (f x) (g x) < W⁻¹ :=
      lt_of_not_ge (fun e => h (mem_filter.mpr ⟨hF x hx,e⟩))
    have l := log_le_log (μ.post_pos f g hp) a.le
    rw [log_inv] at l
    linarith
  rw [bit_no h,mul_zero]
  exact neg_nonneg.mpr (log_nonpos (μ.post_nn _ _ _ _) (μ.post_le _ _ _ _))

end Law
end Babai
end
