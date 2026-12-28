import Six.NestBoundary
import Six.NestTraceLinks
import Six.OrbitSlice

/-!
# Charging two labelled continuations according to their common runs

Only the labels of the first continuation past the start and the unmatched
letters of the second are free. Each common run after the first eliminates
one more choice than the savings in probes, paper.tex lines 970–975.
-/

noncomputable section
open Equiv Finset Classical Babai.Alt
namespace Six.NestRunCharge

open NestRuns NestMatches NestChain NestProbe OrbitTail OrbitExpose

variable {n L L' p q k : ℕ} {R : Reln L}

abbrev Label (n L : ℕ) := Fin (L+1) ↪ Fin n

def dimension (R : Reln L) := L + (L+1 - R.card)

lemma restrictions (v : Valid p q R) :
    (R.image Prod.snd).card = R.card := by
  apply card_image_of_injOn
  rintro ⟨i,j⟩ a ⟨u,t⟩ b e
  change j = t at e
  subst t
  exact Prod.ext (v.right a b) rfl

lemma sized (v : Valid p q R) : R.card ≤ L+1 := by
  rw [← restrictions v]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

lemma labels (v : Valid p q R) (he : L' = L) (z : Fin n)
    (T : Finset (Label n L × Label n L'))
    (hT : ∀ u ∈ T, u.1 0 = z ∧ matchesOf u.1 (align he u.2) = R) :
    T.card ≤ n ^ dimension R := by
  subst L'
  let S := univ \ R.image Prod.snd
  have card : S.card = L+1 - R.card := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),restrictions v,card_univ,Fintype.card_fin]
  let f : ↥T → (Fin L → Fin n) × (↥S → Fin n) :=
    fun u => (fun i => u.val.1 i.succ, fun j => u.val.2 j.val)

  have inj : Function.Injective f := by
    intro u w he
    have h1 := hT _ u.property
    have h2 := hT _ w.property
    have eq : u.val.1 = w.val.1 := by
      apply Function.Embedding.ext
      intro i
      induction i using Fin.cases with
      | zero => exact h1.1.trans h2.1.symm
      | succ i => exact congrFun (congrArg Prod.fst he) i
    refine Subtype.ext (Prod.ext eq (Function.Embedding.ext ?_))
    intro i
    by_cases hi : i ∈ R.image Prod.snd
    · obtain ⟨⟨j,t⟩,hj,rfl⟩ := mem_image.mp hi
      have hg := hj
      rw [← h1.2,mem_matchesOf] at hj
      rw [← h2.2,mem_matchesOf] at hg
      exact hj.symm.trans ((congrArg (fun a : Label n L => a j) eq).trans hg)
    · exact congrFun (congrArg Prod.snd he) ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    card,dimension,pow_add] using (Fintype.card_le_of_injective f inj)

theorem cover {I : Type*} (E : Pair n → Prop) (S : Finset I) (A : I → Pair n → Prop)
    (h : ∀ g, E g → ∃ i ∈ S, A i g) :
    uniform E ≤ ∑ i ∈ S, uniform (A i) := by
  unfold uniform OrbitCount.event
  rw [sum_comm (s:=S)]
  refine sum_le_sum fun g _ => ?_
  by_cases e : E g
  · obtain ⟨i,hi,ha⟩ := h g e
    rw [ite_eq_left e]

    apply le_trans _ (single_le_sum (fun _ _ => by split <;> positivity) hi)
    exact (ite_eq_left ha).symm.le
  · rw [ite_eq_right e]
    exact sum_nonneg fun _ _ => by split <;> positivity

def D (n k L : ℕ) : ℝ := n - (k:ℝ) - 4*L - 4
def scale (n k L : ℕ) : ℝ := ((n:ℝ) / D n k L)^(2*L)

lemma D_pos (hn : k + 4*L + 12 ≤ n) : 0 < D n k L := by
  have h : (k:ℝ) + 4*L + 12 ≤ n := by exact_mod_cast hn
  unfold D
  linarith only [h]

lemma rate_bound {d : ℕ} (v : Valid p q R)
    (count : 2*L ≤ d + (E R).card) (high : d ≤ 2*L) (hn : k + 4*L+12 ≤ n) :
    (1 / ((n:ℝ) - ((k+1 : ℕ):ℝ) - 2*d - 2)) ^ d ≤
      scale n k L * (1 / (n:ℝ)^(dimension R + hits R)) := by
  have hd := D_pos hn
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have np := zero_lt_one.trans_le one
  have len : dimension R + hits R ≤ d := by
    have := sized v
    have := v.balance
    unfold dimension
    omega
  have toph : (d:ℝ) ≤ 2*L := by exact_mod_cast high
  have le : D n k L ≤ (n:ℝ) - ((k+1 : ℕ):ℝ) - 2*d - 2 := by
    unfold D
    push_cast
    linarith only [toph]

  have ge : 1 ≤ (n:ℝ) / D n k L := by
    rw [one_le_div hd]
    unfold D
    linarith only [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) L]
  calc
    _ ≤ (1 / D n k L) ^ d := pow_le_pow_left₀ (div_nonneg zero_le_one (hd.le.trans le)) (one_div_le_one_div_of_le hd le) d
    _ = ((n:ℝ)/D n k L)^d * (1/(n:ℝ)^d) := by rw [div_pow,div_pow,one_pow]; field_simp
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ ge high)
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one len))
      (by positivity) (by positivity)

theorem mass (C : Pair n → Prop) : 0 ≤ uniform C := by
  unfold uniform OrbitCount.event
  exact sum_nonneg fun _ _ => by split <;> positivity

section Fixed
variable {w v : List Letter} {c d d' : Bool} {S : Bool → Finset (Fin n)}
    {h : Perm (Fin n)} {C : Pair n → Prop} {P : Tuples n k} {z : Fin n}

abbrev Duo (n : ℕ) (w v : List Letter) := Vertices (Fin n) w × Vertices (Fin n) v

def Fit (h : Perm (Fin n)) (u : Duo n w v) (g : Pair n) :=
  Trace (first h g) (second h g) 0 w u.1 ∧ Trace (first h g) (second h g) 0 v u.2

def Good (P : Tuples n k) (h : Perm (Fin n)) (z : Fin n) (u : Duo n w v) :=
  u.1 0 = z ∧ u.2 0 = z ∧ (∀ i, u.1 i ∉ univ.image P) ∧
    (∀ j, u.2 j ∉ univ.image P) ∧ ∃ g, Fit h u g

theorem fixed {R : Reln w.length} (he : v.length = w.length)
    (hw : Alternates (!c) w d) (hv : Alternates (!c) v d')
    (hn : k + 4*w.length + 12 ≤ n)
    (hc : Depends S C) (hs : ∀ b, (S b).card ≤ k+1)
    (hS : ∀ b x, x ∈ S b → x ∈ univ.image P ∨ (b = c ∧ x = z))
    (val : Valid p q R) (u : Duo n w v) (hu : Good P h z u)
    (hr : matchesOf u.1 (align he u.2) = R) :
    uniform (fun g => C g ∧ Fit h u g) ≤
      scale n k w.length * (1/(n:ℝ)^(dimension R + hits R)) * uniform C := by
  obtain ⟨hx,hy,ax,ay,g,tx,ty⟩ := hu
  obtain ⟨L,fresh,len,top,ok⟩ := NestTraceLinks.links he hw hv hx hy ax ay tx ty hS
  rw [hr] at len
  refine le_trans ?_ ((fresh_uniform h hc hs fresh (by omega)).trans
    (mul_le_mul_of_nonneg_right (rate_bound val len top hn) (mass C)))
  exact OrbitSlice.uniform_mono fun g' x => ⟨x.1,ok g' x.2.1 x.2.2⟩

def Run (h : Perm (Fin n)) (P : Tuples n k) (z : Fin n) (C : Pair n → Prop)
    (he : v.length = w.length) (R : Reln w.length) (g : Pair n) : Prop :=
  C g ∧ ∃ u : Duo n w v, Good P h z u ∧ matchesOf u.1 (align he u.2) = R ∧ Fit h u g

theorem charge {R : Reln w.length} (he : v.length = w.length)
    (hw : Alternates (!c) w d) (hv : Alternates (!c) v d')
    (hn : k + 4*w.length + 12 ≤ n)
    (hc : Depends S C) (hs : ∀ b, (S b).card ≤ k+1)
    (hS : ∀ b x, x ∈ S b → x ∈ univ.image P ∨ (b = c ∧ x = z))
    (val : Valid p q R) :
    uniform (Run h P z C he R) ≤
      1/(n:ℝ)^(hits R) * (scale n k w.length * uniform C) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd := D_pos hn
  have nn := mass C
  have ns : 0 ≤ scale n k w.length := by unfold scale; positivity
  let T := univ.filter (fun u : Duo n w v => Good P h z u ∧ matchesOf u.1 (align he u.2) = R)
  have ct : (T.card : ℝ) ≤ (n:ℝ)^dimension R := by
    exact_mod_cast labels val he z T (fun u hu =>
      ⟨(mem_filter.mp hu).2.1.1, (mem_filter.mp hu).2.2⟩)
  let a := scale n k w.length * (1/(n:ℝ)^(dimension R + hits R)) * uniform C

  refine (cover _ T (fun u g => C g ∧ Fit h u g) ?_).trans ?_
  · rintro g ⟨hg,u,hu,hr,fit⟩
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu,hr⟩,hg,fit⟩
  · refine le_trans (b := ∑ _u ∈ T, a) (sum_le_sum ?_) ?_
    · intro u hu
      obtain ⟨good,eq⟩ := (mem_filter.mp hu).2
      exact fixed he hw hv hn hc hs hS val u good eq
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ct (show 0 ≤ a by unfold a; positivity)).trans_eq ?_
    unfold a
    rw [pow_add]
    field_simp

end Fixed
end Six.NestRunCharge

#print axioms Six.NestRunCharge.charge
