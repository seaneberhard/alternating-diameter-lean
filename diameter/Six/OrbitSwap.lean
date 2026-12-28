import Six.OrbitRoots
import Six.OrbitFreshCount

/-! Conditional estimates for fresh coordinates under two uniform
conjugations. Paper.tex lines 956–966. -/
noncomputable section
open Finset Equiv Classical
open Six.OrbitExpose Six.NestChain

namespace Six.OrbitSwap
variable {n : ℕ} {h : Perm (Fin n)} {g : Pair n} {c : Bool}
    {x y : Fin n} {S : Finset (Fin n)} {P Q : Pair n → Prop}

def proj (g : Pair n) (c : Bool) := if c then g.2 else g.1

def step (h : Perm (Fin n)) (g : Pair n) (a : Letter) :=
  act (g.1⁻¹*h*g.1) (g.2⁻¹*h*g.2) a

lemma transport (h : Perm (Fin n)) (g : Pair n) (a : Letter) (x : Fin n) :
    proj g a.1 (step h g a x) = signed h a.2 (proj g a.1 x) := by
  rcases a with ⟨c,s⟩
  cases c <;> exact OrbitFreshCount.signed_transport _ _ _ _

def Stable (P : Pair n → Prop) (S : Finset (Fin n)) (x : Fin n) (c : Bool) :=
  ∀ (g g' : Pair n), (∀ s ∈ S, ∀ b, proj g b s = proj g' b s) →
    proj g (!c) x = proj g' (!c) x → P g → P g'

lemma extend (a : Letter) (p : Stable P S x a.1) (y : Fin n) :
    Stable (fun g => P g ∧ step h g a x = y) (insert x S) y (!a.1) := by
  rintro g g' hs he ⟨hp,eq⟩
  refine ⟨p g g' (fun s e b => hs s (mem_insert_of_mem e) b)
    (hs x (mem_insert_self _ _) _) hp, ?_⟩
  rw [Bool.not_not] at he
  apply (proj g' a.1).injective
  rw [transport, ← hs x (mem_insert_self x S) a.1, ← transport, eq, he]

def twist (c : Bool) (x z : Fin n) (g : Pair n) : Pair n :=
  if c then (g.1, g.2 * swap x z) else (g.1 * swap x z, g.2)

def shift (c : Bool) (x z : Fin n) : Pair n ≃ Pair n :=
  Function.Involutive.toPerm (twist c x z) (by
    intro g
    cases c <;> simp [twist,mul_assoc])

lemma twist_proj (c : Bool) (x z : Fin n) (g : Pair n) (b : Bool) :
    proj (twist c x z g) b = if b = c then proj g b * swap x z else proj g b := by
  cases c <;> cases b <;> rfl

lemma stable_shift (p : Stable P S x c) (hx : x ∉ S) {z : Fin n} (hz : z ∉ S)
    (e : P (twist c x z g)) : P g := by
  refine p _ _ ?_ ?_ e
  · intro y hy b
    rw [twist_proj]
    split
    · rw [Perm.mul_apply,swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hy hx)
        (ne_of_mem_of_not_mem hy hz)]
    · rfl
  · rw [twist_proj,ite_eq_right (by cases c <;> decide)]

lemma nn (P : Pair n → Prop) : 0 ≤ uniform P := by
  unfold uniform OrbitCount.event
  exact sum_nonneg fun _ _ => by split <;> positivity

lemma count (p : Stable P S x c) (hx : x ∉ S) (A : Pair n → Finset (Fin n))
    (e : ∀ (g : Pair n) (z : Fin n), z ∉ S → Q (twist c x z g) → z ∈ A g)
    {t : ℝ} (card : ∀ g, ((A g).card:ℝ) ≤ t) :
    ((n:ℝ) - S.card)*uniform (fun g => P g ∧ Q g) ≤ t * uniform P := by
  let U := univ \ S
  have uc : (U.card:ℝ) = (n:ℝ) - S.card := by
    rw [show U.card = n-S.card by simp [U,card_sdiff_of_subset], Nat.cast_sub
        (by simpa using card_le_univ S)]
  let m := (Fintype.card (Pair n):ℝ)⁻¹
  have h (z : Fin n) (hz : z ∈ U) :
      uniform (fun g => P g ∧ Q g) ≤ ∑ g, if z ∈ A g then (if P g then m else 0) else 0 := by
    have a := (mem_sdiff.mp hz).2
    unfold uniform OrbitCount.event
    rw [← Equiv.sum_comp (shift c x z)]
    refine sum_le_sum fun g _ => ?_
    rw [show shift c x z g = twist c x z g by rfl]
    split
    · rename_i u
      rw [ite_eq_left (e g z a u.2),ite_eq_left (stable_shift p hx a u.1)]
    · unfold m
      split_ifs <;> positivity
  have u := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,uc,sum_comm] at u
  refine u.trans ?_
  unfold uniform OrbitCount.event
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right
  · exact le_trans (Nat.cast_le.mpr (card_le_card (fun z hz => (mem_filter.mp hz).2))) (card g)
  · unfold m
    split <;> positivity


lemma loop (h : Perm (Fin n)) (p : Stable P S x false) (hx : x ∉ S) :
    ((n:ℝ) - S.card)*uniform (fun g => P g ∧ (g.1⁻¹*h*g.1) x = x) ≤
      NestSquare.fixed h * uniform P := by
  refine count p hx (fun g => (univ.filter (fun y => h y = y)).image g.1.symm) ?_
    (fun g => Nat.cast_le.mpr card_image_le)
  intro g z _ he
  have t := transport h (twist false x z g) (false,false) x
  rw [show step h (twist false x z g) (false,false) x = x from he] at t
  simp only [twist,proj,Bool.false_eq_true,ite_false,Perm.mul_apply,swap_apply_left,signed] at t
  exact mem_image.mpr ⟨g.1 z,mem_filter.mpr ⟨mem_univ _,t.symm⟩,by simp⟩

lemma hit (h : Perm (Fin n)) (a : Letter) (p : Stable P S x a.1) (hx : x ∉ S) :
    ((n:ℝ) - S.card)*uniform (fun g => P g ∧ step h g a x ∈ S) ≤ S.card * uniform P := by
  refine count p hx (fun g => S.image (step h g a).symm) ?_ (fun g => Nat.cast_le.mpr card_image_le)
  intro g z hz he
  have t := transport h (twist a.1 x z g) a x
  rw [twist_proj,ite_eq_left rfl,Perm.mul_apply,Perm.mul_apply,swap_apply_left,
    swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem he hx) (ne_of_mem_of_not_mem he hz),
    ← transport] at t
  exact mem_image.mpr ⟨_,he,by rw [(proj g a.1).injective t]; simp⟩

end Six.OrbitSwap
