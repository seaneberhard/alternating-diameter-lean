import Six.OrbitGreedy
import Six.OrbitExpose
import Six.OrbitFreshPath
import Mathlib.Data.Fin.Tuple.Embedding

/-!
The matching positions and the lower bound for a new path in paper.tex,
lines 951–956. The initial and terminal vertices use loops in the first colour.
-/

namespace Six.OrbitFreshCount

open Equiv Finset NestChain OrbitGreedy OrbitFreshPath OrbitExpose
noncomputable section

variable {n d m : ℕ} {w : List Letter}

/-- For length 2d+1, the second colour has d+1 edges, the first d. -/
def edges (d : ℕ) (c : Bool) := if c then d+1 else d
def loops (c : Bool) := if c then 0 else 2

def time (len : m = 2*d + 1) (c : Bool) (i : Fin (edges d c)) : Fin m :=
  ⟨2 * i.val + (if c then 0 else 1), by
    cases c <;> simp <;> have hi := i.isLt <;> simp [edges] at hi <;> omega⟩

def place (len : m = 2*d + 1) (c : Bool) :
    Slots (edges d c) (loops c) → Fin (m+1)
  | .inl i => if i.val = 0 then 0 else Fin.last m
  | .inr (i,b) => if b then (time len c i).succ else (time len c i).castSucc

theorem place_injective (len : m = 2*d + 1) (c : Bool) :
    Function.Injective (place len c) := by
  rintro (i | ⟨i,a⟩) (j | ⟨j,b⟩) e
  · have he := congrArg Fin.val e
    have hi := i.isLt
    have hj := j.isLt
    apply congrArg Sum.inl
    apply Fin.ext
    cases c <;> simp [loops, place] at hi hj he; split_ifs at he <;> simp at he <;> omega
  · have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Fin.val e
    cases c <;> cases b <;> simp [loops, edges, place, time] at hi hj he <;>
      split_ifs at he <;> simp at he <;> omega
  · have hi := i.isLt
    have hj := j.isLt
    have he := congrArg Fin.val e
    cases c <;> cases a <;> simp [loops, edges, place, time] at hi hj he <;>
      split_ifs at he <;> simp at he <;> omega
  · have he := congrArg Fin.val e
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      cases a <;> cases b <;> simp [place, time] at he ⊢ <;> omega
    · cases a <;> cases b <;> simp [place, time] at he ⊢ <;> omega

def slotsEquiv (len : m = 2*d + 1) (c : Bool) :
    Slots (edges d c) (loops c) ≃ Fin (m+1) :=
  Equiv.ofBijective (place len c) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨place_injective len c, by cases c <;> simp [Slots, edges, loops] <;> omega⟩)

private theorem parity {c e : Bool} (alt : Alternates c w e) (i : Fin w.length) :
    (w.get i).1 = if i.val % 2 = 0 then c else !c := by
  induction w generalizing c with
  | nil => exact i.elim0
  | cons a w ih =>
    change a.1 = c ∧ Alternates (!c) w e at alt
    cases i using Fin.cases with
    | zero => exact alt.1
    | succ i =>
      change (w.get i).1 = if (i.val + 1) % 2 = 0 then c else !c
      rw [ih alt.2 i, Bool.not_not]
      split_ifs <;> first | rfl | omega

theorem time_of_colour (len : w.length = 2*d + 1) (alt : Alternates true w false)
    (i : Fin w.length) {c : Bool} (hi : (w.get i).1 = c) :
    ∃ k : Fin (edges d c), i = time len c k := by
  rw [parity alt] at hi
  refine ⟨⟨i.val / 2, ?_⟩, ?_⟩
  · cases c <;> simp [edges] at hi ⊢ <;> omega
  · apply Fin.ext
    cases c <;> simp [time] at hi ⊢ <;> omega

variable {h g : Perm (Fin n)} {P : Fin (w.length+1) ↪ Fin n}
  {len : w.length = 2*d + 1} {c : Bool}

def signs (len : w.length = 2*d + 1) (c : Bool) (i : Fin (edges d c)) :=
  (w.get (time len c i)).2

abbrev Choices (h : Perm (Fin n)) (d : ℕ) (c : Bool) :=
  Source h (edges d c) (loops c)

def target (h : Perm (Fin n)) (len : w.length = 2*d + 1) (c : Bool)
    (z : Choices h d c) : Fin (w.length+1) ↪ Fin n :=
  (slotsEquiv len c).symm.toEmbedding.trans (prescription h (signs len c) z)

theorem target_at (z : Choices h d c) (t : Slots (edges d c) (loops c)) :
    target h len c z (place len c t) = prescription h (signs len c) z t := by
  change prescription h (signs len c) z ((slotsEquiv len c).symm (slotsEquiv len c t)) = _
  rw [symm_apply_apply]

theorem target_injective (h : Perm (Fin n)) (len : w.length = 2*d + 1) (c : Bool) :
    Function.Injective (target h len c) := by
  intro z z' e
  apply prescription_injective h (signs len c) (loops c)
  apply Function.Embedding.ext
  intro t
  rw [← target_at (len := len), ← target_at (len := len), e]

theorem signed_transport (g h : Perm (Fin n)) (s : Bool) (y : Fin n) :
    g (signed (g⁻¹ * h * g) s y) = signed h s (g y) := by
  cases s <;> simp [signed, Perm.mul_apply]

private theorem step_data {z : Choices h d c} (maps : OrbitCount.maps g P (target h len c z))
    (i : Fin (edges d c)) :
    g (P (time len c i).castSucc) = z.2.val i ∧
    g (P (time len c i).succ) = signed h (signs len c i) (z.2.val i) := by
  constructor
  · exact (maps _).trans (target_at (len := len) z (.inr (i, false)))
  · exact (maps _).trans (target_at (len := len) z (.inr (i, true)))

private theorem loop_data {z : Choices h d false}
    (maps : OrbitCount.maps g P (target h len false z)) (i : Fin (loops false)) :
    (g⁻¹ * h * g) (P (place len false (.inl i))) = P (place len false (.inl i)) := by
  have e := (maps _).trans (target_at (len := len) z (.inl i))
  change g.symm (h (g (P _))) = _
  rw [g.symm_apply_eq, e, prescription_loop]
  exact loop_fixed z i

private theorem realize_step {z : Choices h d c} (maps : OrbitCount.maps g P (target h len c z))
    (alt : Alternates true w false) (i : Fin w.length) (hi : (w.get i).1 = c) :
    signed (g⁻¹ * h * g) (w.get i).2 (P i.castSucc) = P i.succ ∧
    signed (g⁻¹ * h * g) (w.get i).2
      (signed (g⁻¹ * h * g) (w.get i).2 (P i.castSucc)) ≠ P i.castSucc := by
  obtain ⟨k, rfl⟩ := time_of_colour len alt i hi
  obtain ⟨a,b⟩ := step_data maps k
  constructor
  · apply g.injective
    rw [signed_transport, a, b]
    rfl
  · intro he
    have he' := congrArg g he
    rw [signed_transport, signed_transport, a] at he'
    rw [← NestChain.mem_short, short_signed, NestChain.mem_short] at he'
    exact (mem_assignments.mp z.2.property).1 k he'

private theorem realize_space {z : Choices h d c} (maps : OrbitCount.maps g P (target h len c z))
    (alt : Alternates true w false) (i j : Fin w.length) (hne : i ≠ j)
    (hi : (w.get i).1 = c) (hj : (w.get j).1 = c) (y : Fin n) (hy : End P i y)
    (u : Fin n) (hu : End P j u) (s : Bool) : signed (g⁻¹ * h * g) s y ≠ u := by
  obtain ⟨k, rfl⟩ := time_of_colour len alt i hi
  obtain ⟨l, rfl⟩ := time_of_colour len alt j hj
  have ends (a : Fin (edges d c)) (v : Fin n) (hv : End P (time len c a) v) :
      g v = z.2.val a ∨ g v = signed h (signs len c a) (z.2.val a) := by
    rcases hv with rfl | rfl
    · exact Or.inl (step_data maps a).1
    · exact Or.inr (step_data maps a).2
  have hkl : k ≠ l := fun e => hne (congrArg (time len c) e)
  intro he
  have eq := congrArg g he
  rw [signed_transport] at eq
  exact (mem_assignments.mp z.2.property).spaced hkl (ends k y hy) (ends l u hu) s eq

/-- Each cell of the two independent matching assignments forces a path
on the specified sequence of distinct labels. -/
theorem realize (alt : Alternates true w false) {u : Choices h d false}
    {v : Choices h d true} {G : Pair n}
    (e : cell P P (target h len false u, target h len true v) G) :
    Path (G.1⁻¹ * h * G.1) (G.2⁻¹ * h * G.2) w P := by
  have l : OrbitCount.maps G.1 P (target h len false u) := e.1
  have r : OrbitCount.maps G.2 P (target h len true v) := e.2
  refine ⟨loop_data l ⟨0, by decide⟩, loop_data l ⟨1, by decide⟩, ?_, ?_, ?_⟩
  · intro i
    unfold act
    cases hi : (w.get i).1
    · exact (realize_step l alt i hi).1
    · exact (realize_step r alt i hi).1
  · intro i
    unfold act
    cases hi : (w.get i).1
    · exact (realize_step l alt i hi).2
    · exact (realize_step r alt i hi).2
  · intro i j ne he y hy z hz s
    unfold act
    cases hi : (w.get i).1
    · exact realize_space l alt i j ne hi (he.symm.trans hi) y hy z hz s
    · exact realize_space r alt i j ne hi (he.symm.trans hi) y hy z hz s

abbrev Labels (x : Fin n) (m : ℕ) := Fin m ↪ {y : Fin n // y ≠ x}

def labels (x : Fin n) (q : Labels x m) : Fin (m+1) ↪ Fin n :=
  Fin.Embedding.cons (q.trans (Function.Embedding.subtype _)) (a := x) (by
    rintro ⟨i, hi⟩
    exact (q i).property hi)

theorem card_labels (x : Fin n) (m : ℕ) :
    Fintype.card (Labels x m) = (n-1).descFactorial m := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl]
  simp

theorem labels_injective (x : Fin n) (m : ℕ) : Function.Injective (labels (m := m) x) := by
  intro q q' he
  have e := congrArg Fin.Embedding.tail he
  rw [labels, labels, Fin.Embedding.tail_cons, Fin.Embedding.tail_cons] at e
  apply Function.Embedding.ext
  intro i
  exact Subtype.ext (congrArg (fun f : Fin m ↪ Fin n => f i) e)

abbrev Data (h : Perm (Fin n)) (x : Fin n) (m d : ℕ) :=
  Labels x m × Choices h d false × Choices h d true

theorem card_data (h : Perm (Fin n)) (x : Fin n) (len : m = 2*d + 1) :
    (n-1).descFactorial m * (fixed h).card.descFactorial 2 *
      (n - (OrbitGreedy.short h).card - 25*m)^m ≤ Fintype.card (Data h x m d) := by
  have h₀ : (n - (OrbitGreedy.short h).card - 25*m)^d ≤ (assignments h d).card :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (card_assignments _ _)
  have h₁ : (n - (OrbitGreedy.short h).card - 25*m)^(d+1) ≤ (assignments h (d+1)).card :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (card_assignments _ _)
  unfold Data
  rw [Fintype.card_prod, card_labels]
  have C (c : Bool) : Fintype.card (Choices h d c) =
      (fixed h).card.descFactorial (loops c) * (assignments h (edges d c)).card := by
    unfold Choices Source
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_coe]
  rw [Fintype.card_prod, C, C]
  change _ ≤ _ * (((fixed h).card.descFactorial 2 * (assignments h d).card) *
    (1 * (assignments h (d+1)).card))
  rw [one_mul]
  have e : (n - (OrbitGreedy.short h).card - 25*m)^m =
      (n - (OrbitGreedy.short h).card - 25*m)^d *
      (n - (OrbitGreedy.short h).card - 25*m)^(d+1) := by
    rw [← pow_add, show d+(d+1) = m by omega]
  rw [e]
  simp only [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₀ h₁))

def lower (h : Perm (Fin n)) (m : ℕ) : ℝ :=
  (((n-1).descFactorial m * (fixed h).card.descFactorial 2 *
      (n - (OrbitGreedy.short h).card - 25*m)^m : ℕ) : ℝ) *
    (n.descFactorial (m+1) : ℝ)⁻¹ * (n.descFactorial (m+1) : ℝ)⁻¹

private theorem uniform_of_length (h : Perm (Fin n)) (x : Fin n) (j : ℕ)
    (len : (expand j false).length = 2*d + 1)
    (hn : (expand j false).length + 1 + 2 ≤ n) :
    lower h (expand j false).length ≤ uniform (fun G => goodRaw h G j x) := by
  let m := (expand j false).length
  let p : Data h x m d → Babai.Alt.Tuples n (m+1) := fun z => labels x z.1
  let u : Data h x m d → Babai.Alt.Tuples n (m+1) × Babai.Alt.Tuples n (m+1) :=
    fun z => (target h len false z.2.1, target h len true z.2.2)
  have path (G : Pair n) (z : Data h x m d) (e : cell (p z) (p z) (u z) G) :
      Path (G.1⁻¹ * h * G.1) (G.2⁻¹ * h * G.2) (expand j false) (p z) :=
    realize (len := len) (u := z.2.1) (v := z.2.2) (expand_alternates j false) e
  have cover (G : Pair n) (z : Data h x m d) (e : cell (p z) (p z) (u z) G) :
      goodRaw h G j x := ⟨p z, rfl, path G z e⟩
  have unique (G : Pair n) (z z' : Data h x m d)
      (e : cell (p z) (p z) (u z) G) (e' : cell (p z') (p z') (u z') G) : z = z' := by
    have eq : p z = p z' := (path G z e).unique (path G z' e') rfl
    apply Prod.ext (labels_injective x m eq)
    rw [eq] at e
    apply Prod.ext
    · exact target_injective h len false (Function.Embedding.ext fun i =>
        (e.1 i).symm.trans (e'.1 i))
    · exact target_injective h len true (Function.Embedding.ext fun i =>
        (e.2 i).symm.trans (e'.2 i))
  apply le_trans _ (OrbitExpose.uniform_lower _ p u cover unique hn)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_data h x len)) (by positivity)) (by positivity)

/-- Uniform lower probability of the specified fresh candidate, with
an explicit finite correction for all forbidden preimages. -/
theorem uniform_lower (h : Perm (Fin n)) (x : Fin n) (j : ℕ)
    (hn : (expand j false).length + 1 + 2 ≤ n) :
    lower h (expand j false).length ≤ uniform (fun G => goodRaw h G j x) := by
  apply uniform_of_length (d := 2^j - 1) h x j _ hn
  have he := expand_length j false
  omega

/-! The upper bound stores only the initial preimage of each edge.
Alternation guarantees that the other preimages are recovered. -/

abbrev Images (n m : ℕ) := Babai.Alt.Tuples n (m+1) × Babai.Alt.Tuples n (m+1)

def imageAt (v : Images n m) (c : Bool) := if c then v.2 else v.1

def compatible (h : Perm (Fin n)) (w : List Letter) (v : Images n w.length) : Prop :=
  h (v.1 0) = v.1 0 ∧ h (v.1 (Fin.last w.length)) = v.1 (Fin.last w.length) ∧
    ∀ i, signed h (w.get i).2 (imageAt v (w.get i).1 i.castSucc) =
      imageAt v (w.get i).1 i.succ

open Classical
def possible (h : Perm (Fin n)) (w : List Letter) :=
  univ.filter (compatible h w)

def edgeCode (w : List Letter) (v : Images n w.length) (i : Fin w.length) : Fin n :=
  imageAt v (w.get i).1 i.castSucc

def pins (m : ℕ) (i : Fin 2) : Fin (m+1) := if i.val = 0 then 0 else Fin.last m

def pinsCode (h : Perm (Fin n)) (w : List Letter) (hm : 0 < w.length)
    (v : ↥(possible h w)) : Fin 2 ↪ ↥(fixed h) where
  toFun i := ⟨v.val.1 (pins w.length i), mem_filter.mpr ⟨mem_univ _, by
    have hv := (mem_filter.mp v.property).2
    unfold pins
    split
    · exact hv.1
    · exact hv.2.1⟩⟩
  inj' := by
    intro i j e
    have eq := congrArg Fin.val (v.val.1.injective (congrArg Subtype.val e))
    apply Fin.ext
    change (pins w.length i).val = (pins w.length j).val at eq
    fin_cases i <;> fin_cases j <;> simp [pins, hm.ne', Ne.symm hm.ne'] at eq ⊢

theorem images_injective (h : Perm (Fin n)) (alt : Alternates true w false)
    (hm : 0 < w.length) :
    Function.Injective (fun v : ↥(possible h w) => (pinsCode h w hm v, edgeCode w v.val)) := by
  intro u v he
  have hu := (mem_filter.mp u.property).2
  have hv := (mem_filter.mp v.property).2
  have hp : pinsCode h w hm u = pinsCode h w hm v := congrArg Prod.fst he
  have hq : edgeCode w u.val = edgeCode w v.val := congrArg Prod.snd he
  have byColour (c : Bool) (t : Fin (w.length+1)) :
      imageAt u.val c t = imageAt v.val c t := by
    rcases incident alt (Function.Embedding.refl _) c t with
      ⟨rfl, hf⟩ | ⟨i, hi, ends⟩
    · change t = 0 ∨ t = Fin.last w.length at hf
      rcases hf with rfl | rfl
      · exact congrArg (fun q : Fin 2 ↪ ↥(fixed h) => (q 0 : Fin n)) hp
      · exact congrArg (fun q : Fin 2 ↪ ↥(fixed h) => (q 1 : Fin n)) hp
    · rw [← hi]
      change t = i.castSucc ∨ t = i.succ at ends
      rcases ends with rfl | rfl
      · exact congrFun hq i
      · rw [← hu.2.2 i, ← hv.2.2 i]
        exact congrArg (signed h (w.get i).2) (congrFun hq i)
  exact Subtype.ext (Prod.ext (Function.Embedding.ext (byColour false))
    (Function.Embedding.ext (byColour true)))

theorem card_possible (h : Perm (Fin n)) (alt : Alternates true w false)
    (hm : 0 < w.length) :
    (possible h w).card ≤ (fixed h).card.descFactorial 2 * n^w.length := by
  have e := Fintype.card_le_of_injective _ (images_injective h alt hm)
  simpa using e

theorem exists_labels (x : Fin n) (Q : Fin (m+1) ↪ Fin n) (h₀ : Q 0 = x) :
    ∃ t : Labels x m, labels x t = Q := by
  let t : Labels x m :=
    ⟨fun i => ⟨Q i.succ, fun e => Fin.succ_ne_zero i (Q.injective (e.trans h₀.symm))⟩,
      fun i j e => Fin.succ_injective _ (Q.injective (congrArg Subtype.val e))⟩
  refine ⟨t, ?_⟩
  apply Function.Embedding.ext
  intro i
  cases i using Fin.cases
  · exact h₀.symm
  · rfl

theorem compatible_images (h : Perm (Fin n)) (G : Pair n)
    (path : Path (G.1⁻¹ * h * G.1) (G.2⁻¹ * h * G.2) w P) :
    (P.trans G.1.toEmbedding, P.trans G.2.toEmbedding) ∈ possible h w := by
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
  · exact G.1.symm_apply_eq.mp path.start
  · exact G.1.symm_apply_eq.mp path.finish
  intro i
  have e := path.step i
  unfold act at e
  unfold imageAt
  cases hi : (w.get i).1
  · rw [hi] at e
    exact (signed_transport G.1 h _ _).symm.trans (congrArg G.1 e)
  · rw [hi] at e
    exact (signed_transport G.2 h _ _).symm.trans (congrArg G.2 e)

def upper (h : Perm (Fin n)) (m : ℕ) : ℝ :=
  (((n-1).descFactorial m * (fixed h).card.descFactorial 2 * n^m : ℕ) : ℝ) *
    (n.descFactorial (m+1) : ℝ)⁻¹ * (n.descFactorial (m+1) : ℝ)⁻¹

/-- The upper probability bound counts one initial preimage per edge. -/
theorem uniform_upper (h : Perm (Fin n)) (x : Fin n) (j : ℕ)
    (hn : (expand j false).length + 1 + 2 ≤ n) :
    uniform (fun G => goodRaw h G j x) ≤ upper h (expand j false).length := by
  let v := expand j false
  let I := Labels x v.length × ↥(possible h v)
  let p : I → Babai.Alt.Tuples n (v.length+1) := fun i => labels x i.1
  let u : I → Images n v.length := fun i => i.2.val
  have cover (G : Pair n) (hg : goodRaw h G j x) : ∃ i, cell (p i) (p i) (u i) G := by
    obtain ⟨Q, h₀, path⟩ := hg
    obtain ⟨t, rfl⟩ := exists_labels x Q h₀
    exact ⟨⟨t, ⟨_, compatible_images h G path⟩⟩, fun _ => rfl, fun _ => rfl⟩
  have hm : 0 < v.length := by
    have := expand_length j false
    unfold v
    omega
  have cap : Fintype.card I ≤ (n-1).descFactorial v.length * (fixed h).card.descFactorial 2 *
      n^v.length := by
    unfold I
    rw [Fintype.card_prod, card_labels, Fintype.card_coe, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (card_possible h (expand_alternates j false) hm)
  apply (OrbitExpose.uniform_upper _ p u cover hn).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr cap) (by positivity)) (by positivity)


end
end Six.OrbitFreshCount
