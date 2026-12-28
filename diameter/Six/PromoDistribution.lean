import Six.PromoRetention

/-! The full conditional insertion rule gives the kernels in the shift
estimate, paper.tex 1966–1988 and 3044–3054. -/

noncomputable section

namespace Six.PromoDistribution
open Finset PromoDecoder PromoInsert PromoShift CyclePredict

set_option maxHeartbeats 180000
variable {α β : Type*} {m d : ℕ}
variable [Fintype α] [DecidableEq α] [DecidableEq β]

/-- The rule for a proposed letter may use any placeholder at the unknown
position. Its conditional distribution therefore sums to one. -/
theorem query_placeholder (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (g : β → β) (s : History m α β)
    (hm : s.1 ≤ m) (y : β) (x x₀ : α) :
    let v := window pick s (x₀,y)
    query e B N pick id g s (x,y) =
      predict (candidates (restrictions e B) (fun i => g (v i).2))
        (fun i => (v i).1) (1/N) (Fin.last s.1) x := by
  intro v
  have he : (fun i => g (window pick s (x,y) i).2) = fun i => g (v i).2 := by
    funext i
    dsimp only [v, window]
    split <;> rfl
  have hp (j : Fin (s.1+1)) (hj : j ≠ Fin.last s.1) :
      (window pick s (x,y) j).1 = (v j).1 := by
    have hlt : j.val < s.1 := by
      have he' : j.val ≠ s.1 := fun h => hj (Fin.ext h)
      omega
    simp only [v, window, hlt, hlt.trans_le hm, and_self, dite_true]
  dsimp only [query, id]
  rw [he]
  exact predict_congr hp _ _ _

theorem query_sum [Nonempty α] (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (g : β → β) (s : History m α β)
    (hs : s.1 ≤ m) (y : β) :
    ∑ x, query e B N pick id g s (x,y) = 1 := by
  let x₀ := Classical.arbitrary α
  exact (sum_congr rfl (fun x _ => query_placeholder e B N pick g s hs y x x₀)).trans
    (sum_predict _ _ _ _)

/-- An unshifted history and word. The length may be that of a wide or a
narrow test. -/
structure Rule (α β : Type*) (m : ℕ) where
  g : β → β
  pick : Round α β → Letter α β
  hist : History m α β
  valid : hist.1 ≤ m

def shiftLetter (σ : Equiv.Perm α) (τ : Equiv.Perm β) : Equiv.Perm (Letter α β) :=
  Equiv.prodCongr σ τ

def shiftRound (σ : Equiv.Perm α) (τ : Equiv.Perm β) : Equiv.Perm (Round α β) :=
  Equiv.prodCongr (shiftLetter σ τ) (shiftLetter σ τ)

def unshift (pick : Round α β → Letter α β) (σ : Equiv.Perm α) (τ : Equiv.Perm β) :=
  fun r => (shiftLetter σ τ).symm (pick (shiftRound σ τ r))

abbrev back (σ : Equiv.Perm α) (τ : Equiv.Perm β) (s : History m α β) : History m α β :=
  (s.1, (shiftRound σ τ).symm ∘ s.2)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
lemma window_back (pick : Round α β → Letter α β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (s : History m α β) (a : Letter α β) :
    window (unshift pick σ τ) (back σ τ s) a =
      (shiftLetter σ τ).symm ∘ window pick s (shiftLetter σ τ a) := by
  funext i
  simp only [window, unshift, back, Function.comp_apply]
  split <;> simp

/-- Covariance of the smoothed prediction on a shifted training list. The
unshift operation fixes both projections, which are the actual two tests. -/
theorem query_back (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) (L : Rule α β m) (a : Letter α β) :
    query e B N (unshift L.pick σ τ) σ (L.g ∘ τ) (back σ τ L.hist) a =
      query e B N L.pick id L.g L.hist (shiftLetter σ τ a) := by
  unfold query
  rw [window_back]
  simp [shiftLetter, back]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
@[simp] lemma unshift_first (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    unshift Prod.fst σ τ = Prod.fst := by
  funext r
  exact (shiftLetter σ τ).symm_apply_apply r.1

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
@[simp] lemma unshift_second (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    unshift Prod.snd σ τ = Prod.snd := by
  funext r
  exact (shiftLetter σ τ).symm_apply_apply r.2

variable [Fintype β] {u : Equiv.Perm β} [Nonempty (colour u d)]

/-- A conditional distribution on the exact period class, extended by zero. -/
def kernel (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) {N : ℝ} (hN : 1 < N)
    (L : Rule (colour u d) β m) : Kernel u d where
  p y x := if h : x ∈ colour u d then query e B N L.pick id L.g L.hist (⟨x,h⟩,y) else 0
  nonneg y x := by
    split
    · exact (query_pos _ _ hN _ _ _ _ _).le
    · exact le_rfl
  mass y := by
    let f (x : β) := if h : x ∈ colour u d then
      query e B N L.pick id L.g L.hist (⟨x,h⟩,y) else 0
    change ∑ x, f x = 1
    rw [← sum_subset (subset_univ (colour u d)) (fun x _ hx => by unfold f; simp only [hx, dite_false]),
      ← sum_coe_sort]
    refine (sum_congr rfl ?_).trans (query_sum e B N L.pick L.g L.hist L.valid y)
    intro x _
    unfold f
    simp only [x.property, dite_true]
  support _ _ hx := by simp only [hx, dite_false]

theorem kernel_at (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) {N : ℝ}
    (hN : 1 < N) (L : Rule (colour u d) β m) (x : colour u d) (y : β) :
    (kernel e B hN L).p y x = query e B N L.pick id L.g L.hist (x,y) := by
  dsimp only [kernel]
  simp only [x.property, dite_true]

variable {D : ℕ}

/-- The test on shifted-back data. -/
def shifted (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (τ : Fin D → Equiv.Perm (colour u d)) (L : Rule (colour u d) β m)
    (s : Fin D) (a : Letter (colour u d) β) : ℝ :=
  query e B N (unshift L.pick (τ s) (u ^ s.val)) (τ s) (L.g ∘ (u ^ s.val : Equiv.Perm β))
    (back (τ s) (u ^ s.val) L.hist) a

theorem shifted_kernel (e : (colour u d) ↪ β) (B : Finset (Equiv.Perm β)) {N : ℝ}
    (hN : 1 < N) (τ : Fin D → Equiv.Perm (colour u d))
    (hτ : ∀ s x, (τ s x).val = (u ^ s.val) x)
    (L : Rule (colour u d) β m) (s : Fin D) (x : colour u d) (y : β) :
    shifted e B N τ L s (x,y) = (kernel e B hN L).p ((u ^ s.val) y) ((u ^ s.val) x) := by
  rw [shifted, query_back, ← hτ s x, kernel_at]
  rfl

end Six.PromoDistribution
