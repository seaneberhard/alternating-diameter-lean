import Six.NestTailSingle
import Six.OrbitTailSum

/-! The loss at a candidate in paper.tex, lines 968–977 and 2391.
Use the partition of OrbitTailSum by the first path, its two assignments
and the departure vertex. In each part the next colour is unexposed. -/

noncomputable section
namespace Six.RouteFork
open Finset Equiv Classical Babai.Alt NestChain OrbitExpose OrbitTail
  OrbitExposeTail OrbitFreshPath OrbitTailSplit OrbitTailSum

variable {n i : ℕ} {x : Fin n} {w : Perm (Fin n)}

/-- Fixing the two assignments and the central-colour value at the fork
preserves the branch. The next step uses the opposite colour. -/
theorem stable (r : Labels w i x) :
    OrbitSwap.Stable (branch r) (univ.image r.val.1) r.val.2.2 (!(axis i true)) := by
  obtain ⟨q,hp,hc⟩ := r.property.2
  intro g g' eq e hg
  have hcell := (fork_cell_iff hp hc.1 r.val.2.2 g).mp hg
  apply (fork_cell_iff hp hc.1 r.val.2.2 g').mpr
  have e' (k : Fin (size i)) := eq (r.val.1 k) (mem_image_of_mem _ (mem_univ _))
  rw [Bool.not_not] at e
  exact ⟨⟨fun k => (e' k false).symm.trans (hcell.1.1 k),
    fun k => (e' k true).symm.trans (hcell.1.2 k)⟩, e.symm.trans hcell.2⟩

/-- A safe continuation suffices. The prescribed initial segment is
already retained by the simple candidate path. -/
theorem retained {r : Labels w i x} {g : Pair n} (hg : branch r g) {u : List Letter}
    (safe : NestTailSingle.Safe w (univ.image r.val.1) r.val.2.2 (!(axis i true)) u g) :
    Retained (first w g) (second w g) (initial i ++ u) x := by
  obtain ⟨X,hX,hr,_⟩ := safe
  have hpre := (head_initial (branch_path r hg)).long
  rw [← r.property.1, retained_append]
  refine ⟨hpre, ?_⟩
  change Retained _ _ _ (fork w g i (r.val.1 0))
  rw [hg.2, ← hX]
  exact hr.retained

theorem bound (a : A n) (i : ℕ) (x : Fin n) {u : List Letter} {d : Bool} {M : ℕ} {ε : ℝ}
    (he : 0 ≤ ε) (hm : M < n)
    (loss : ((NestTailSingle.short a.val).card : ℝ) + 4*M ≤ ε * ((n:ℝ)-M))
    (hw : Alternates (!(axis i true)) u d) (size : 2*2^i + u.length ≤ M) :
    uniform (fun g => goodRaw a.val g i x ∧
      ¬ Retained (first a.val g) (second a.val g) (initial i ++ u) x) ≤
      u.length * ε * uniform (OrbitRoots.root a.val i x) := by
  let E := fun g => goodRaw a.val g i x ∧
    ¬ Retained (first a.val g) (second a.val g) (initial i ++ u) x
  change uniform E ≤ u.length * ε * uniform (fun g => goodRaw a.val g i x)
  rw [sum_event a.val i x E (fun _ h => h.1), sum_good, mul_sum]
  refine sum_le_sum fun r _ => ?_
  obtain ⟨q,hp,hc⟩ := r.property.2
  have hz : r.val.2.2 ∉ univ.image r.val.1 := by
    rw [← hc.2]
    simpa only [mem_image, mem_univ, true_and, Set.mem_range] using fork_new hp
  have hs : (univ.image r.val.1).card + u.length ≤ M := by
    rw [card_image_of_injective _ r.val.1.injective, card_univ, Fintype.card_fin,
      OrbitExposeTail.size, expand_length]
    exact size
  refine le_trans (OrbitSlice.uniform_mono ?_) (NestTailSingle.failure a.val he hm loss hw
    (stable r) hz hs)
  rintro g ⟨hg,_,bad⟩
  exact ⟨hg, fun good => bad (retained hg good)⟩

end Six.RouteFork
