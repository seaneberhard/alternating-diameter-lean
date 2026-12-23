import Improved.Recovery
import Improved.Window

/-!
# A short family of powers at exponent 50

Use the small cover to choose the discarded cycles and the marking
threshold m / 50 to bound the light relation. All the powers charged
to the family have exponent at most n^50. The additional cost n^10 is
the existing preprocessing step for sparse periods.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {S : Finset (A n)} {r : ℝ}
variable {B U : Finset (A n)} {μ : Babai.Law B} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

variable {N : ℕ}

lemma heavy_eq (w : A n) (m : ℕ) : heavy w 1000000 (20000*m) = heavy w 50 m := by
  ext x
  simp only [heavy,mem_filter]
  exact and_congr_right fun _ => by omega

theorem compress (f : Family w N m) (hB : ShortPowers S r w N)
    (hr : 0 ≤ r) (hsep : Tight S (14*r))
    (hcap : n^50 ≤ N) (hs : 5*(shortCycles w t).card ≤ 4*n)
    (h : Draw μ m t q) (hμ : B ⊆ ball S r) :
    ThinCentralizer S w r := by
  obtain ⟨j,hj,hj',he⟩ := f.witness
  let U := commuters S (6*r) w
  let F := conjugates S r (w^j)
  have hU : U ⊆ ball S (6*r) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ d ∈ U, d*w = w*d := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (3*r) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [show 3*r = r+2*r by ring]
    exact conjugate_length hr hr (hB _ hj hj') hv
  have hf : ∀ u ∈ F, (fixed u).card = m := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact (fixed_conjugate v _).trans he
  have hh : (heavy w 1000000 (20000*m)).card ≤ m := by
    rw [heavy_eq]
    exact f.few_heavy (by have := h.trial.room.size;omega) (by decide : 0 < 50) hcap
  have hmul := h.compact hμ (hsep.mono (by linarith)) hr hU hc hF hf hh hs
  have ht := conjugates_card S hr (w^j)
  have hn : 0 < n := by have := h.trial.room.size;omega
  have hiso := (hsep.separated hn).isolated hn (by linarith only [h.trial.room.long])
  rw [f.sparse.commuters_eq hiso hr hB hj hj'] at ht
  exact (Nat.mul_le_mul_left U.card ht).trans hmul

lemma masked (f : Family w N m) (hN : n^50 ≤ N) (hn : Room n)
    (hr : 0 ≤ r) (hB : ShortPowers S r w N) (h : Level S r (start n))
    (sep : Tight S (14*r)) : ThinCentralizer S w r := by
  obtain ⟨a,ha,ha',he⟩ := f.witness
  have mm := (sep _ (ball_mono (by linarith : r ≤ 14*r) (hB a ha ha'))
    (f.nontriv a ha ha')).le
  rw [he] at mm
  obtain ⟨t,q,sc⟩ := trial hn f.root_le mm
  obtain ⟨μ,hm⟩ := draw h sc
  exact compress f hB hr sep hN (few_short sc f hN) hm (Subset.refl _)

theorem narrow {K : ℕ} {R : ℝ} (hK : 50 ≤ K) (room : Room n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ R) (h : Level S R (start n)) :
    ∃ w m, Narrow S ((n:ℝ)^(K+10)*R) K w m := by
  have large : 10^8 ≤ log (n:ℝ) := by linarith only [room.long]
  have hn : 0 < n := by have := room.size;omega
  have hk : 1 ≤ K := by omega
  have cap : n^50 ≤ n^K := Nat.pow_le_pow_right hn hK
  have init : R ≤ (n:ℝ)^(K+10)*R :=
    le_mul_of_one_le_left hr (one_le_pow₀ (Nat.one_le_cast.mpr hn))
  obtain ⟨w,m,f,pow⟩ := choose_family hk hn hL hr h
  refine ⟨w,m,f,pow,f.root_le,?_,?_⟩
  · intro r hs sep t T d hd hd'
    have r0 := hr.trans (init.trans hs)
    have ht := masked f cap room (by positivity : 0 ≤ 2*r)
      (pow.mono (by linarith)) (h.radius (by linarith)) (sep.mono (by linarith))
    exact f.images (pow.mono hs) r0 (((sep.mono (by linarith)).separated hn).isolated hn large) ht T hd hd'
  intro r hs sep k hk' small lev
  have r0 := hr.trans (init.trans hs)
  have ht := masked f cap room r0 (pow.mono hs) (h.radius (init.trans hs))
    (sep.mono (by linarith))
  exact f.increment (pow.mono hs) r0 (((sep.mono (by linarith)).separated hn).isolated hn large)
    ht (by linarith) hk' small lev
end Diameter250.Code

namespace Diameter250
open Filter

theorem powers_50 : ∀ᶠ n : ℕ in atTop, Powers n 50 := by
  filter_upwards [eventually_room] with n hn
  intro S R hr lev
  exact Code.narrow le_rfl hn (by push_cast; linarith only [hn.L]) hr lev

end Diameter250
