import Reduction.AgreeDouble

/-! Extract only the image estimate from the common powers construction. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Endgame
open Overlap
variable {n k K m : ℕ} {S : Finset (A n)} {g : A n} {R r C D δ : ℝ}

theorem setup_lists (hK : 10^12 ≤ K) (hn : 0 < n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ R) (h : Level S R (start n)) :
    ∃ w, ∀ r ≥ (n:ℝ)^(K+10)*R, Separated S (36*r) → ListData S r w := by
  have hk : 1 ≤ K := by omega
  have large : 10^8 ≤ log (n:ℝ) := by
    have k' : (10:ℝ)^12 ≤ K := by exact_mod_cast hK
    linarith
  have cap : n^(2*10^11) ≤ n^K := Nat.pow_le_pow_right hn (by omega)
  have init : R ≤ (n:ℝ)^(K+10)*R :=
    le_mul_of_one_le_left hr (one_le_pow₀ (Nat.one_le_cast.mpr hn))
  obtain ⟨w,m,f,pow⟩ := choose_family hk hn hL hr h
  refine ⟨w,?_⟩
  intro r hs sep
  have r0 := hr.trans (init.trans hs)
  have ht := f.masked cap hn large (by positivity : 0 ≤ 2*r)
    (pow.mono (by linarith)) (h.radius (by linarith)) (sep.mono (by linarith))
  refine ⟨fun i hi e => pow.mono hs i hi (e.trans (Nat.pow_le_pow_right hn (by omega : 2 ≤ K))),?_⟩
  intro t T d hd hd'
  refine le_trans ?_ (f.images (pow.mono hs) r0 ((sep.mono (by linarith)).isolated hn large) ht T hd hd')
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (reachable_mono S T (by linarith only [Nat.floor_le r0]))

end Babai.Alt.Endgame
end
