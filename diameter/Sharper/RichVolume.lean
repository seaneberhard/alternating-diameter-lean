import RichSeed
import OrbitBands

/-! Recover volume at a larger radius from the opening law and a
word in a covered range. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.RichVolume
open Classical Babai.Alt.Nest
variable {n z : ℕ} {q r : ℝ} {S : Finset (A n)} {g : A n}

theorem growth (hn : Room n) (t : Size n q) (hconst : SmallPins.constant (10^8) ≤ q)
    (hr : 0 < r) (level : Level S r (start n)) (hg : g ∈ ball S ((1000*log (n:ℝ))^2*r))
    (cover : OrbitBands.Covered n q ((fixed g).card:ℝ) z) :
    (⌈q^z⌉₊:ℝ)/10 ≤ volume S (q^(3*z+2)*r) := by
  obtain ⟨a,b,lo,hi,c,d,m,w,p,ha,top,hb,hc,hac,hd,db,hp,loss,cost,hz,upper,zw,budget⟩ := cover
  apply OrbitVolume.from_seed (m:=m) hn t hr level hg lo hi ha (by omega) top
    hp loss cost hd hz upper zw budget
  exact RichSeed.begin_seed t hr.le (by positivity) level hg (by linarith only [hr])
    ha hc hac lo hi hb db hconst

lemma power (t : Size n q) (j : ℕ) : (n:ℝ)^((j:ℝ)/1000) = q^j := by
  rw [← t.total, ← rpow_natCast_mul t.pos.le]
  push_cast
  rw [show (1000:ℝ)*((j:ℝ)/1000) = j by ring, rpow_natCast]

theorem scaled {u v : ℝ} (hn : Room n) (t : Size n q)
    (hconst : SmallPins.constant (10^8) ≤ q)
    (level : Level S ((n:ℝ)^u) (start n))
    (hg : g ∈ ball S ((1000*log (n:ℝ))^2*((n:ℝ)^u)))
    (cover : OrbitBands.Covered n q ((fixed g).card:ℝ) z)
    (cost : ((3*z+2:ℕ):ℝ)/1000 + u ≤ v) :
    (⌈(n:ℝ)^((z:ℝ)/1000)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^v) := by
  rw [power t z]
  apply (growth hn t hconst (rpow_pos_of_pos hn.pos u) level hg cover).trans
  apply volume_le
  apply ball_mono
  rw [← power t, ← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le cost

end Diameter250.Faster.Independent.RichVolume
end
