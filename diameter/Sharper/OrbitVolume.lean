import PhaseShift
import PhaseKernel
import OrbitRun

/-! An explicit volume lower bound from a single word and a seed of three
conjugates. All lengths here are in the original generating set. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.OrbitVolume
open Classical Babai.Alt.Nest
variable {n a b c d m p w z : ℕ} {q r : ℝ} {S : Finset (A n)} {g : A n}

lemma fixed_upper (t : Size n q) (hi : ((fixed g).card:ℝ)*q^b ≤ (n:ℝ)) (hb : 10 ≤ b) :
    ((fixed g).card:ℝ) ≤ q^990 := by
  apply le_of_mul_le_mul_right _ (pow_pos t.pos b)
  rw [← pow_add]
  exact hi.trans (t.total ▸ pow_le_pow_right₀ t.one (show 1000 ≤ 990+b by omega))

theorem from_seed (hn : Room n) (t : Size n q) (hr : 0 < r)
    (level : Level S r (start n)) (hg : g ∈ ball S ((1000*log (n:ℝ))^2*r))
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ)*q^b ≤ (n:ℝ))
    (ha : 804 ≤ a) (hb : 10 ≤ b) (top : a ≤ 1000) (hp : 214 ≤ p)
    (loss : p+(m+1)*(1001-a) ≤ c) (cost : 6*w+1 ≤ OrbitRun.climb d b (m+1))
    (hd : 1 ≤ d) (hz : 20 ≤ z) (upper : z ≤ 200) (zw : z ≤ 2*w)
    (budget : z+1004 ≤ p+a)
    (seed : OrbitGrow.Seed S ((1000*log (n:ℝ))^2*r+4*r) q c d) :
    (⌈q^z⌉₊:ℝ)/10 ≤ volume S (q^(3*z+2)*r) := by
  have qp := t.pos
  have unit : 1 ≤ q^z := one_le_pow₀ t.one
  by_cases low : volume S (q^(3*z+2)*r) ≤ q^z
  case neg =>
    linarith only [not_le.mp low,unit,Nat.ceil_lt_add_one (pow_pos qp z).le]
  obtain ⟨B,F,h,x,base,reach,f,active,dense⟩ := OrbitRun.run (m:=m) t hr.le (by positivity)
    level hg (by linarith only [hr]) lo hi ha hb top hp loss cost hd seed
  obtain ⟨U,μ,v,k,short,fix,mem,sub,stay,many,cap⟩ :=
    PhaseKernel.fixed_phase hn t hr hz base reach low active
  have orig := PhaseShift.base (by positivity) dense base.dense k short fix mem sub stay many cap
  exact PhaseShift.volume_step hn t hr level hg
    ((pow_le_pow_right₀ t.one (Nat.sub_le a 2)).trans lo) (fixed_upper t hi hb)
    orig f hp (by omega) hz upper zw (by omega)

end Diameter250.Faster.Independent.OrbitVolume
end
