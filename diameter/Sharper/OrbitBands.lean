import OrbitVolume

/-! Select a range for the number of fixed letters. Each certificate
checks simultaneously how many letters survive and how many are lost. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.OrbitBands
open Classical Babai.Alt.Nest
variable {n a b z : ℕ} {q f : ℝ}

def Fits (a b z : ℕ) : Prop :=
  ∃ c d m w p : ℕ, 804 ≤ a ∧ a ≤ 1000 ∧ 20 ≤ b ∧ 411 ≤ c ∧ c+2001 ≤ 3*a ∧
    1 ≤ d ∧ d+12 ≤ 3*b ∧ 214 ≤ p ∧ p+(m+1)*(1001-a) ≤ c ∧
    6*w+1 ≤ OrbitRun.climb d b (m+1) ∧ 20 ≤ z ∧ z ≤ 200 ∧ z ≤ 2*w ∧ z+1004 ≤ p+a

def Covered (n : ℕ) (q f : ℝ) (z : ℕ) : Prop :=
  ∃ a b : ℕ, q^a ≤ f ∧ f*q^b ≤ (n:ℝ) ∧ Fits a b z

lemma band (t : Size n q) (lo : q^a ≤ f) (hi : f ≤ q^(1000-b))
    (hb : b ≤ 1000) (h : Fits a b z) : Covered n q f z := by
  refine ⟨a,b,lo,?_,h⟩
  apply (mul_le_mul_of_nonneg_right hi (pow_pos t.pos b).le).trans
  rw [← pow_add,Nat.sub_add_cancel hb,t.total]

theorem cover168 (t : Size n q) (lo : q^835 ≤ f) (hi : f ≤ q^955) :
    Covered n q f 168 := by
  by_cases h : f ≤ q^870
  · exact band (b:=130) t lo h (by decide) ⟨504,378,0,84,337,by decide⟩
  have lo := le_of_not_ge h
  by_cases h : f ≤ q^896
  · exact band (b:=104) t lo h (by decide) ⟨609,300,1,84,302,by decide⟩
  have lo := le_of_not_ge h
  by_cases h : f ≤ q^913
  · exact band (b:=87) t lo h (by decide) ⟨687,249,2,84,276,by decide⟩
  have lo := le_of_not_ge h
  by_cases h : f ≤ q^934
  · exact band (b:=66) t lo h (by decide) ⟨738,186,4,84,259,by decide⟩
  have lo := le_of_not_ge h
  by_cases h : f ≤ q^952
  · exact band (b:=48) t lo h (by decide) ⟨801,132,7,84,238,by decide⟩
  have lo := le_of_not_ge h
  have h := hi.trans (pow_le_pow_right₀ t.one (by decide : 955 ≤ 964))
  exact band (b:=36) t lo h (by decide) ⟨855,96,11,84,220,by decide⟩


theorem cover92 (t : Size n q) (lo : q^820 ≤ f) (hi : f ≤ q^955) :
    Covered n q f 92 := by
  by_cases h : f ≤ q^927
  · exact band (b:=73) t lo h (by decide) ⟨459,207,0,46,276,by decide⟩
  have lo := le_of_not_ge h
  have h := hi.trans (pow_le_pow_right₀ t.one (by decide : 955 ≤ 970))
  exact band (b:=30) t lo h (by decide) ⟨780,78,6,46,214,by decide⟩

end Diameter250.Faster.Independent.OrbitBands
end
