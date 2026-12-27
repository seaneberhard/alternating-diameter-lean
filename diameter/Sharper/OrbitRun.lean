import OrbitGrow
import OrbitFinish
import Thirteen.Lift

/-! Iterate the additional conjugates at a common radius. The last
conjugate also supplies the short ordered-pair paths. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.OrbitRun
open Classical Babai.Alt.Nest Diameter250.XIII

variable {n a b c d m p w : ℕ} {q r s R : ℝ} {S : Finset (A n)} {g : A n}

def climb (d b : ℕ) : ℕ → ℕ
  | 0 => d
  | i+1 => climb d b i + min (climb d b i) b - 1

private lemma positive (hd : 1 ≤ d) (hb : 10 ≤ b) (m : ℕ) :
    1 ≤ climb d b m := by
  induction m with
  | zero => exact hd
  | succ i ih => rw [climb]; omega

private lemma next_cost (hd : 1 ≤ d) (hb : 10 ≤ b) (m : ℕ) :
    climb d b (m+1) + 1 ≤ climb d b m + min (climb d b m) b := by
  have := positive hd hb m
  rw [climb]
  omega

private lemma iterate (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (start n)) (hg : g ∈ ball S s) (hR : s+2*r ≤ R)
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ)*q^b ≤ (n:ℝ))
    (hb : 10 ≤ b) (top : a ≤ 1000) (hp : 14 ≤ p)
    (loss : p+m*(1001-a) ≤ c) (hd : 1 ≤ d) (seed : OrbitGrow.Seed S R q c d) :
    OrbitGrow.Seed S R q p (climb d b m) := by
  induction m generalizing p with
  | zero =>
    obtain ⟨B,hB,F,x,y,hf,sz,xy,hub,hc⟩ := seed
    simp only [zero_mul,add_zero] at loss
    exact ⟨B,hB,F,x,y,hf,(pow_le_pow_right₀ t.one loss).trans sz,xy,hub,hc⟩
  | succ i ih =>
    rw [Nat.succ_mul] at loss
    have prev := ih (p:=p+(1001-a)) (by omega) (by omega)
    exact OrbitGrow.grow (c:=p+(1001-a)) t hr hs level hg hR lo hi hp (by omega) (next_cost hd hb i) prev

private lemma dense_of_loss {D : Finset (Fin n)} (t : Size n q) (cost : 6*w+1 ≤ d)
    (small : (Dᶜ.card:ℝ)*q^d ≤ (n:ℝ)) : DenseSet D (q^w) := by
  have charge : q^(w*6) < q^d := pow_lt_pow_right₀
    (by linarith only [t.big] : 1 < q) (by omega)
  have missed : (Dᶜ.card:ℝ) < (n:ℝ)/q^(w*6) :=
    ((le_div_iff₀ (pow_pos t.pos d)).mpr small).trans_lt
      (div_lt_div_of_pos_left t.large.pos (pow_pos t.pos _) charge)
  have total : (D.card:ℝ) + Dᶜ.card = n := by
    exact_mod_cast (show D.card + Dᶜ.card = n by
      rw [card_add_card_compl, Fintype.card_fin])
  unfold DenseSet
  rw [← pow_mul]
  rw [div_eq_mul_inv] at missed
  linarith only [total,missed]

private lemma transitive_pairs {B : Finset (A n)} {x : Fin n} (p : PairReach B x q) :
    double (gen B) x := by
  intro a ha b hb ne c hc d hd cd
  obtain ⟨u,hu,h,c'⟩ := p a ha b hb ne c hc d hd cd
  obtain ⟨v,_,rfl⟩ := lift_ball hu
  exact mem_orb.mpr ⟨v,Prod.ext h c'⟩

/-- Each extra conjugate costs at most 1001−a in the exponent of the common
fixed set. The density exponent is retained separately from the path bound. -/
theorem run (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (level : Level S r (start n)) (hg : g ∈ ball S s) (hR : s+2*r ≤ R)
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ)*q^b ≤ (n:ℝ))
    (ha : 804 ≤ a) (hb : 10 ≤ b) (top : a ≤ 1000) (hp : 214 ≤ p)
    (loss : p+(m+1)*(1001-a) ≤ c) (cost : 6*w+1 ≤ climb d b (m+1))
    (hd : 1 ≤ d) (seed : OrbitGrow.Seed S R q c d) :
    ∃ B F h x, WideBase S R q B F h x ∧ PairReach B x q ∧
      q^p ≤ (F.card:ℝ) ∧ q^(a-2) ≤ ((orb (gen B) x ∩ fixed h).card:ℝ) ∧
      DenseSet (orb (gen B) x) (q^w) := by
  rw [Nat.succ_mul] at loss
  have mid := iterate (c:=c) (p:=p+(1001-a)) (m:=m) t hr hs level hg hR lo hi hb top
    (by omega) (by omega) hd seed
  obtain ⟨B,hB,F,x,y,hf,sz,ne,⟨E,hub⟩,hc⟩ := mid
  have dense := OrbitGrow.hub_dense t hub
  obtain ⟨_,μ,law⟩ := level
  obtain ⟨v,hv,reach,common,active,small⟩ := OrbitFinish.finish (e:=p)
    t law ne hub dense sz lo hi hc ha hb (by omega) (by omega) (next_cost hd hb m)
  let A' := insert (back v g) B
  have sub : gen B ≤ gen A' := Subgroup.closure_mono (fun _ hx => mem_insert_of_mem hx)
  have more := orbit_mono sub x
  have large : q^(a-2) ≤ ((orb (gen A') x ∩ fixed (back v g)).card:ℝ) :=
    active.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter more (Subset.refl _))))
  refine ⟨A',intersect F (fixed g) v,back v g,x,⟨?_,?_,?_,dense.mono more,
    transitive_pairs reach,mem_insert_self _ _,?_,?_⟩,reach,common,large,
    dense_of_loss t cost small⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact ball_mono hR (back_length hr hs hv hg)
    exact hB h
  · intro z hz i hi'
    rcases mem_insert.mp hz with rfl|h
    · exact mem_fixed.mp (back_fixed.mpr (mem_intersect.mp hi').2)
    exact hf z h i (mem_intersect.mp hi').1
  · exact (pow_le_pow_right₀ t.one hp).trans common
  · exact (pow_le_pow_right₀ t.one (show 802 ≤ a-2 by omega)).trans large
  rw [back_card]
  apply le_of_mul_le_mul_right _ (pow_pos t.pos 10)
  rw [← pow_add, show 990+10 = 1000 by decide, t.total]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t.one hb)
    (Nat.cast_nonneg (α:=ℝ) (fixed g).card)).trans hi

end Diameter250.Faster.Independent.OrbitRun
end
