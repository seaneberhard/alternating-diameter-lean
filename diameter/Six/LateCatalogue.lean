import Six.CycleCatalogue
import Six.OrbitJumps
import Six.LatePayment
import Six.NestBudget
import Six.RouteBudget

/-! The two collision counts with up to twice n^0.0748 copies, using
the twelve-power bound for positive excess. -/

noncomputable section
open Classical Finset Equiv Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.LateCatalogue
open NestPattern NestCatalogue NestKernel NestCodes NestPass NestGraph

def Branch : Prop :=
  ∀ {q r : ℕ} [NeZero q] (s : Script q), 1 ≤ r → r ≤ 2 →
    (∀ i, ¬s.unit i → i = 0 ∨ i.val=q/2) →
    ∀ b : ℕ, 0 < b → ∀ T : Finset (Pattern r q),
      (∀ D ∈ T, Realised s D ∧ excess s D = b) → T.card ≤ (8*q)^(12*b)

variable {n m q t Q i e k : ℕ} {ε : ℝ} {X : Type}

def rate (n Q : ℕ) : ℝ := (8*(Q:ℝ))^12 / n

def bill (n i Q : ℕ) (u v : Signs m) : ℝ :=
  1 + 2 * rate n Q + (if NestSym.Bad i u v then 2*(Q:ℝ)^2 else 0)

lemma bill_nonneg (u v : Signs m) : 0 ≤ bill n i Q u v := by
  unfold bill rate
  split <;> positivity

lemma bound (br : Branch) [NeZero q] (s : Script q) (h : Perm (Fin n)) {r : ℕ}
    (units : ∀ i, ¬s.unit i → i = 0 ∨ i.val=q/2) (hr : 1 ≤ r) (hr' : r ≤ 2) (hn : 1 ≤ n) (hq : q ≤ Q)
    (len : 2*Q ≤ t) (dist : ((2*Q:ℕ):ℝ)^2 ≤ ε * n)
    (cap : rate n Q ≤ 1/2)
    {u v : Signs m} (hs : s.Bad → NestSym.Bad i u v)
    (Z : A n × A n → Finset X) (hz : Tours s h r Z) :
    ∃ c : Code h t ε Z, cost c ≤ bill n i Q u v := by
  have top := Nat.mul_le_mul hr' hq
  have high : (q:ℝ) ≤ Q := Nat.cast_le.mpr hq
  have le : (8*(q:ℝ))^12 / n ≤ rate n Q := by unfold rate; gcongr

  obtain ⟨c,hc⟩ := CycleCatalogue.catalogue s h hr hr' hn (top.trans len)
    ((pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr top) 2).trans dist)
    (le.trans cap) (br s hr hr' units) Z hz
  refine ⟨c,hc.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left le (by norm_num))) ?_)⟩
  by_cases hb : s.Bad
  · rw [ite_eq_left hb,ite_eq_left (hs hb)]
    gcongr
  · rw [ite_eq_right hb]
    split <;> positivity

lemma encode (br : Branch) (h : Perm (Fin n)) (hn : 1 ≤ n)
    (len : 2*Q ≤ t) (dist : ((2*Q:ℕ):ℝ)^2 ≤ ε * n)
    (cap : rate n Q ≤ 1/2) (high : 2*(m+1)*2^i ≤ Q)
    (u v : Signs m) (ne : u ≠ v) :
    (∃ c : Code h t ε (meeting h i u v), cost c ≤ bill n i Q u v) ∧
    (∃ c : Code h t ε (fun g => (meeting h i u v g).offDiag), cost c ≤ bill n i Q u v) := by
  rcases NestTour.sign_plan (X:=Fin n) i true (signs u) (signs v)
    (by simp) (fun e => ne (signs_injective m e)) with
    ⟨_,_,_,_,_,impossible⟩|⟨p,z,b,c,a,d,h',hu,hv,q,hq,nz,short,walk⟩
  · have none (g) (x) : x ∉ meeting h i u v g :=
      fun hmem => impossible (conj h left g) (conj h right g) x (mem_filter.mp hmem).2
    have none' (g) (x) : x ∉ (meeting h i u v g).offDiag :=
      fun hm => none g _ (mem_offDiag.mp hm).1

    obtain ⟨x,hx⟩ := NestCatalogue.empty (t:=t) (ε:=ε) h _ none
    obtain ⟨y,hy⟩ := NestCatalogue.empty (t:=t) (ε:=ε) h _ none'
    exact ⟨⟨x,hx.le.trans (bill_nonneg u v)⟩,⟨y,hy.le.trans (bill_nonneg u v)⟩⟩
  · rw [signs_length] at short
    let s := NestTour.script i (NestChain.nextColour true p.length) b c a d h' hq
    have hs : s.Bad → NestSym.Bad i u v := fun bad => NestSym.bad_of_split hu hv bad
    have hz : Reindex s h (meeting h i u v) := by
      intro g
      obtain ⟨σ,start⟩ := walk (conj h left g) (conj h right g)
      exact ⟨σ,fun x hx => start x (mem_filter.mp hx).2⟩
    have hu' : ∀ r, ¬ s.unit r → r = 0 ∨ r.val=q/2 :=
      OrbitJumps.only i _ _ _ _ _ h' hq
    exact ⟨bound br s h hu' (by decide) (by decide) hn (short.trans high) len dist cap hs _
             (single s h hz),
           bound br s h hu' (by decide) (by decide) hn (short.trans high) len dist cap hs _
             (pair s h hz)⟩

theorem at_level (br : Branch) (hn : Room n) (a : A n) (he : (2:ℝ)^e ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (hi : i ≤ e) :
    RouteBudget.Count a.val (RouteDirty.size n e) ((n:ℝ)^(-0.5:ℝ)) (meeting (m:=RoutePrices.blocks n) a.val i) ∧
    RouteBudget.Count a.val (RouteDirty.size n e) ((n:ℝ)^(-0.5:ℝ))
      (fun u v : Signs (RoutePrices.blocks n) => fun g => (meeting a.val i u v g).offDiag) := by
  let m := RoutePrices.blocks n
  let Q := 2*(m+1)*2^e
  obtain ⟨len,dist,cap,slack⟩ := LatePayment.pay hn he m Q rfl rfl
  have high : 2*(m+1)*2^i ≤ Q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)
  have price : distinctCost (m:=m) (bill n i Q) ≤ 1 + (n:ℝ)^(-0.03:ℝ) / 8 := by
    have le : 2*m*2^i ≤ Q := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ m))).trans high
    refine (NestBudget.price i m Q le (rate n Q) (by unfold rate; positivity)).trans ?_
    unfold rate
    have nn : 0 ≤ (n:ℝ)^(-0.03:ℝ) := by positivity
    linarith only [slack,nn]
  have both := encode br a.val (show 1 ≤ n from Nat.one_le_cast.mp hn.one.le)
    len dist cap high
  exact ⟨⟨bill n i Q,fun u v ne => (both u v ne).1,price⟩,
    ⟨bill n i Q,fun u v ne => (both u v ne).2,price⟩⟩



theorem counts (br : Branch) (hn : Room n) {h : ℕ} (w : A n) (P : _root_.Law (A n))
    (he : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (mix : (RouteExitTuple.asMean P).Mixes (Tuples n (RouteDirty.size n h)) (n:ℝ)⁻¹) :
    RouteMeet.Counts w P h :=
  RouteBudget.of_codes hn (RouteDirty.fits hn he) mix
    (fun _ hi => (at_level br hn w he hi).1) (fun _ hi => (at_level br hn w he hi).2)

end Six.LateCatalogue
#print axioms Six.LateCatalogue.counts
