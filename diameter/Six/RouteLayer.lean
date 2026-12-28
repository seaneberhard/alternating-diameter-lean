import Six.RouteLeaf
import Six.Assembly

/-!
# Input on the nested letter sets and walk marginals
The selection of the layers remains separate from the routing theorem.
All density, pool, conditioning and leaf costs are deduced here.
See paper.tex 2380–2391, 2397–2415 and 2664–2673.
-/
noncomputable section
namespace Six.RouteLayer
open Real Finset Babai.Alt Diameter250 CostBounds RouteLate RouteRec RouteLeaf RouteWeights
variable {n m i k h : ℕ} {x s u r e d q W σ : ℝ}
  {L : Layers n} {z : OnAlt.Vector n k}

def price (n : ℕ) (s r : ℝ) (i : ℕ) :=
  s * (n:ℝ)^(0.002 + fee r + 0.000015) * 2^i

/-- The sample spaces and words can vary from level to level. The list of
fresh letters and the replacement pool will be constructed during the proof.
Only the fields U, F and g of L are used in these hypotheses. -/
structure Given (L : Layers n) (z : OnAlt.Vector n k) (s r : ℝ) (m h : ℕ) : Prop where
  nest : ∀ i, i < h → L.F i ⊆ L.F (i+1)
  low : ∀ i, i ≤ h → ∀ a, 0 ≤ L.g i a
  avg : ∀ i, i ≤ h → ∑ a, L.g i a ≤ (n:ℝ)*(eta n)^2
  cut : ∀ i, i ≤ h → ∀ a, a ∈ L.U i ↔ L.g i a ≤ eta n
  fresh : ∀ i, i < h → ∃ V : Finset (Fin n), m ≤ V.card ∧ V ⊆ L.U i ∧
    ∀ a ∈ V, a ∈ L.F (i+1)
  walk : ∀ i, i ≤ h → ∃ (I : Type) (_ : Fintype I) (v : Walk I n),
    v.Good L z i (price n s r i)

lemma spare (hn : Room n) : 10^50 ≤ log (n:ℝ)^10 :=
  (show 10^50 ≤ log (n:ℝ) by linarith only [hn.long]).trans
    (le_self_pow₀ (by linarith only [hn.long]) (by decide))

lemma density (hn : Room n) (given : Given L z s r m h) (hi : i ≤ h) :
    cap n * ((L.U i)ᶜ.card:ℝ) ≤ 4*eta n ∧ 3*n ≤ 4*(L.U i).card := by
  have he : 0 < eta n := rpow_pos_of_pos hn.pos _
  have h₁ := hn.power (x := -0.1158) (y := 0) (by norm_num)
  rw [rpow_zero] at h₁
  change log (n:ℝ)^10 * eta n ≤ 1 at h₁
  have small : eta n ≤ 1/4 := by
    linarith only [h₁,mul_le_mul_of_nonneg_right (spare hn) he.le,he]
  have count : ((L.U i)ᶜ.card:ℝ) ≤ (n:ℝ)*eta n := by
    apply le_of_mul_le_mul_right _ he
    rw [mul_assoc, ← sq]
    refine le_trans ?_ (given.avg i hi)
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun a ha => ?_).trans
      (sum_le_univ_sum_of_nonneg (fun j => given.low i hi j))
    exact (lt_of_not_ge (mt (given.cut i hi a).mpr (mem_compl.mp ha))).le
  constructor
  · apply (mul_le_mul_of_nonneg_left count (by unfold cap; positivity)).trans
    unfold cap
    have := hn.pos
    field_simp
    exact le_rfl
  · have hc : (4:ℝ)*(L.U i)ᶜ.card ≤ n := by
      linarith only [count,mul_le_mul_of_nonneg_left small hn.pos.le]
    have hc' : 4*(L.U i)ᶜ.card ≤ n := by exact_mod_cast hc
    rw [card_compl,Fintype.card_fin] at hc'
    omega

lemma weights (v : Row x s u r e d q W σ n) :
    1 ≤ 10^17 * CostRoute.aStar e q ∧ 1 ≤ 10^17 * CostRoute.bStar e q := by
  have hw := v.valid.weights
  have hz : 0.01 ≤ CostRoute.zeta e := by
    unfold CostRoute.zeta
    nlinarith [sq_nonneg (6*(e-0.30)+1)]
  have hq := v.bounds.2.2.2.2
  have hr : 1 ≤ √2 := by norm_num
  constructor
  · linarith only [hw.a_eq, mul_le_mul_of_nonneg_right hq hw.a_pos.le,
      mul_le_mul_of_nonneg_right hr (add_nonneg hw.a_pos.le v.valid.z_pos.le),
      hz,hw.a_pos]
  · linarith only [hw.b_eq,mul_le_mul_of_nonneg_right hq hw.b_pos.le,hz,hw.a_pos,hw.b_pos]

lemma bill (v : Row x s u r e d q W σ n) (i : ℕ) :
    Bound (CostRoute.aStar e q) (CostRoute.bStar e q)
      (leaf n s r * 2^i) (Walk.amounts (price n s r i)) := by
  have hs := zero_le_one.trans v.hs
  have h₁ := v.hn.power (x := 0.002 + fee r + 0.000015)
    (y := 0.002 + fee r + 0.00002) (by linarith)
  have hb : 10^50 * price n s r i ≤ leaf n s r * 2^i := by
    unfold price leaf
    have h₂ := (mul_le_mul_of_nonneg_right (spare v.hn)
      (rpow_pos_of_pos v.hn.pos _).le).trans h₁
    rw [show (10:ℝ)^50 * (s * (n:ℝ)^(0.002 + fee r + 0.000015) * 2^i) =
      s * (10^50 * (n:ℝ)^(0.002 + fee r + 0.000015)) * 2^i by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hs) (by positivity)
  have hp : 0 ≤ price n s r i := by unfold price; positivity
  have hh (a : ℝ) (ha : 0 ≤ a) (hw : 1 ≤ 10^17*a) :
      2*price n s r i ≤ leaf n s r * 2^i * a := by
    linarith only [mul_le_mul_of_nonneg_right hb ha, mul_le_mul_of_nonneg_left hw hp,hp]
  obtain ⟨ha,hb'⟩ := weights v
  refine ⟨hh _ v.valid.weights.a_pos.le ha,hh _ v.valid.weights.b_pos.le hb',?_,?_⟩
  · simp only [Walk.amounts]; linarith only [hp,hb]
  · simp only [Walk.amounts]
    linarith only [hp,hb,mul_le_mul_of_nonneg_right (show √2 ≤ 2 by norm_num) hp]

lemma pool_size (v : Row x s u r e d q W σ n) (hm : m = ⌈(n:ℝ)^u⌉₊) :
    cap n * ((2*m:ℕ):ℝ) ≤ 2 * (eta n)^2 := by
  have h := v.hn.power (x := u) (y := 1+(-0.1158)*2) (by linarith only [v.limits.cap])
  rw [rpow_add v.hn.pos,rpow_one,rpow_mul v.hn.pos.le,rpow_two] at h
  have hl : 8 ≤ log (n:ℝ)^10 := by linarith only [spare v.hn]
  have hh := mul_le_mul_of_nonneg_right hl (rpow_pos_of_pos v.hn.pos u).le
  simp only [cap,Nat.cast_mul,Nat.cast_ofNat,eta]
  rw [div_mul_eq_mul_div,div_le_iff₀ v.hn.pos]
  linarith only [h,hh,(v.size hm).2.2.1]

lemma arrange (hn : Room n) (given : Given L z s r m h) (hm : 4*m ≤ n) :
    ∃ (pin : ℕ → ℕ → Fin n) (pool : ℕ → Finset (Fin n)),
      ∀ i, i < h →
      pool i ⊆ L.U (i+1) ∧ (pool i).card = 2*m ∧
      (∀ j, j < m → pin i j ∈ L.F (i+1)) ∧
      ∀ b, b ≤ m → ∃ x : Tuple n b, Inside L i x ∧ ∀ j, x j = pin i j := by
  classical
  have hp := hn.size
  let a : Fin n := ⟨0,by omega⟩
  have f (i : ℕ) : ∃ (p : ℕ → Fin n) (B : Finset (Fin n)), i < h →
      B ⊆ L.U (i+1) ∧ B.card = 2*m ∧
      (∀ j, j < m → p j ∈ L.F (i+1)) ∧
      ∀ b, b ≤ m → ∃ x : Tuple n b, Inside L i x ∧ ∀ j, x j = p j := by
    by_cases hi : i < h
    · obtain ⟨V,hV,hU,hF⟩ := given.fresh i hi
      have hc : Fintype.card (Fin m) ≤ Fintype.card V := by simpa
      obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le hc
      have hd := (density hn given (show i+1 ≤ h by omega)).2
      obtain ⟨B,hB,he⟩ := exists_subset_card_eq
        (show 2*m ≤ (L.U (i+1)).card by omega)
      refine ⟨fun j => if hj : j < m then (w ⟨j,hj⟩).val else a,
        B,fun _ => ⟨hB,he,?_,?_⟩⟩
      · intro j hj
        simp only [dite_eq_left hj]
        exact hF _ (w ⟨j,hj⟩).property
      · intro b hb
        let x := ((Fin.castLEEmb hb).trans w).trans (Function.Embedding.subtype (· ∈ V))
        refine ⟨x,fun j => hU (w (Fin.castLE hb j)).property,?_⟩
        intro j
        dsimp only
        rw [dite_eq_left (lt_of_lt_of_le j.isLt hb)]
        rfl
    · exact ⟨fun _ => a,∅,fun hj => (hi hj).elim⟩
  choose pin pool hh using f
  exact ⟨pin,pool,hh⟩

theorem local_data (v : Row x s u r e d q W σ n) (hm : m = ⌈(n:ℝ)^u⌉₊)
    (given : Given L z s r m (turns e m)) :
    ∃ L' : Layers n, LocalData L' z (leaf n s r) (CostRoute.aStar e q)
      (CostRoute.bStar e q) m (turns e m) := by
  have hn := v.hn
  have hk := (v.path hm).1
  obtain ⟨pin,pool,hp⟩ := arrange hn given (v.size hm).2.2.2
  let S := { L with pin := pin, pool := pool }
  refine ⟨S,(density hn given (Nat.zero_le _)).2,?_,?_,?_⟩
  · intro i b c hi ha hb hc
    obtain ⟨sub,card,fresh,_⟩ := hp i hi
    refine ⟨hb,hc,given.nest i hi,fun j => fresh j (by omega),given.low _ hi,
      ?_,fun a ha => (given.cut i hi.le a).mp ha,(density hn given hi).1,sub,?_,?_⟩
    · apply (mul_le_mul_of_nonneg_left (given.avg _ hi) (by unfold cap; positivity)).trans
      unfold cap
      have := hn.pos
      field_simp
      exact le_rfl
    · change 2*c ≤ (pool i).card
      omega
    · change cap n * ((pool i).card:ℝ) ≤ _
      rw [card]; exact pool_size v hm
  · intro i b hi hb
    exact (hp i hi).2.2.2 b hb
  · intro i D hi
    obtain ⟨I,inst,w,hw⟩ := given.walk i hi
    have hw' : w.Good S z i (price n s r i) :=
      ⟨hw.fixed,hw.short,hw.low,hw.flat,hw.bad,hw.two⟩
    exact ⟨_,bill v i,Walk.single hn.pos hk hw'⟩

/-- Reduced-word and walk hypotheses at the late test. The unresolved
estimate is on ordinary one- and two-letter sample probabilities. -/
def Input (z : OnAlt.Vector n k) (s r e : ℝ) (m : ℕ) : Prop :=
  ∀ (w : A n) (P : _root_.Law (A n)),
    TraceFinal.D z w ≤ s * (n:ℝ)^(0.002 + fee r + 0.00001) →
    (m:ℝ) ≤ (NestSquare.fixed w.val)^2 / (3*n) →
    NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ) →
    (RouteExitTuple.asMean P).Mixes (Tuples n (projectionSize n m e)) (n:ℝ)⁻¹ →
    OnAlt.Energy z P ≤ (50000*s)^2 →
    4*m ≤ n → (2:ℝ)^turns e m ≤ 2*(n:ℝ)^(0.0748:ℝ) →
    ∃ L : Layers n, Given L z s r m (turns e m)

theorem build (hn : Room n) (ch : OnAlt.Choice n x s u r e d q W σ)
    (input : Input z s r e ⌈(n:ℝ)^u⌉₊) :
    Build z s r e d q ⌈(n:ℝ)^u⌉₊ := by
  have hs : 1 ≤ s := (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 0.71865)).trans ch.large
  have v : Row x s u r e d q W σ n := ⟨hn,ch.limits,ch.tree,hs,ch.lower,ch.radius,ch.cheap⟩
  apply RouteRec.build hn
  intro w p hw hf hf2 hmix he hm ht
  obtain ⟨L,given⟩ := input w p hw hf hf2 hmix he hm ht
  exact local_data v rfl given

end Six.RouteLayer
#print axioms Six.RouteLayer.build
