import Six.WalkAverage
import Six.WalkSeed

/-! Conditioning on two unequal power multipliers and averaging over
the two masks and the three conjugators (paper.tex 2199–2231). -/
noncomputable section
namespace Six.WalkMasks
open Finset Real Babai.Alt Diameter250 WalkAverage WalkState RouteCoset WalkDecode

abbrev J := Fin 10001
def all : Draw J := Draw.unif univ univ_nonempty
def pairs : Draw (J × J) := Draw.unif univ.offDiag
  (by exact ⟨(0,1),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,by decide⟩⟩)

theorem offdiag {α : Type} (S : Finset α) :
    S.offDiag ⊆ S ×ˢ S := fun _ hx =>
  mem_product.mpr ⟨(mem_offDiag.mp hx).1,(mem_offDiag.mp hx).2.1⟩

theorem pair_le (f : J × J → ℝ) (h : ∀ i, 0 ≤ f i) :
    pairs.avg f ≤ (10001/10000) * (all.prod all).avg f := by
  have hsub := offdiag (univ : Finset J)
  have hc := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => h i)
  rw [Draw.pair]
  simp only [Draw.avg,pairs,all,Draw.unif,offDiag_card,card_univ,Fintype.card_fin,← mul_sum]
  rw [sum_product] at hc
  norm_num [J] at hc ⊢
  linarith only [hc]

variable {G : Type} (p : Draw G)
abbrev Index (G : Type) := G × G × G × J × J
def draws : Draw (Index G) := p.prod (p.prod (p.prod pairs))

theorem expand (f : Index G → ℝ) :
    (draws p).avg f = p.avg (fun Q => p.avg (fun Y => p.avg (fun Z =>
      pairs.avg (fun ij => f (Q,Y,Z,ij))))) := by simp only [draws,Draw.pair]

theorem switch {α β : Type*} (a : Draw α) (b : Draw β) (f : α → β → ℝ) :
    a.avg (fun i => b.avg (fun j => f i j)) = b.avg (fun j => a.avg (fun i => f i j)) :=
  a.swap b f

theorem fail (f : Index G → ℝ) {c : ℝ}
    (h : ∀ ij ∈ pairs.I, ∀ Y, p.avg (fun Q => p.avg (fun Z => f (Q,Y,Z,ij))) ≤ c) :
    (draws p).avg f ≤ c := by
  rw [expand]
  simp only [switch p pairs]
  refine pairs.le_const fun ij hi => ?_
  rw [switch p p]
  exact p.le_const (fun Y _ => h ij hi Y)

theorem scale {α : Type*} (d : Draw α) (c : ℝ) (f : α → ℝ) :
    d.avg (fun i => c * f i) = c * d.avg f := by
  simp only [Draw.avg,mul_left_comm (d.μ _) c,← mul_sum]

theorem mono {α : Type*} (d : Draw α) {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    d.avg f ≤ d.avg g := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i) (d.nn i hi)

theorem triples_avg (S T : Finset G) (hs : S.Nonempty) (ht : T.Nonempty)
    (f : G × G × G → ℝ) :
    ∑ i ∈ S ×ˢ (S ×ˢ T), f i =
      ((S ×ˢ (S ×ˢ T)).card : ℝ) *
        (Draw.unif S hs).avg (fun g => (Draw.unif S hs).avg (fun h =>
          (Draw.unif T ht).avg (fun x => f (g,h,x)))) := by
  have hs' := card_pos.mpr hs
  have ht' := card_pos.mpr ht
  simp only [sum_product,Draw.uniform_eq,← mul_sum,card_product,Nat.cast_mul]
  field_simp

theorem combine (S T : Finset G) (hs : S.Nonempty) (ht : T.Nonempty)
    (f : Index G → G × G × G → ℝ) {c : ℝ}
    (hn : ∀ i j, 0 ≤ f i j)
    (h : ∀ Q ∈ p.I, ∀ x ∈ T, let d := p.prod (Draw.unif S hs)
      d.avg (fun y => d.avg (fun z => all.avg (fun i => all.avg (fun j =>
        f (Q,y.1,z.1,i,j) (y.2,z.2,x))))) ≤ c) :
    (draws p).avg (fun i => ∑ j ∈ S ×ˢ (S ×ˢ T), f i j) ≤
      c * (10001/10000) * ((S ×ˢ (S ×ˢ T)).card : ℝ) := by
  simp only [triples_avg S T hs ht,scale]
  rw [mul_comm (c * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [expand]
  let b := Draw.unif T ht
  simp only [switch pairs (Draw.unif T ht),switch (Draw.unif S hs) (Draw.unif T ht),
    switch pairs (Draw.unif S hs)]
  apply p.le_const
  intro Q hQ
  simp only [switch p (Draw.unif T ht)]
  apply b.le_const
  intro x hx
  rw [mul_comm c]
  have hu := h Q hQ x hx
  simp only [Draw.pair] at hu
  conv_lhs =>
    arg 2; ext Y
    rw [switch p (Draw.unif S hs)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by norm_num))
  simp only [← scale]
  apply mono
  intro Y
  apply mono
  intro g
  apply mono
  intro Z
  apply mono
  intro r
  simpa only [Draw.pair,scale] using
    (pair_le (fun ij => f (Q,Y,Z,ij) (g,r,x)) (fun _ => hn _ _))

section Laws
variable {n k a : ℕ} {u w r : A n} {z : OnAlt.Vector n k}
  {ord : Ordinary (A n)} {s t v : ℝ} {p : Draw (A n)}

def power (u : A n) (a : ℕ) (i : J) := u^(i.val*a)
def diff (u : A n) (a : ℕ) (ij : J × J) := (power u a ij.1)⁻¹ * power u a ij.2
def output (u : A n) (a : ℕ) (i : Index (A n)) (p : Data n) :=
  record (i.2.1⁻¹ * i.2.2.1) i.1 (diff u a i.2.2.2) p

theorem difference (u : A n) (ha : 0 < a) (ha' : a ≤ n)
    {ij : J × J} (h : ij ∈ pairs.I) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 10000*n ∧ a ∣ l ∧ (diff u a ij = u^l ∨ diff u a ij = (u^l)⁻¹) := by
  have hj : ij.1.val ≠ ij.2.val := fun e => (mem_offDiag.mp h).2.2 (Fin.ext e)
  have hab (i j : J) (hij : i.val < j.val) :
      (power u a i)⁻¹ * power u a j = u^((j.val-i.val)*a) := by
    rw [power,power,inv_mul_eq_iff_eq_mul,← pow_add,← add_mul,
      Nat.add_sub_of_le hij.le]
  rcases lt_or_gt_of_ne hj with hij|hij
  · exact ⟨_,Nat.mul_pos (Nat.sub_pos_of_lt hij) ha,
      Nat.mul_le_mul (by omega : ij.2.val-ij.1.val ≤ 10000) ha',dvd_mul_left _ _,
      Or.inl (hab _ _ hij)⟩
  exact ⟨_,Nat.mul_pos (Nat.sub_pos_of_lt hij) ha,
    Nat.mul_le_mul (by omega : ij.1.val-ij.2.val ≤ 10000) ha',dvd_mul_left _ _,
    Or.inr (by rw [← hab _ _ hij,diff,mul_inv_rev,inv_inv])⟩

def Tiny (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (p : Draw (A n)) (v : ℝ) : Prop :=
  ∀ Y ∈ p.I, WalkStabiliser.len (metric z ord) Y ≤ v / 10^80

theorem power_tiny (hu : WalkBuild.Small z ord u v) (hv : 0 < v)
    (ha' : a ≤ n) (i : J) : WalkStabiliser.len (metric z ord) (power u a i) ≤ v / 10^80 := by
  unfold power
  by_cases h : i.val * a = 0
  · rw [h,pow_zero]
    exact (WalkStabiliser.mem_ball _).mp (WalkStabiliser.ball_one _ (by positivity))
  exact hu _ (Nat.pos_of_ne_zero h) (Nat.mul_le_mul (by omega) ha')


theorem cost {g : A n} (h : WalkStabiliser.len (metric z ord) g ≤ s) :
    TraceFinal.D z g ≤ s := (le_max_left _ _).trans h

theorem cost_left (hp : Tiny z ord p v) (hv : 0 < v)
    (hs : v / 10^70 ≤ s) (hst : s ≤ t)
    {g Y : A n} (hg : g ∈ WalkBuild.ball z ord s) (hy : Y ∈ p.I) :
    TraceFinal.D z (Y*g) ≤ s + t/1000000 := by
  have h1 := cost (hp Y hy)
  have h2 := cost ((WalkStabiliser.mem_ball (metric z ord)).mp hg)
  exact (TraceFinal.D_mul z Y g).trans (by linarith only [hv,h1,h2,hs,hst])

theorem cost_right (hu : WalkBuild.Small z ord u v) (hp : Tiny z ord p v) (hv : 0 < v)
    (ha' : a ≤ n) (hs : v / 10^70 ≤ s) (hst : s ≤ t)
    {x Q : A n} (hx : x ∈ WalkBuild.ball z ord t) (hQ : Q ∈ p.I) (i : J) :
    TraceFinal.D z (power u a i * x * Q⁻¹) ≤ t + t/1000000 := by
  have h1 := cost (power_tiny hu hv ha' i)
  have h2 := cost (hp Q hQ)
  have h3 := cost ((WalkStabiliser.mem_ball (metric z ord)).mp hx)
  refine (TraceFinal.D_mul z (power u a i * x) Q⁻¹).trans ?_
  rw [TraceFinal.D_inv]
  linarith only [hv,h1,h2,h3,hs,hst,TraceFinal.D_mul z (power u a i) x]

set_option maxHeartbeats 250000 in
theorem energy (hu : WalkBuild.Small z ord u v) (hp : Tiny z ord p v) (hv : 0 < v)
    (ha' : a ≤ n) (hs : v / 10^70 ≤ s) (hst : s ≤ t)
    (hr : r ∈ WalkBuild.ball z ord s) (w : A n) :
    let T := triples w r (WalkBuild.ball z ord s) (WalkBuild.ball z ord t)
    (draws p).avg (fun i => ∑ d ∈ T, TraceFinal.D z (output u a i d)^2) ≤
      radiusSq s t (1/20000) * (10001/10000) * (T.card : ℝ) := by
  let S := slice w (WalkBuild.ball z ord s) r
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs' : S.Nonempty := ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  have ht : (WalkBuild.ball z ord t).Nonempty :=
    ⟨1,WalkStabiliser.ball_one _ (hs0.le.trans hst)⟩
  apply combine p S _ hs' ht (fun i d => TraceFinal.D z (output u a i d)^2)
    (fun _ _ => sq_nonneg _)
  intro Q hQ x hx d
  let F := fun y : A n × A n => y.1 * y.2
  let H := fun i : J => power u a i * x * Q⁻¹
  have hF (y : A n × A n) (hy : y ∈ d.I) : TraceFinal.D z (F y) ≤ s + t/1000000 := by
    change y ∈ p.I ×ˢ S at hy
    have hy' : y.2 ∈ WalkBuild.ball z ord s := (mem_slice.mp (mem_product.mp hy).2).1
    exact cost_left hp hv hs hst hy' (mem_product.mp hy).1
  have hH (i : J) (_ : i ∈ all.I) : TraceFinal.D z (H i) ≤ t + t/1000000 :=
    cost_right hu hp hv ha' hs hst hx hQ i
  have ho (y y' : A n × A n) (i j : J) :
      output u a (Q,y.1,y'.1,i,j) (y.2,y'.2,x) = (F y)⁻¹ * F y' * ((H i)⁻¹ * H j) := by
    simp only [output,record,F,H,diff,conjugate,mul_inv_rev,inv_inv,mul_assoc]
  simp only [ho]
  exact d.energy all (TraceFinal.copies (A n) k) F H (WithLp.toLp 2 z) hs0.le hst hF hH
end Laws
end Six.WalkMasks
