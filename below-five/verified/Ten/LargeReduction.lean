import Ten.RoutingCatalogue

section
/-!
# Image probabilities for the product with a random conjugate
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

structure Uniform (p : Law L) : Prop where
  size : 1 ≤ n
  one : ∀ x y : Fin n, 0.999/(n:ℝ) ≤ prob p (fun u => u.val x = y) ∧
      prob p (fun u => u.val x = y) ≤ 1.001/(n:ℝ)
  two : ∀ a b x y : Fin n, a ≠ b →
      prob p (pins a b x y) ≤ 1.001/(n:ℝ)^2
  four : Shrink.Four p

theorem uniform (h : Accurate p t) (ht : 4 ≤ t) (tn : t ≤ n) (big : 10000*t^2 ≤ n) :
    Uniform p := by
  have pn : 0 < n := by omega
  refine ⟨pn,?_,?_,Start.four h ht tn big⟩
  · intro x y
    have hx : Function.Injective ![x] := Function.injective_of_subsingleton _
    have hy : Function.Injective ![y] := Function.injective_of_subsingleton _
    have v := And.intro (Start.lower h (by omega) tn hx hy)
      (Start.upper h (by omega) big pn hx ![y])
    simpa [imageProb,Fin.forall_fin_succ] using v
  intro a b x y ne
  rw [← asPair]
  exact Start.upper h (by omega) big pn (injTwo ne) _

theorem getUniform : ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
    {p : Law L} {D : Law.Gauge L} {R : ℝ}, Ready p D R → Uniform p := by
  filter_upwards [firstSize] with n a
  intro L p D R h
  exact uniform h.2.2 (by have := a.1;omega) a.2.1 a.2.2

def fixed (g : L) := stalls g.val
def F (g : L) := ((fixed g).card:ℝ)
def volume (g : L) := F g ^ 2 / n

theorem memFixed : x ∈ fixed g ↔ g.val x=x := by simp [fixed,stalls]

def product (g u : L) := g⁻¹*(u⁻¹*(g*u))

theorem productCost (h : D.dist g ≤ R) (a : D.dist u ≤ R) :
    D.dist (product g u) ≤ 4*R := by
  unfold product
  refine (D.triangle _ _).trans ?_
  have q := D.triangle u⁻¹ (g*u)
  rw [D.rev] at q
  rw [D.rev]
  linarith only [q,h,a,D.triangle g u]

theorem effect : (product g u).val x = y ↔ g.val (u.val x) = u.val (g.val y) := by
  change g.val⁻¹ (u.val⁻¹ (g.val (u.val x))) = y ↔ _
  rw [Perm.inv_eq_iff_eq,Perm.inv_eq_iff_eq]

theorem hits (h : Uniform p) (g : L) (x : Fin n) :
    0.999*F g/n ≤ prob p (fun u => u.val x ∈ fixed g) ∧
      prob p (fun u => u.val x ∈ fixed g) ≤ 1.001*F g/n := by
  have e (u : L) : chance (u.val x ∈ fixed g) =
      ∑ y ∈ fixed g, chance (u.val x = y) := by
    by_cases he : u.val x ∈ fixed g
    · rw [sum_eq_single_of_mem (u.val x) he (fun j _ hj => by simp [chance,Ne.symm hj])]
      simp [chance,he]
    rw [sum_eq_zero (fun j hj => by
      have ne : u.val x ≠ j := by rintro rfl; exact he hj
      simp [chance,ne])]
    simp [chance,he]
  have b : prob p (fun u => u.val x ∈ fixed g) =
      ∑ y ∈ fixed g, prob p (fun u => u.val x = y) := by
    rw [← Markers.probSum]
    exact congrArg (mean p) (funext e)
  rw [b]
  have a := sum_le_sum (s:=fixed g) (fun y _ => (h.one x y).1)
  have c := sum_le_sum (s:=fixed g) (fun y _ => (h.one x y).2)
  rw [sum_const,nsmul_eq_mul] at a c
  unfold F
  rw [← mul_div_assoc,mul_comm ((fixed g).card:ℝ)] at a c
  exact ⟨a,c⟩


end Reduce

end Ten.Passage
end

/-!
## The first two moments of the number of common fixed letters
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

open Ten.Markers

theorem pairHits (h : Uniform p) (g : L) (ne : x ≠ y) :
    prob p (fun u => u.val x ∈ fixed g ∧ u.val y ∈ fixed g) ≤ 1.001*F g^2/(n:ℝ)^2 := by
  have b := probCount (A:=fun u : L => u.val x ∈ fixed g ∧ u.val y ∈ fixed g)
    (B:=fun z : Fin n × Fin n => pins x y z.1 z.2) p (fixed g ×ˢ fixed g)
    (fun u hu => ⟨(u.val x,u.val y),mem_product.mpr hu,rfl,rfl⟩)
    (fun z _ => h.two x y z.1 z.2 ne)
  rw [card_product,Nat.cast_mul] at b
  refine b.trans_eq ?_
  unfold F
  ring

def common (g u : L) := (fixed g).filter (fun x => u.val x ∈ fixed g)
def H (g u : L) := ((common g u).card:ℝ)

theorem commonLe (g u : L) : H g u ≤ F (product g u) := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  rw [memFixed,effect,memFixed.mp hx]
  exact memFixed.mp hu

theorem commonLower (h : Uniform p) (g : L) :
    0.999*volume g ≤ mean p (H g) := by
  have b := meanCountGe p (fixed g) (fun x u => u.val x ∈ fixed g)
    (fun x _ => (hits h g x).1)
  convert b using 1
  · unfold volume F
    ring
  · congr 1
    funext u
    unfold H common
    congr 2
    ext x
    simp only [mem_filter]

theorem commonPairs (h : Uniform p) (g : L) (x : Fin n) :
    ∑ y ∈ fixed g, prob p (fun u => u.val x ∈ fixed g ∧ u.val y ∈ fixed g) ≤
      1.001*F g/n + F g*(1.001*F g^2/(n:ℝ)^2) := by
  have b (y : Fin n) : prob p (fun u => u.val x ∈ fixed g ∧ u.val y ∈ fixed g) ≤
      (if y=x then 1.001*F g/n else 0) + 1.001*F g^2/(n:ℝ)^2 := by
    by_cases e : y=x
    · rw [ite_eq_left e]
      exact ((probMono p fun _ z => z.1).trans (hits h g x).2).trans
        (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right e,zero_add]
    exact pairHits h g (Ne.symm e)
  refine (sum_le_sum (s:=fixed g) (fun y _ => b y)).trans ?_
  rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul]
  refine add_le_add ?_ (le_refl _)
  split
  · exact le_rfl
  unfold F
  positivity

theorem commonSecond (h : Uniform p) (g : L) :
    mean p (fun u => H g u ^ 2) ≤ 1.001*volume g + 1.001*volume g^2 := by
  have b := pairedSquares (σ:=p) (U:=fixed g) (common g)
    (fun x u => u.val x ∈ fixed g) (fun _ _ => mem_filter) (fun x _ => commonPairs h g x)
  refine b.trans_eq ?_
  unfold volume F
  ring

theorem commonError (h : Uniform p) (g : L) (big : 1000 ≤ volume g) :
    mean p (fun u => (H g u - volume g)^2) ≤ 0.005*volume g^2 := by
  have e (u : L) : (H g u - volume g)^2 =
      H g u^2+(-2*volume g)*H g u+volume g^2 := by ring
  simp_rw [e]
  rw [meanAdd,meanConst,meanAdd,meanScale]
  have a : 0 ≤ volume g := by linarith
  nlinarith only [commonSecond h g,mul_le_mul_of_nonneg_left (commonLower h g) a,
    mul_le_mul_of_nonneg_left big a, a]


end Reduce

end Ten.Passage
end

/-!
## The total number of fixed letters after one product
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

open Ten.Markers

theorem nn (g : L) : 0 ≤ F g := by unfold F; positivity

theorem noLoop (h : Uniform p) (g : L) (ne : g.val y ≠ x) :
    prob p (fun u => (product g u).val x = y) ≤ 1.001/n := by
  have b := probCount (A:=fun u : L => (product g u).val x = y)
    (B:=fun z : Fin n => pins x (g.val y) z (g.val z)) p univ
    (fun u hu => ⟨u.val x,mem_univ _,rfl,(effect.mp hu).symm⟩)
    (fun z _ => h.two x (g.val y) z (g.val z) (Ne.symm ne))
  rw [card_univ,Fintype.card_fin] at b
  have hn : 0 < n := h.size
  refine b.trans_eq ?_
  field_simp

theorem sumFlag {I : Type*} [Fintype I] (f : I → Prop) (s : Finset I)
    (e : ∀ x, x ∈ s ↔ f x) : (∑ x, chance (f x)) = (s.card:ℝ) := by
  have b : s = univ.filter f := by ext x; simp only [e,mem_filter,mem_univ,true_and]
  rw [b]
  simp only [chance,sum_boole]

theorem totalFlag (g : L) :
    ∑ x : Fin n, chance (g.val x = x) = F g := by
  exact sumFlag _ _ (fun _ => memFixed)

theorem diagonal (h : Uniform p) (g : L) (x : Fin n) :
    prob p (fun u => (product g u).val x=x) ≤
      1.001/n + chance (g.val x=x)*(1.001*F g/n) := by
  by_cases e : g.val x=x
  · have b : prob p (fun u => (product g u).val x=x) ≤
        prob p (fun u => u.val x ∈ fixed g) := by
      refine probMono p ?_
      intro u q
      rw [memFixed]
      simpa only [e] using effect.mp q
    rw [chance,ite_eq_left e,one_mul]
    exact (b.trans (hits h g x).2).trans (le_add_of_nonneg_left (by positivity))
  rw [chance,ite_eq_right e,zero_mul,add_zero]
  exact noLoop h g e

theorem average (p : Law L) (v : L → L) :
    mean p (fun u => F (v u)) = ∑ x, prob p (fun u => (v u).val x = x) := by
  simp_rw [← totalFlag]
  exact probSum p univ (fun x u => (v u).val x = x)

theorem firstMoment (h : Uniform p) (g : L) :
    mean p (fun u => F (product g u)) ≤ 1.001 + 1.001*volume g := by
  rw [average]
  refine (sum_le_sum (s:=univ) (fun x _ => diagonal h g x)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,totalFlag]
  have hn : 0 < n := h.size
  unfold volume
  field_simp


end Reduce

end Ten.Passage
end

#print axioms Ten.Passage.Reduce.getUniform
#print axioms Ten.Passage.Reduce.productCost
#print axioms Ten.Passage.Reduce.effect
#print axioms Ten.Passage.Reduce.hits
#print axioms Ten.Passage.Reduce.pairHits
#print axioms Ten.Passage.Reduce.commonLe
#print axioms Ten.Passage.Reduce.commonLower
#print axioms Ten.Passage.Reduce.commonSecond
#print axioms Ten.Passage.Reduce.commonError
#print axioms Ten.Passage.Reduce.noLoop
#print axioms Ten.Passage.Reduce.totalFlag
#print axioms Ten.Passage.Reduce.firstMoment
end

section
/-!
# The return in two steps for a prescribed pair of distinct letters
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

def back (g : L) (x y : Fin n) (u : L) :=
  x ≠ y ∧ (product g u).val x = y ∧ (product g u).val y = x

theorem backwards (p : Law L) (g : L) (x y : Fin n) :
    prob p (back g x y) ≤ prob p (back g y x) :=
  probMono _ (fun _ e => ⟨Ne.symm e.1,e.2.2,e.2.1⟩)

theorem near (h : Uniform p) (g : L) (x y : Fin n) :
    prob p (back g x y) ≤ 1.001/n+1.001*F g^2/(n:ℝ)^2 := by
  by_cases a : g.val x=y
  · by_cases b : g.val y=x
    · by_cases d : x=y
      · have z : prob p (back g x y) ≤ 0 := meanUpper p (fun u => by simp [chance,back,d])
        exact z.trans (by positivity)
      refine ((probMono p ?_).trans (pairHits h g d)).trans (le_add_of_nonneg_left (by positivity))
      intro u e
      rw [memFixed,memFixed]
      exact ⟨by simpa only [b] using effect.mp e.2.1,by simpa only [a] using effect.mp e.2.2⟩
    exact ((probMono p fun _ e => e.2.1).trans (noLoop h g b)).trans
      (le_add_of_nonneg_right (by positivity))
  exact ((probMono p fun _ e => e.2.2).trans (noLoop h g a)).trans
    (le_add_of_nonneg_right (by positivity))

theorem triple (h : Uniform p) (g : L) (d : x ≠ y)
    (fx : g.val x=x) (my : g.val y≠y) (b : g.val y≠x) :
    prob p (back g x y) ≤ 1.001/(n:ℝ)^2 := by
  have c := probCount (A:=back g x y)
    (B:=fun z : Fin n => fun u : L =>
      pins y x z (g.val z) u ∧ u.val (g.val y) = g.val (g.val z)) p univ
    (fun u e => by
      have f := effect.mp e.2.2
      rw [fx] at f
      exact ⟨u.val y,mem_univ _,⟨rfl,f.symm⟩,by rw [f];exact (effect.mp e.2.1).symm⟩)
    (fun z _ => h.four.one _ _ _ _ _ _ (Ne.symm d) my b)
  rw [card_univ,Fintype.card_fin] at c
  have hn : 0 < n := h.size
  refine c.trans_eq ?_
  field_simp

theorem quadruple (h : Uniform p) (g : L) (d : x ≠ y)
    (mx : g.val x≠x) (my : g.val y≠y) (a : g.val x≠y) (b : g.val y≠x) :
    prob p (back g x y) ≤ 1.001/(n:ℝ)^2 := by
  have c := probCount (A:=back g x y)
    (B:=fun z : Fin n × Fin n => fun u : L =>
      pins x y z.1 z.2 u ∧ u.val (g.val x) = g.val z.2 ∧ u.val (g.val y) = g.val z.1)
    p (univ ×ˢ univ)
    (fun u e => ⟨(u.val x,u.val y),by simp,⟨rfl,rfl⟩,
      (effect.mp e.2.2).symm,(effect.mp e.2.1).symm⟩)
    (fun z _ => h.four.two _ _ _ _ _ _ _ _ d mx a b my (g.val.injective.ne d))
  rw [card_product,card_univ,Fintype.card_fin,Nat.cast_mul] at c
  have hn : 0 < n := h.size
  refine c.trans_eq ?_
  field_simp


end Reduce

end Ten.Passage
end

/-!
## Summing the return probabilities over the square
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

def localPrice (g : L) := 1.001/n + 1.001*F g^2/(n:ℝ)^2

theorem backBound (h : Uniform p) (g : L) (x y : Fin n) :
    prob p (back g x y) ≤
      (if y = g.val x then localPrice g else 0) +
      (if y = g.val⁻¹ x then localPrice g else 0) +
      (1.001/(n:ℝ)^2 + chance (g.val x=x)*chance (g.val y=y)*(1.001/n)) := by
  have a : 0 ≤ localPrice g := by unfold localPrice; positivity
  have b := chancePos (g.val x=x)
  have c := chancePos (g.val y=y)
  have r : 0 ≤ 1.001/(n:ℝ)^2 + chance (g.val x=x)*chance (g.val y=y)*(1.001/n) := by positivity
  by_cases e : y = g.val x
  · rw [ite_eq_left e]
    refine (near h g x y).trans ((le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_right r))
    split <;> first | assumption | exact le_rfl
  rw [ite_eq_right e,zero_add]
  by_cases f : y = g.val⁻¹ x
  · rw [ite_eq_left f]
    exact (near h g x y).trans (le_add_of_nonneg_right r)
  rw [ite_eq_right f,zero_add]
  by_cases d : x=y
  · exact le_trans (meanUpper p fun u => by simp [chance,back,d]) r
  have k : g.val y ≠ x := by
    intro t
    exact f (Perm.inv_eq_iff_eq.mpr t.symm).symm
  have j := Ne.symm e
  by_cases fx : g.val x=x
  · by_cases fy : g.val y=y
    · rw [chance,chance,ite_eq_left fx,ite_eq_left fy,one_mul,one_mul]
      exact ((probMono p fun _ a => a.2.1).trans (noLoop h g k)).trans
        (le_add_of_nonneg_left (by positivity))
    exact (triple h g d fx fy k).trans (le_add_of_nonneg_right (by positivity))
  by_cases fy : g.val y=y
  · exact ((backwards p g x y).trans (triple h g (Ne.symm d) fy fx j)).trans
      (le_add_of_nonneg_right (by positivity))
  exact (quadruple h g d fx fy j k).trans (le_add_of_nonneg_right (by positivity))

theorem backRow (h : Uniform p) (g : L) (x : Fin n) :
    ∑ y, prob p (back g x y) ≤ localPrice g + localPrice g +
      (n*(1.001/(n:ℝ)^2) + chance (g.val x=x)*F g*(1.001/n)) := by
  refine (sum_le_sum (s:=univ) (fun y _ => backBound h g x y)).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _),sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_mul,← mul_sum,totalFlag]

theorem allBack (h : Uniform p) (g : L) :
    ∑ x, ∑ y, prob p (back g x y) ≤ 3.003 + 3.003 * volume g := by
  refine (sum_le_sum (s:=univ) (fun x _ => backRow h g x)).trans_eq ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_mul,totalFlag]
  have hn : 0 < n := h.size
  unfold volume localPrice
  field_simp
  ring


end Reduce

end Ten.Passage
end

/-!
## Separating the diagonal from two-cycles
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

theorem secondMoment (h : Uniform p) (g : L) :
    mean p (fun u => F (product g u * product g u)) ≤ 4.004 + 4.004*volume g := by
  have b (x : Fin n) : prob p (fun u => (product g u * product g u).val x = x) ≤
      prob p (fun u => (product g u).val x = x) + ∑ y, prob p (back g x y) := by
    refine le_trans (b:=prob p (fun u => (product g u).val x = x) +
      prob p (fun u => back g x ((product g u).val x) u)) (probUnion p ?_) ?_
    · intro u e
      by_cases d : (product g u).val x = x
      · exact Or.inl d
      exact Or.inr ⟨Ne.symm d,rfl,e⟩
    exact add_le_add le_rfl (probBound p univ (fun u hu => ⟨(product g u).val x,mem_univ _,hu⟩))
  rw [average]
  refine (sum_le_sum (s:=univ) (fun x _ => b x)).trans ?_
  rw [sum_add_distrib,← average]
  linarith only [firstMoment h g,allBack h g]

def score (g u : L) := 4000*(H g u - volume g)^2 +
    (700*volume g)*F (product g u) + volume g*F (product g u * product g u)

theorem scoreLe (h : Uniform p) (g : L) (big : 1000 ≤ volume g) :
    mean p (score g) ≤ 1000*volume g^2 := by
  have a : 0 ≤ volume g := by linarith
  unfold score
  rw [meanAdd,meanAdd,Markers.meanScale,Markers.meanScale,Markers.meanScale]
  nlinarith only [commonError h g big,mul_le_mul_of_nonneg_left (firstMoment h g) a,
    mul_le_mul_of_nonneg_left (secondMoment h g) a,mul_le_mul_of_nonneg_left big a,a]

theorem goodScore {a b c z : ℝ} (pos : 0 < z) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (score : 4000*(a-z)^2+(700*z)*b+z*c ≤ 1000*z^2) :
    z/2 ≤ a ∧ b ≤ 1.5*z ∧ c ≤ 1000*z := by
  have bc := mul_nonneg pos.le hb
  have cc := mul_nonneg pos.le hc
  refine ⟨?_,le_of_mul_le_mul_left ?_ pos,le_of_mul_le_mul_left ?_ pos⟩
  · by_contra! lt
    nlinarith only [bc,cc,score,mul_lt_mul_of_pos_right lt pos,sq_nonneg (a-z/2)]
  · nlinarith only [score,cc,sq_nonneg (a-z),sq_nonneg z]
  · nlinarith only [score,bc,sq_nonneg (a-z)]

theorem reduceOnce (h : Uniform p) (g : L) (big : 1000 ≤ volume g)
    (dg : D.dist g ≤ R) (dp : ∀ u, p.w u ≠ 0 → D.dist u ≤ R) :
    ∃ w : L, D.dist w ≤ 4*R ∧ volume g/2 ≤ F w ∧ F w ≤ 1.5*volume g ∧
      F (w*w) ≤ 2000*F w := by
  obtain ⟨u,hu,e⟩ := takeBelow p (score g) (scoreLe h g big)
  obtain ⟨ha,hb,hc⟩ := goodScore (z:=volume g) (a:=H g u) (by linarith)
    (nn (product g u)) (nn (product g u * product g u)) e
  refine ⟨product g u,productCost dg (dp u hu),ha.trans (commonLe _ _),hb,?_⟩
  linarith only [hc,ha,commonLe g u]


end Reduce

end Ten.Passage
end

#print axioms Ten.Passage.Reduce.near
#print axioms Ten.Passage.Reduce.triple
#print axioms Ten.Passage.Reduce.quadruple
#print axioms Ten.Passage.Reduce.backBound
#print axioms Ten.Passage.Reduce.backRow
#print axioms Ten.Passage.Reduce.allBack
#print axioms Ten.Passage.Reduce.secondMoment
#print axioms Ten.Passage.Reduce.scoreLe
#print axioms Ten.Passage.Reduce.reduceOnce
end

section
/-!
# A polylogarithmic budget for the iteration
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

def turns (n : ℕ) := digits (10*digits n)

theorem clock (n : ℕ) : (4:ℝ)^turns n ≤ (20*(digits n:ℝ))^2 := by
  have b : 10*digits n ≠ 0 := by unfold digits; positivity
  have e : (2:ℕ)^turns n ≤ 20*digits n := by
    unfold turns digits
    rw [pow_succ]
    have q := Nat.pow_log_le_self 2 b
    unfold digits at q
    omega
  have c : (2:ℝ)^turns n ≤ 20*(digits n:ℝ) := by exact_mod_cast e
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2,pow_mul]
  exact pow_le_pow_left₀ (by positivity) c _

def fraction (g : L) := 1.5*F g/n

theorem fractionNN (g : L) : 0 ≤ fraction g := by
  have := nn g
  unfold fraction
  positivity

theorem finish (hn : 0 < n) (g : L) (size : F g ≤ 0.55*n) :
    fraction g ^ (2^turns n) ≤ 1/(n:ℝ) := by
  have a : fraction g ≤ 0.825 := by
    unfold fraction
    apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
    linarith only [size]
  have c : (n:ℝ) ≤ 2^digits n := by exact_mod_cast Reload.covers n
  calc
    _ ≤ (0.825:ℝ)^(2^turns n) := pow_le_pow_left₀ (fractionNN _) a _
    _ ≤ (0.825:ℝ)^(10*digits n) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Reload.covers _)
    _ ≤ (1/2:ℝ)^digits n := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 1/(n:ℝ) := by
      rw [div_pow,one_pow]
      exact one_div_le_one_div_of_le (by positivity) c

theorem nextFraction (g u : L) (a : F u ≤ 1.5*volume g) :
    fraction u ≤ fraction g^2 := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 1.5))
    (Nat.cast_nonneg n)).trans_eq ?_
  unfold fraction volume
  ring


end Reduce

end Ten.Passage
end

/-!
## The first crossing of a large fixed-point threshold
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

variable {A : ℝ}

theorem cross (h : Uniform p) (size : 1 ≤ A) (big : 1000 ≤ A^2/n)
    (k : ℕ) (g : L) (rh : 0 ≤ R) (dg : D.dist g ≤ R)
    (dp : ∀ u, p.w u ≠ 0 → D.dist u ≤ R) (many : A ≤ F g)
    (endTime : fraction g ^ (2^k) ≤ 1/(n:ℝ)) :
    ∃ w : L, D.dist w ≤ 4^k*R ∧ A^2/n/2 ≤ F w ∧ F w < A ∧
        F (w*w) ≤ 2000*A := by
  have hn : 0 < n := h.size
  induction k generalizing R g with
  | zero =>
    rw [pow_zero,pow_one,fraction] at endTime
    have e := (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<n)).mp endTime
    linarith
  | succ k ih =>
    have e : A^2/n ≤ volume g := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) many 2) (Nat.cast_nonneg _)
    obtain ⟨w,dw,lo,hi,b⟩ := reduceOnce h g (big.trans e) dg dp
    by_cases t : F w < A
    · refine ⟨w,dw.trans ?_,(div_le_div_of_nonneg_right e (by norm_num)).trans lo,t,
        b.trans (by linarith)⟩
      refine mul_le_mul_of_nonneg_right ?_ rh
      simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num)
        (show 1 ≤ k+1 by omega))
    have c : fraction w^(2^k) ≤ 1/(n:ℝ) := by
      refine (pow_le_pow_left₀ (fractionNN _) (nextFraction g w hi) _).trans ?_
      rw [← pow_mul,← pow_succ']
      exact endTime
    obtain ⟨v,dv,hv⟩ := ih w (by positivity) dw
      (fun u hu => (dp u hu).trans (by linarith)) (le_of_not_gt t) c
    exact ⟨v,by rw [pow_succ,mul_assoc];exact dv,hv⟩

theorem fixedCard (g : L) : (fixed g).card = Involution.fixedCount (Fin n) g := by
  unfold fixed stalls Involution.fixedCount
  rfl

theorem shortFraction (no : ¬SmallAt D R) (g : L) (ng : g ≠ 1) (d : D.dist g ≤ R) :
    F g ≤ 0.55*n := by
  have b : 100*(fixed g).card ≤ 55*n := by
    rw [fixedCard]
    exact le_of_not_gt fun h => no ⟨g,ng,d,h⟩
  have e : 100*F g ≤ 55*n := by unfold F;exact_mod_cast b
  linarith


end Reduce

end Ten.Passage
end

/-!
## Polynomial margins needed at the stopping time
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

open Asym
variable {A β P ε s : ℝ}

structure Margin (n : ℕ) (A β P ε : ℝ) : Prop where
  lo : 1 ≤ A
  hi : A < n
  tall : 1000 ≤ A^2/n
  survives : (n:ℝ)^β ≤ A^2/n/2
  breaks : 2000*A ≤ (n:ℝ)^(1-P)
  cost : 2*4^turns n ≤ (n:ℝ)^ε

def degrees : Regime ℕ := ⟨id,atTop,tendsto_id⟩

theorem margins (ps : 1/2 < s) (ss : s < 1) (gap : β < 2*s-1)
    (sp : s < 1-P) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Margin n ((n:ℝ)^s) β P ε := by
  have a := ((down_pw degrees s).pow 2).div (up_n degrees)
    (degrees.big.mono fun i h => zero_lt_one.trans h)
  have price := ((((up_digits degrees).cmul (by norm_num : (0:ℝ) ≤ 20)).pow 2).cmul
    (by norm_num : (0:ℝ) ≤ 2)).bound ε (by simpa using he)
  have t : (0:ℝ) < s*(2:ℕ)-1 := by push_cast;linarith
  have b : β < s*(2:ℕ)-1 := by push_cast;linarith
  filter_upwards [(Up.const degrees zero_le_one).le (down_pw degrees s) (by linarith),
    (up_pw degrees s).lt (down_n degrees) ss,
    (Up.const degrees (by norm_num : (0:ℝ) ≤ 1000)).le a t,
    ((up_pw degrees β).cmul (by norm_num : (0:ℝ) ≤ 2)).le a b,
    degrees.absorb 2000 sp,price] with n h1 h2 h3 h4 h5 h6
  refine ⟨h1,h2,h3,?_,h5,(mul_le_mul_of_nonneg_left (clock n) (by norm_num)).trans h6⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact h4

theorem Fone (L : Subgroup (Perm (Fin n))) : F (1 : L) = n := by
  simp [F,fixed,stalls]

theorem nontrivial (g : L) (e : F g < n) : g.val ≠ 1 := by
  intro h
  have b : g = 1 := Subtype.ext h
  rw [b,Fone] at e
  exact e.false

theorem large (h : Uniform p) (c : Margin n A β P ε)
    (rh : 0 ≤ R) (dp : p.inside D R) (no : ¬SmallAt D (2*R)) (g : L)
    (ne : g ≠ 1) (dg : D.dist g ≤ 2*R) (big : A ≤ F g) :
    ∃ w : L, Template w.val β P ∧ D.dist w ≤ R*(n:ℝ)^ε := by
  obtain ⟨w,dw,lo,hi,q⟩ := cross h c.lo c.tall _ g (by positivity) dg
    (fun u hu => (dp u hu).trans (by linarith)) big
    (finish h.size g (shortFraction no g ne dg))
  refine ⟨w,⟨nontrivial _ (hi.trans c.hi),c.survives.trans lo,q.trans c.breaks⟩,dw.trans ?_⟩
  rw [show (4:ℝ)^turns n*(2*R)=R*(2*4^turns n) by ring]
  exact mul_le_mul_of_nonneg_left c.cost rh


end Reduce

end Ten.Passage
end

/-!
## Producing the template from an element whose square is nontrivial
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

variable {β P ε s : ℝ}

def Found (D : Law.Gauge L) (R β P : ℝ) :=
  SmallAt D R ∨ ∃ w : L, Template w.val β P ∧ D.dist w ≤ R

theorem Found.raise (h : Found D R β P) (e : R ≤ W) : Found D W β P := by
  rcases h with small|⟨w,t,d⟩
  · exact .inl (small.raise e)
  exact .inr ⟨w,t,d.trans e⟩

theorem beforeSquare (ps : 1/2 < s) (ss : s < 1) (gap : β < 2*s-1)
    (sp : s < 1-P) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L} {R : ℝ}
      {p : Law L} {g : L}, Ready p D R → 0 ≤ R → g ≠ 1 → D.dist g ≤ R →
      ((n:ℝ)^s ≤ F g ∨ (g*g ≠ 1 ∧ (n:ℝ)^β ≤ F g)) →
      Found D (R*(n:ℝ)^ε) β P := by
  filter_upwards [getUniform,margins ps ss gap sp he,largePower he 2] with n u c budget
  intro L D R p g ready rh ng dg cond
  have room : 2*R ≤ R*(n:ℝ)^ε := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left budget rh
  by_cases e : SmallAt D (2*R)
  · exact .inl (e.raise room)
  right
  have h := large (u ready) c rh ready.2.1 e
  rcases cond with a|⟨ne,many⟩
  · exact h g ng (by linarith) a
  by_cases b : (n:ℝ)^s ≤ F (g*g)
  · exact h (g*g) ne ((D.triangle g g).trans (by linarith)) b
  have q : F (g*g) ≤ (n:ℝ)^(1-P) := (le_of_not_ge b).trans
    (le_trans (by have := c.lo;linarith) c.breaks)
  exact ⟨g,⟨fun heq => ng (Subtype.ext heq),many,q⟩,by linarith⟩


end Reduce

end Ten.Passage
end

#print axioms Ten.Passage.Reduce.clock
#print axioms Ten.Passage.Reduce.finish
#print axioms Ten.Passage.Reduce.nextFraction
#print axioms Ten.Passage.Reduce.cross
#print axioms Ten.Passage.Reduce.fixedCard
#print axioms Ten.Passage.Reduce.shortFraction
#print axioms Ten.Passage.Reduce.margins
#print axioms Ten.Passage.Reduce.large
#print axioms Ten.Passage.Reduce.Found.raise
#print axioms Ten.Passage.Reduce.beforeSquare
end
