import RouteSquare
import RouteBudget

/-! Charge the reserve once per descent and keep the bound on
the length of the next conjugate in the induction hypothesis. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.PhaseShift
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n i a z p w : ℕ} {S B : Finset (A n)} {F D W P : Finset (Fin n)}
    {r R l q Q : ℝ} {g v : A n} {μ : Babai.Law B}

def Portable (S : Finset (A n)) (R l q Q : ℝ) (a : ℕ) (D P : Finset (Fin n)) : Prop :=
  DenseSet D Q ∧ DenseSet D q ∧ ∃ (B : Finset (A n)) (μ : Babai.Law B) (g : A n),
    Kernel μ D q ∧ B ⊆ ball S (2*l+R) ∧ fixes B P ∧ g ∈ ball S (2*l+R) ∧ P ⊆ fixed g ∧
    (∀ x ∈ D, g.val x ∈ D) ∧ q^a ≤ ((D ∩ fixed g).card:ℝ) ∧ ((fixed g).card:ℝ) ≤ q^990 ∧
    ∀ v ∈ B, back v g ∈ ball S (2*l+3*R)

lemma base (hr : 0 ≤ R) (d : DenseSet D Q) (e : DenseSet D q)
    (u : Kernel μ D q) (hb : B ⊆ ball S R) (f : fixes B P)
    (m : g ∈ ball S R) (h : P ⊆ fixed g) (j : ∀ x ∈ D, g.val x ∈ D)
    (lo : q^a ≤ ((D ∩ fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    Portable S R 0 q Q a D P := by
  unfold Portable
  rw [mul_zero,zero_add,zero_add]
  refine ⟨d,e,B,μ,g,u,hb,f,m,h,j,lo,hi,?_⟩
  intro v hv
  rw [show 3*R = R+2*R by ring]
  exact back_length hr hr (hb hv) m

lemma shift (orig : Portable S R 0 q Q a D F) (hr : 0 ≤ R)
    (hv : v ∈ ball S l) (hl : 0 ≤ l) (h : P ⊆ Many.back F v.val) :
    Portable S R l q Q a (Many.back D v.val) P := by
  obtain ⟨d,e,B,μ,g,k,m,f,u,fix,j,b,z,_⟩ := orig
  simp only [mul_zero,zero_add] at m u
  refine ⟨by unfold DenseSet;rw [Many.back_card];exact d,
    by unfold DenseSet;rw [Many.back_card];exact e,
    shifted B v,resample μ v,back v g,k.shift _,?_,?_,?_,?_,?_,?_,by rwa [back_card],?_⟩
  · intro y hy
    obtain ⟨y,mem,rfl⟩ := mem_image.mp hy
    rw [add_comm]
    exact back_length hl hr hv (m mem)
  · intro y hy x hx
    obtain ⟨y,mem,rfl⟩ := mem_image.mp hy
    exact back_at.mpr (f _ mem _ (Many.back_mem.mp (h hx)))
  · rw [add_comm]
    exact back_length hl hr hv u
  · exact fun x hx => back_fixed.mpr (fix (Many.back_mem.mp (h hx)))
  · intro x hx
    rw [Many.back_mem,back_val]
    exact j _ (Many.back_mem.mp hx)
  · have eq : Many.back D v.val ∩ fixed (back v g) = Many.back (D ∩ fixed g) v.val := by
      ext;simp only [mem_inter,Many.back_mem,back_fixed]
    rwa [eq,Many.back_card]
  intro y hy
  obtain ⟨y,mem,rfl⟩ := mem_image.mp hy
  exact ShiftPrice.cost hl hr hv (m mem) u

def Good (S : Finset (A n)) (R q Q : ℝ) (a z : ℕ) (F : Finset (Fin n))
    (i : ℕ) (l : ℝ) (D P : Finset (Fin n)) : Prop :=
  0 ≤ l ∧ Portable S R l q Q a D P ∧ Reserve q F D i ∧ P ⊆ F ∧ (2:ℝ)^i ≤ q^z

lemma system (t : Size n q) (hr : 0 ≤ R) (orig : Portable S R 0 q Q a W F)
    (f : q^p ≤ (F.card:ℝ)) (hp : 214 ≤ p) (ha : 802 ≤ a) (hz : 14 ≤ z)
    (budget : z+1002 ≤ p+a) : RouteSquare.System S R q Q (Good S R q Q a z F) := by
  constructor
  · rintro i l D P ⟨_,⟨d,e,B,μ,g,u,hb,k,m,h,j,b,c,_⟩,_⟩
    exact ⟨d,e,B,μ,g,u,hb,k,m,h,j,(pow_le_pow_right₀ t.one ha).trans b,c⟩
  rintro i l D P ⟨hl,cur,e,sub,width⟩
  have half : (2:ℝ)^i ≤ q^z := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_succ i)).trans width
  refine ⟨⟨hl,cur,e.mono (Nat.le_succ i),sub,half⟩,?_⟩
  obtain ⟨_,_,B,μ,g,u,hb,k,m,h,j,b,c,cost⟩ := cur
  have many : q^(p-1) ≤ ((F ∩ D).card:ℝ) := by
    have e0 := e.mono (Nat.zero_le _)
    unfold Reserve at e0
    rw [Nat.cast_zero,zero_mul,add_zero] at e0
    linarith only [e0,f,t.step (show p-1 < p by omega),pow_pos t.pos (p-1)]
  have gain := u.enough t (inter_subset_right (s₁:=F)) (inter_subset_left (s₂:=fixed g))
    many b hz (by omega)
  have loss := wide_few_lost t u orig.2.1 j c ((pow_le_pow_right₀ t.one hp).trans f)
  obtain ⟨v,hv,y,mv⟩ := μ.avoid_two gain loss (by norm_num)
  have pins : (((2:ℕ)^i:ℕ):ℝ) ≤ q^z := by push_cast;exact half
  obtain ⟨X,hX⟩ := pin_in _ (Nat.cast_le (α:=ℝ) |>.mp (pins.trans (not_not.mp y)))
  let Y := back v g
  have sf : labels X ⊆ F := fun _ hx => (mem_inter.mp (mem_intersect.mp (hX hx)).1).1
  have zf : P ∪ labels X ⊆ F := union_subset sub sf
  refine ⟨Many.back W Y.val,X,fun _ hx => (mem_inter.mp (mem_intersect.mp (hX hx)).1).2,
    by positivity,?_,Reserve.next e (Nat.lt_succ_self i) (not_not.mp mv),zf,half⟩
  apply shift orig hr (cost v hv) (by positivity)
  intro x hx
  have fixedY : x ∈ fixed Y := by
    rw [back_fixed]
    rcases mem_union.mp hx with i|j
    · rw [k _ hv _ i]
      exact h i
    exact (mem_inter.mp (mem_intersect.mp (hX j)).2).2
  rw [Many.back_mem,mem_fixed.mp fixedY]
  exact zf hx


lemma full (t : Size n q) (pos : 0 < Q) :
    DenseSet (univ : Finset (Fin n)) Q := by
  unfold DenseSet
  rw [card_univ,Fintype.card_fin]
  linarith only [mul_pos (inv_pos.mpr (pow_pos pos 6)) t.large.pos]

theorem volume_step (hn : Room n) (t : Size n q) (hr : 0 < r)
    (level : Level S r (start n)) (hg : g ∈ ball S ((1000*log (n:ℝ))^2*r))
    (lo : q^a ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990)
    (orig : Portable S (q^(z+1)*r) 0 q (q^w) a W F)
    (f : q^p ≤ (F.card:ℝ)) (hp : 214 ≤ p) (ha : 802 ≤ a) (hz : 20 ≤ z)
    (top : z ≤ 200) (zw : z ≤ 2*w) (budget : z+1002 ≤ p+a) :
    (⌈q^z⌉₊:ℝ)/10 ≤ volume S (q^(3*z+2)*r) := by
  have qp := t.pos
  obtain ⟨i,wide,width,dep,price,fit⟩ := RouteBudget.choose_depth hn t hz top zw
  have small := (Nat.le_ceil ((1000*log (n:ℝ))^2)).trans t.levels
  have big : q ≤ q^(z+1) := le_self_pow₀ t.one (by omega)
  have up := mul_le_mul_of_nonneg_right big hr.le
  have u := (le_mul_of_one_le_left hr.le t.one).trans up
  have root : Portable S (q^(z+1)*r) 0 q (q^w) a univ ∅ := by
    obtain ⟨h,μ,c⟩ := level
    exact base (by positivity) (full t (by positivity)) (full t t.pos)
      (t.exact_kernel c h (by have := t.large.start_low; omega)) (ball_mono u)
      (fun _ _ _ e => False.elim (notMem_empty _ e))
      (ball_mono ((mul_le_mul_of_nonneg_right small hr.le).trans up) hg)
      (empty_subset _) (fun _ _ => mem_univ _) (by rwa [univ_inter]) hi
  have sys := system t (by positivity) orig f hp ha (show 14 ≤ z by omega) budget
  have reach := RouteSquare.reaches t (le_self_pow₀ t.one (by omega : w ≠ 0))
    (by positivity) sys ⟨le_rfl,root,reserve_full_fast t dep,empty_subset _,width⟩ wide
  refine (RouteBudget.volume_of_reaches price fit reach).trans (volume_le (ball_mono ?_))
  calc
    _ ≤ q*(q^z)^2*(q^(z+1)*r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by linarith only [t.big]) (pow_le_pow_left₀ (by positivity) width 2)
        (by positivity) qp.le
    _ = q^(3*z+2)*r := by
      rw [← mul_assoc,← pow_mul,← pow_succ',← pow_add,show z*2+1+(z+1) = 3*z+2 by omega]

end Diameter250.Faster.Independent.PhaseShift
end
