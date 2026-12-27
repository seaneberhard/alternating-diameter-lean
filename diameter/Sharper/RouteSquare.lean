import ShiftPrice
import Faster.Routes

/-! Dyadic routing with a common conjugator. The pair law is measured at
scale q, while the fraction of missing letters is at most Q⁻⁶. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.RouteSquare
open Classical Babai.Alt.Nest Babai.Alt.Paths

variable {n i k b : ℕ} {S B : Finset (A n)} {D P W : Finset (Fin n)}
    {r s R l q Q : ℝ} {μ : Babai.Law B}
    {Good : ℕ → ℝ → Finset (Fin n) → Finset (Fin n) → Prop}

/-- A phase can be reused for the two prefix routes. The third route
uses the original phase shifted by the new conjugator. -/
structure System (S : Finset (A n)) (R q Q : ℝ)
    (Good : ℕ → ℝ → Finset (Fin n) → Finset (Fin n) → Prop) : Prop where
  phase : ∀ {i l D P}, Good i l D P → DenseSet D Q ∧ WidePhase S (2*l+R) q D P
  step : ∀ {i l D P}, Good (i+1) l D P → Good i l D P ∧
    ∃ (D' : Finset (Fin n)) (X : Tuples n (2^i)),
      labels X ⊆ D ∧ Good i (2*l+3*R) D' (P ∪ labels X)

/-- The radius is the full word length. -/
def Routed (S : Finset (A n)) (r Q : ℝ) (D P : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ X Y : Tuples n k, inside X D → inside Y D →
    ∃ μ : Babai.Law (target S r P X Y), SpareFast μ D Q X

/-- Keep the direct two-letter bound of Kernel.trim. Its right hand
side does not charge any missing letters. -/
private lemma trim (u : Kernel μ D q) (t : Size n q) {x y : Fin n} (hx : x ∈ D) (hy : y ∈ D) :
    0 < μ.prob (fun g => g.val x = y) ∧
    ∀ z ∈ D, z ≠ x → ∀ W : Finset (Fin n),
      μ.prob (fun g => g.val x = y ∧ g.val z ∈ W) ≤
        μ.prob (fun g => g.val x = y) * (8*(W.card/(n:ℝ))) := by
  have np := t.large.pos
  have dp : 0 < (D.card:ℝ) := by linarith [u.large]
  have low : 1/2 / (D.card:ℝ) ≤ μ.prob (fun g => g.val x = y) :=
    le_trans (div_le_div_of_nonneg_right (by linarith only [t.tiny (by decide : 0 < 14)]) dp.le)
      (u.lower _ hx _ hy)
  refine ⟨lt_of_lt_of_le (by positivity) low,fun z hz ne W => ?_⟩
  refine (μ.union_bound W (fun a g => g.val x = y ∧ g.val z = a)
    (fun g _ d => ⟨_,d.2,d.1,rfl⟩) (fun _ _ => u.pair x hx z hz ne.symm y _)).trans ?_
  have e : (1+(q^14)⁻¹)/(D.card:ℝ)^2 ≤ 2/(D.card:ℝ)^2 :=
    div_le_div_of_nonneg_right (by linarith only [t.small 14]) (by positivity)
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right low (by positivity)))
  field_simp
  linarith only [mul_le_mul_of_nonneg_left u.large (Nat.cast_nonneg (α:=ℝ) W.card)]

private lemma route_one (t : Size n q) (a : WidePhase S r q D P) (grow : r ≤ s) :
    Routed S s Q D P 1 := by
  obtain ⟨_,B,μ,_,u,hb,f,_⟩ := a
  intro X Y hx hy
  obtain ⟨p,c⟩ := trim u t (hx 0) (hy 0)
  have sub : B.filter (fun v => v.val (X 0) = Y 0) ⊆ target S s P X Y := by
    intro v hv
    obtain ⟨b,e⟩ := mem_filter.mp hv
    refine target_mem.mpr ⟨ball_mono grow (hb b),fun z hz => mem_fixed.mpr (f _ b _ hz),
      Function.Embedding.ext fun i => ?_⟩
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact e
  refine ⟨(μ.givenEvent p).enlarge sub,?_⟩
  intro z hz ne W
  apply (μ.cond_cap p (c z hz (ne 0) W)).trans
  simp only [routePrice,Nat.cast_one,one_pow]
  linarith only [show 0 ≤ W.card/(n:ℝ) by positivity,show 0 ≤ (Q^6)⁻¹ by positivity]

private lemma lost (np : 0 < (n:ℝ)) (d : DenseSet W Q) (b : ℕ) :
    routePrice Q b Wᶜ ≤ 10*(2*(b:ℝ)^2+1)*(Q^6)⁻¹ := by
  have a := (div_le_iff₀ np).mpr d.lost
  unfold routePrice
  linarith only [a]

private lemma total (np : 0 < (n:ℝ)) (qp : 0 < Q) (d : DenseSet W Q)
    (bl : 1 ≤ b) (bq : 4*(b:ℝ) ≤ Q^2) :
    b * routePrice Q b Wᶜ ≤ 1/2 := by
  have b1 : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr bl)
  have lb : (b:ℝ) ≤ Q^2/4 := by linarith only [bq]
  have loss : routePrice Q b Wᶜ ≤ 30*(b:ℝ)^2*(Q^6)⁻¹ := by
    apply (lost np d b).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [b1]) (by positivity)
  calc
    _ ≤ b*(30*(b:ℝ)^2*(Q^6)⁻¹) := mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg _)
    _ ≤ (Q^2/4)*(30*(Q^2/4)^2*(Q^6)⁻¹) := by gcongr
    _ = 30/64 := by field_simp; ring
    _ ≤ 1/2 := by norm_num

variable {I J Z T T' : Tuples n b}

private lemma safe_tail (h : Routed S r Q D P b) (np : 0 < (n:ℝ)) (qp : 0 < Q)
    (d : DenseSet W Q) (bl : 1 ≤ b) (bq : 4*(b:ℝ) ≤ Q^2)
    (a : inside I D) (c : inside Z D) (f : inside T D) (e : Apart I T) :
    ∃ μ : Babai.Law (safe S r P I Z T W),
      ∀ x ∈ D, (∀ i, x ≠ I i) → μ.prob (fun v => v.val x ∉ W) ≤ 2*routePrice Q b Wᶜ := by
  obtain ⟨μ,w⟩ := h I Z a c
  have p : 1/2 ≤ μ.prob (fun v => inside (v • T) W) := by
    have u : μ.prob (fun v => ¬inside (v • T) W) ≤ 1/2 := by
      refine le_trans ?_ (total np qp d bl bq)
      have z := μ.union_bound (P:=fun v => ¬inside (v • T) W)
        univ (fun i v => v.val (T i) ∈ Wᶜ) (fun v _ h => by
          unfold inside at h
          push Not at h
          obtain ⟨i,hi⟩ := h
          exact ⟨i,mem_univ _,mem_compl.mpr hi⟩)
        (fun i _ => w _ (f i) (fun j => (e j i).symm) Wᶜ)
      rwa [card_univ,Fintype.card_fin] at z
    rw [μ.complement] at u
    linarith only [u]
  have u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) p
  refine ⟨μ.givenEvent u,fun x hx off => ?_⟩
  apply (μ.cond_double u p _).trans
  exact mul_le_mul_of_nonneg_left ((μ.prob_mono fun _ _ h => mem_compl.mpr h).trans
    (w _ hx off Wᶜ)) (by norm_num)

private lemma price_join (np : 0 < (n:ℝ)) (d : DenseSet W Q) (bl : 1 ≤ b)
    (A : Finset (Fin n)) :
    2*routePrice Q b Wᶜ + routePrice Q b A ≤ routePrice Q (b+b) A := by
  have b1 : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr bl)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (lost np d b)
    (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  unfold routePrice
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ (Q^6)⁻¹)]

private lemma tail_branch {X Y : Tuples n (b+b)} {u w : A n}
    (e : cut b b X = (I,T)) (f : cut b b Y = (J,T'))
    (hu : u ∈ safe S r P I Z T W) (hw : w ∈ safe S r P J Z T' W)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (tail : Routed S s Q W (P ∪ labels Z) b) :
    ∃ ν : Babai.Law (target S (r+s+r) P X Y),
      ∀ x, (∀ i, x ≠ T i) → ∀ A : Finset (Fin n),
        ν.prob (fun g => g.val x ∈ A) ≤ bit (u.val x ∉ W) + routePrice Q b A := by
  obtain ⟨a,h₁⟩ := safe_mem.mp hu
  obtain ⟨c,h₂⟩ := safe_mem.mp hw
  obtain ⟨μ,sp⟩ := tail _ _ h₁ h₂
  refine ⟨μ.push (glue u w) ?_,fun x hx A => prob_glue_fast sp w hx A⟩
  exact fun _ hh => target_glue e f a c hh hr hs

/-- Condition both prefix routes before choosing the tail. A single
admissible target-prefix route suffices. -/
theorem join (np : 0 < (n:ℝ)) (qp : 0 < Q) (d : DenseSet W Q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (bl : 1 ≤ b) (bq : 4*(b:ℝ) ≤ Q^2)
    (pre : Routed S r Q D P b) (tail : Routed S s Q W (P ∪ labels Z) b)
    (z : labels Z ⊆ D) : Routed S (r+s+r) Q D P (b+b) := by
  intro X Y hx hy
  obtain ⟨I,T,e⟩ : ∃ X' T, cut b b X = (X',T) := ⟨_,_,rfl⟩
  obtain ⟨J,T',f⟩ : ∃ X' T, cut b b Y = (X',T) := ⟨_,_,rfl⟩
  obtain ⟨a,c,p,off⟩ := split_tuple e hx
  obtain ⟨a',c',p',_⟩ := split_tuple f hy
  have zd : inside Z D := fun _ => z labels_mem
  obtain ⟨μ,u⟩ := safe_tail pre np qp d bl bq a zd c p
  obtain ⟨ν,_⟩ := safe_tail pre np qp d bl bq a' zd c' p'
  obtain ⟨w,hw⟩ := ν.nonempty
  obtain ⟨v,hv⟩ := μ.choose_branch (fun _ hu => tail_branch e f hu hw hr hs tail)
  refine ⟨μ.bind v,?_⟩
  intro x hxd h A
  obtain ⟨i,j⟩ := off x h
  rw [Babai.Law.bind_prob]
  apply le_trans (μ.mono (fun y hy => hv y hy x j A))
  rw [μ.mean_add,μ.const]
  exact (add_le_add (u x hxd i) le_rfl).trans (price_join np d bl A)

theorem routes (t : Size n q) (hq : q ≤ Q) (hr : 0 ≤ R) (sys : System S R q Q Good)
    (hl : 0 ≤ l) (h : Good i l D P) (hk : 4*((2:ℝ)^i) ≤ Q^2) :
    Routed S (2*((2:ℝ)^i)^2*(l+3*R)) Q D P (2^i) := by
  induction i generalizing l D P with
  | zero =>
    rw [pow_zero (2:ℕ)]
    exact route_one t (sys.phase h).2 (by rw [pow_zero]; linarith only [hr])
  | succ i ih =>
    obtain ⟨keep,D',X,z,next⟩ := sys.step h
    rw [pow_succ] at hk
    have half : 4*(2:ℝ)^i ≤ Q^2 := by linarith only [hk, sq_nonneg Q]
    have bl : 1 ≤ (2:ℕ)^i := one_le_pow₀ (by decide)
    have bq : 4*((↑((2:ℕ)^i)):ℝ) ≤ Q^2 := by exact_mod_cast half
    have both := join t.large.pos (t.pos.trans_le hq) (sys.phase next).1
      (by positivity) (by positivity) bl bq
      (ih hl keep half) (ih (by positivity) next half) z
    rw [pow_succ (2:ℕ), Nat.mul_two, pow_succ (2:ℝ)]
    convert both using 1
    ring

theorem reaches (t : Size n q) (hq : q ≤ Q) (hr : 0 ≤ R) (sys : System S R q Q Good)
    (h : Good i 0 univ ∅) (hk : 4*((2:ℝ)^i) ≤ Q^2) :
    Reaches (ball S (6*((2:ℝ)^i)^2*R)) (Tuples n (2^i)) := by
  have all := routes t hq hr sys le_rfl h hk
  rw [show 2*((2:ℝ)^i)^2*(0+3*R) = 6*((2:ℝ)^i)^2*R by ring] at all
  intro X g
  obtain ⟨μ,_⟩ := all X (g • X) (fun _ => mem_univ _) (fun _ => mem_univ _)
  obtain ⟨v,hv⟩ := μ.nonempty
  obtain ⟨a,_,e⟩ := target_mem.mp hv
  exact ⟨v,a,e⟩

end Diameter250.Faster.Independent.RouteSquare
end
