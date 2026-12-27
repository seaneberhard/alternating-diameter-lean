import Faster.Reserve

/-!
# Routing a longer tuple

An extra letter can fail to enter the next orbit at the prefix stage.
Otherwise its chance of landing in a given set is controlled by the tail
law. Thus only the error for leaving the orbit needs to grow with the
tuple length. The shorter half is used twice, giving a fifth power for the word length.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster
open Classical Babai.Alt.Nest Babai.Alt.Paths

variable {n k b m : ℕ} {S B : Finset (A n)} {u w : A n}
    {F D W P Q : Finset (Fin n)} {x : Fin n} {r R q : ℝ}
    {μ : Babai.Law B}
    {I J Z : Tuples n b} {T T' : Tuples n m} {X₀ Y₀ : Tuples n (b+m)}

def routePrice (q : ℝ) (k : ℕ) (W : Finset (Fin n)) :=
  10 * (2 * (k:ℝ)^2 * (q^6)⁻¹ + W.card/n)

def SpareFast (μ : Babai.Law B) (D : Finset (Fin n)) (q : ℝ) (X : Tuples n k) : Prop :=
  ∀ x ∈ D, (∀ i, x ≠ X i) → ∀ W : Finset (Fin n),
    μ.prob (fun v => v.val x ∈ W) ≤ routePrice q k W

def RoutesFast (S : Finset (A n)) (R q : ℝ) (D P : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ X Y : Tuples n k, inside X D → inside Y D →
    ∃ μ : Babai.Law (target S ((k:ℝ)^5*R) P X Y), SpareFast μ D q X

private lemma route_one_fast (t : Size n q) (a : WidePhase S R q D P) :
    RoutesFast S R q D P 1 := by
  intro X Y hx hy
  have one := wide_route_one t a X Y hx hy
  rw [show ((1:ℕ):ℝ)^8*R = ((1:ℕ):ℝ)^5*R by simp] at one
  obtain ⟨μ,sp⟩ := one
  refine ⟨μ,fun x h off W => (sp x h off W).trans ?_⟩
  simp only [price,routePrice,Nat.cast_one,one_pow]
  linarith only [show 0 ≤ (q^6)⁻¹ by positivity]

lemma routePrice_lost (t : Size n q) (d : DenseSet D q) (b : ℕ) :
    routePrice q b Dᶜ ≤ 10*(2*(b:ℝ)^2+1)*(q^6)⁻¹ := by
  have a := (div_le_iff₀ t.large.pos).mpr d.lost
  unfold routePrice
  linarith only [a]

lemma routePrice_total (t : Size n q) (d : DenseSet D q) (bl : 1 ≤ b)
    (l : 4*(b:ℝ) ≤ q^2) (h : 4*(m:ℝ) ≤ q^2) :
    m*routePrice q b Dᶜ ≤ 1/2 := by
  have p := t.pos
  have b1 : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr bl)
  have lb : (b:ℝ) ≤ q^2/4 := by linarith only [l]
  have lm : (m:ℝ) ≤ q^2/4 := by linarith only [h]
  have loss : routePrice q b Dᶜ ≤ 30*(b:ℝ)^2*(q^6)⁻¹ := by
    apply (routePrice_lost t d b).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [b1]) (by positivity)
  calc
    _ ≤ m*(30*(b:ℝ)^2*(q^6)⁻¹) := mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg _)
    _ ≤ (q^2/4)*(30*(q^2/4)^2*(q^6)⁻¹) := by gcongr
    _ = 30/64 := by field_simp <;> ring
    _ ≤ 1/2 := by norm_num

lemma SpareFast.tails (h : SpareFast μ D q I) (t : Size n q) (d : DenseSet W q)
    (bl : 1 ≤ b) (l : 4*(b:ℝ) ≤ q^2) (m' : 4*(m:ℝ) ≤ q^2) (a : inside T D) (e : Apart I T) :
    1/2 ≤ μ.prob (fun v => inside (v • T) W) := by
  have u : μ.prob (fun v => ¬inside (v • T) W) ≤ 1/2 := by
    refine le_trans ?_ (routePrice_total t d bl l m')
    have z := μ.union_bound (P:=fun v => ¬inside (v • T) W)
      univ (fun i v => v.val (T i) ∈ Wᶜ) (fun v _ h => by
        unfold inside at h
        push Not at h
        obtain ⟨i,hi⟩ := h
        exact ⟨i,mem_univ _,mem_compl.mpr hi⟩)
      (fun i _ => h _ (a i) (fun j => (e j i).symm) Wᶜ)
    rwa [card_univ,Fintype.card_fin] at z
  rw [μ.complement] at u
  linarith

lemma RoutesFast.safe_tail (h : RoutesFast S R q D P b) (t : Size n q) (d : DenseSet W q)
    (bl : 1 ≤ b) (l : 4*(b:ℝ) ≤ q^2) (m' : 4*(m:ℝ) ≤ q^2)
    (a : inside I D) (c : inside Z D) (f : inside T D) (e : Apart I T) :
    ∃ μ : Law (safe S ((b:ℝ)^5*R) P I Z T W),
      ∀ x ∈ D, (∀ i, x ≠ I i) → μ.prob (fun v => v.val x ∉ W) ≤ 2*routePrice q b Wᶜ := by
  obtain ⟨μ,w⟩ := h I Z a c
  have p := w.tails t d bl l m' f e
  have u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) p
  refine ⟨μ.givenEvent u,fun x hx off => ?_⟩
  apply (μ.cond_double u p _).trans
  exact mul_le_mul_of_nonneg_left ((μ.prob_mono fun _ _ h => mem_compl.mpr h).trans
    (w _ hx off Wᶜ)) (by norm_num)

lemma glue_price_fast (t : Size n q) (d : DenseSet D q) (bl : 1 ≤ b) (bm : b ≤ m)
    (W : Finset (Fin n)) :
    2*routePrice q b Dᶜ + routePrice q m W ≤ routePrice q (b+m) W := by
  have b1 : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr bl)
  have mul := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bm) (Nat.cast_nonneg (α:=ℝ) b)
  have e : 2*(2*(b:ℝ)^2+1) + 2*(m:ℝ)^2 ≤ 2*((b:ℝ)+m)^2 := by
    linarith only [b1,mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (routePrice_lost t d b)
    (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  unfold routePrice
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (q^6)⁻¹)]

lemma prob_glue_fast (sp : SpareFast μ Q q (u • T)) (w : A n) (hx : ∀ i, x ≠ T i)
    (W : Finset (Fin n)) :
    μ.prob (fun h => (glue u w h).val x ∈ W) ≤ bit (u.val x ∉ Q) + routePrice q m W := by
  by_cases h : u.val x ∈ Q
  · have f := sp _ h (fun i => u.val.injective.ne (hx i)) (Many.back W w.val.symm)
    simp only [Many.back_mem,routePrice,Many.back_card] at f
    rw [bit_no (not_not.mpr h),zero_add]
    exact f
  rw [bit_yes h]
  apply (μ.prob_le_one _).trans
  unfold routePrice
  exact le_add_of_nonneg_right (by positivity)

private lemma glue_length_fast (hr : 0 ≤ R) (bk : 2*b ≤ k) (mk : 3*m ≤ 2*k) :
    (b:ℝ)^5*R+(m:ℝ)^5*(7*R)+(b:ℝ)^5*R ≤ (k:ℝ)^5*R := by
  have a : 2*(b:ℝ) ≤ k := by exact_mod_cast bk
  have c : 3*(m:ℝ) ≤ 2*k := by exact_mod_cast mk
  have d := pow_le_pow_left₀ (by positivity) a 5
  have e := pow_le_pow_left₀ (by positivity) c 5
  linarith only [mul_le_mul_of_nonneg_right d hr,mul_le_mul_of_nonneg_right e hr,
    mul_nonneg (show 0 ≤ (k:ℝ)^5 by positivity) hr]

lemma tail_branch_fast (e : cut b m X₀ = (I,T)) (f : cut b m Y₀ = (J,T'))
    (hu : u ∈ safe S ((b:ℝ)^5*R) P I Z T Q) (hw : w ∈ safe S ((b:ℝ)^5*R) P J Z T' Q)
    (hr : 0 ≤ R) (bk : 2*b ≤ b+m) (mk : 3*m ≤ 2*(b+m))
    (l : RoutesFast S (7*R) q Q (P ∪ labels Z) m) :
    ∃ ν : Law (target S (((b+m:ℕ):ℝ)^5*R) P X₀ Y₀),
      ∀ x, (∀ i, x ≠ T i) → ∀ W : Finset (Fin n),
        ν.prob (fun g => g.val x ∈ W) ≤ bit (u.val x ∉ Q) + routePrice q m W := by
  obtain ⟨a,b⟩ := safe_mem.mp hu
  obtain ⟨c,d⟩ := safe_mem.mp hw
  obtain ⟨μ,sp⟩ := l _ _ b d
  refine ⟨μ.push (glue u w) ?_,fun x hx W => prob_glue_fast sp w hx W⟩
  intro h hh
  obtain ⟨z,y⟩ := target_mem.mp (target_glue e f a c hh (by positivity) (by positivity))
  exact target_mem.mpr ⟨ball_mono (glue_length_fast hr bk mk) z,y⟩

lemma routes_join_fast (t : Size n q) (hr : 0 ≤ R) (d : DenseSet Q q)
    (bl : 1 ≤ b) (bm : b ≤ m) (bk : 2*b ≤ b+m) (mk : 3*m ≤ 2*(b+m))
    (bq : 4*(b:ℝ) ≤ q^2) (mq : 4*(m:ℝ) ≤ q^2)
    (l : RoutesFast S R q D P b) (l' : RoutesFast S (7*R) q Q (P ∪ labels Z) m)
    (z : labels Z ⊆ D) :
    RoutesFast S R q D P (b+m) := by
  intro X Y hx hy
  obtain ⟨I,T,e⟩ : ∃ X' T, cut b m X = (X',T) := ⟨_,_,rfl⟩
  obtain ⟨J,T',f⟩ : ∃ X' T, cut b m Y = (X',T) := ⟨_,_,rfl⟩
  obtain ⟨a,c,p,off⟩ := split_tuple e hx
  obtain ⟨a',c',p',_⟩ := split_tuple f hy
  have zd : inside Z D := fun _ => z labels_mem
  obtain ⟨μ,u⟩ := l.safe_tail t d bl bq mq a zd c p
  obtain ⟨ν,_⟩ := l.safe_tail t d bl bq mq a' zd c' p'
  obtain ⟨w,hw⟩ := ν.nonempty
  obtain ⟨v,hv⟩ := μ.choose_branch (fun _ hu => tail_branch_fast e f hu hw hr bk mk l')
  refine ⟨μ.bind v,?_⟩
  intro x hxd h W
  obtain ⟨i,j⟩ := off x h
  rw [Law.bind_prob]
  apply le_trans (μ.mono (fun y hy => hv y hy x j W))
  rw [μ.mean_add,μ.const]
  exact (add_le_add (u x hxd i) le_rfl).trans (glue_price_fast t d bl bm W)

theorem wide_routing_strong (t : Size n q) (orig : WidePhase S r q W F) (p : 0 ≤ r)
    (f : q^214 ≤ (F.card:ℝ)) (h : r ≤ R) (a : WidePhase S R q D P) (sub : P ⊆ F)
    (e : ReserveFast q F D k) (hk : 1 ≤ k) (kq : 4*(k:ℝ) ≤ q^2) :
    RoutesFast S R q D P k := by
  induction k using Nat.strong_induction_on generalizing R D P with
  | ind k ih =>
    by_cases one : k = 1
    · subst k;exact route_one_fast t a
    obtain ⟨b,m,rfl,bl,ml,bm,bk,mk⟩ : ∃ b m : ℕ, k = b+m ∧ 1 ≤ b ∧ 1 ≤ m ∧
        b ≤ m ∧ 2*b ≤ b+m ∧ 3*m ≤ 2*(b+m) :=
      ⟨k/2,k-k/2,by omega,by omega,by omega,by omega,by omega,by omega⟩
    have bv : b < b+m := by omega
    have mv : m < b+m := by omega
    have bq : 4*(b:ℝ) ≤ q^2 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bv.le) (by norm_num : (0:ℝ) ≤ 4)).trans kq
    have mq : 4*(m:ℝ) ≤ q^2 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mv.le) (by norm_num : (0:ℝ) ≤ 4)).trans kq
    obtain ⟨Q,Z,z,s,d,x⟩ := wide_prepare_fast t orig p h f a sub e bq mv
    exact routes_join_fast t (p.trans h) d.1 bl bm bk mk bq mq
      (ih b bv h a sub (e.mono bv.le) bl bq) (ih m mv (by linarith) d s x ml mq) z

lemma RoutesFast.volume (a : RoutesFast S R q univ ∅ k) (hn : k+8 ≤ n) :
    2*(k:ℝ) ≤ volume S ((k:ℝ)^5*R) := by
  let x : Tuples n k := Fin.castLEEmb (by omega)
  have h : univ ⊆ reachable S x ((k:ℝ)^5*R) := by
    intro y _
    obtain ⟨μ,_⟩ := a x y (fun _ => mem_univ _) (fun _ => mem_univ _)
    obtain ⟨g,hg⟩ := μ.nonempty
    obtain ⟨w,_,d⟩ := target_mem.mp hg
    exact mem_reachable.mpr ⟨g,w,d⟩
  have u := (card_le_card h).trans (show (reachable S x ((k:ℝ)^5*R)).card ≤
    (ball S ((k:ℝ)^5*R)).card from @card_image_le _ _ _ _ (fun _ _ => Classical.propDecidable _))
  rw [card_univ,tuple_card] at u
  have b : ((3:ℝ)^2)^k ≤ (ball S ((k:ℝ)^5*R)).card := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 3^2 ≤ n+1-k) k).trans
      ((Nat.pow_sub_le_descFactorial n k).trans u)
  have v := log_le_log (by positivity) b
  rw [log_pow,log_pow,Nat.cast_ofNat] at v
  apply le_trans _ v
  linarith only [mul_le_mul_of_nonneg_left log_three (Nat.cast_nonneg (α:=ℝ) k)]

/-- Keep the original volume and transport consequences of Routes. -/
theorem wide_routing_fast (t : Size n q) (orig : WidePhase S r q W F) (p : 0 ≤ r)
    (f : q^214 ≤ (F.card:ℝ)) (h : r ≤ R) (a : WidePhase S R q D P) (sub : P ⊆ F)
    (e : ReserveFast q F D k) (hk : 1 ≤ k) (kq : 4*(k:ℝ) ≤ q^2) :
    Routes S R q D P k := by
  by_cases one : k = 1
  · subst k;exact wide_route_one t a
  have kl : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have low : 2 ≤ (k:ℝ)^2 := by nlinarith only [kl]
  have high : 2*(k:ℝ)^2 ≤ (k:ℝ)^4 := by
    linarith only [mul_le_mul_of_nonneg_right low (sq_nonneg (k:ℝ))]
  have kw : 1 ≤ (k:ℝ)^4 := one_le_pow₀ (Nat.one_le_cast.mpr hk)
  intro X Y hx hy
  obtain ⟨μ,sp⟩ := wide_routing_strong t orig p f h a sub e hk kq X Y hx hy
  have grow : (k:ℝ)^5*R ≤ (k:ℝ)^8*R :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hk) (by decide)) (p.trans h)
  have subTarget : target S ((k:ℝ)^5*R) P X Y ⊆ target S ((k:ℝ)^8*R) P X Y := by
    intro v hv
    obtain ⟨a,b,c⟩ := target_mem.mp hv
    exact target_mem.mpr ⟨ball_mono grow a,b,c⟩
  refine ⟨μ.enlarge subTarget,fun x hd off A' => (sp x hd off A').trans ?_⟩
  unfold routePrice price
  linarith only [mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ (q^6)⁻¹),
    mul_le_mul_of_nonneg_right kw (by positivity : 0 ≤ A'.card/(n:ℝ))]

end Diameter250.Faster
end
