import Route.Step04

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Improved, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Improved/WatchPairs.lean -/
/-!
# Bounding the probability of a surviving alternative
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


lemma vote_pos (ha : 0 ≤ a) (F : Rows n) (x y : Fin n) (σ : A n) :
    1 ≤ vote a F x y σ :=
  le_add_of_nonneg_right (mul_nonneg ha (bit_pos _))

lemma survive {μ : Babai.Law (ball S r)} (h : Draw μ) (hm : 0 ≤ r) (ha1 : 1 ≤ a) (xy : x ≠ y)
    (T : Finset (Fin n)) (j m : ℕ) :
    a^j * (μ.iid m).prob (fun v => j ≤ hits (limited S (10*r) T (n/a)) x v ∧
      y ∈ imagesAt S (8*r) (collect T v) x) ≤ (4:ℝ)^m := by
  have ha := zero_lt_one.trans_le ha1
  let f := vote a (shortRows S r T a) x y
  have l : ∀ g, 1 ≤ f g := vote_pos ha.le _ _ _
  have p : 0 ≤ μ.mean f := μ.lower _ _ fun g _ => zero_le_one.trans (l g)
  have c : μ.mean f ≤ 4 := vote_mean h xy ha (short_cap ha)
  have lim := pow_le_pow_left₀ p c m
  have d : (μ.iid m).mean (fun v => ∏ i, f (v i)) ≤ (4:ℝ)^m := by
    rw [μ.iid_product (fun _ g => f g),prod_const,card_univ,Fintype.card_fin]
    exact lim
  apply le_trans _ d
  apply (μ.iid m).markov (fun _ _ =>
    prod_nonneg fun _ _ => zero_le_one.trans (l _))
  intro v hv e
  apply (pow_le_pow_right₀ ha1 e.1).trans
  rw [hit_product]
  refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · split <;> positivity
  split
  · rename_i hi
    unfold f vote
    rw [bit_yes (listed hv hm e.2 i hi)]
    linarith
  exact l _

end Diameter250.Initial.Duo
end

/- Improved/ShortPoint.lean -/
/-!
# Few alternatives for most points by averaging over the relabellings
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def alternatives (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (x : Fin n) :=
  (imagesAt S r T x).erase x

def trusted (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (c : ℝ) :=
  univ.filter fun x => ((alternatives S r T x).card:ℝ) ≤ c

@[simp] lemma in_alt : y ∈ alternatives S r T x ↔ y ≠ x ∧ y ∈ imagesAt S r T x :=
  mem_erase

@[simp] lemma in_trust : x ∈ trusted S r T c ↔ ((alternatives S r T x).card:ℝ) ≤ c := by
  simp [trusted]

lemma Allowed.in_alt (hg : Allowed S r T g) (move : g.val x ≠ x) :
    g.val x ∈ alternatives S r T x := mem_erase.mpr ⟨move,hg.image x⟩

lemma trusted_mono (hc : a ≤ b) : trusted S r T a ⊆ trusted S r T b :=
  fun _ h => in_trust.mpr ((in_trust.mp h).trans hc)

variable {Ω : Type} {E : Finset Ω}

lemma few_bad (ν : Babai.Law E) (p : Ω → Prop) (J : Ω → Finset (Fin n))
    (hc : 0 < c) (rare : ν.prob (fun v => ¬ p v) ≤ 1/10000)
    (pair : ∀ y, ν.prob (fun v => p v ∧ y ∈ J v) ≤ c/n/10000) :
    ν.prob (fun v => ¬ ((J v).card:ℝ) ≤ c) ≤ 1/1000 := by
  have q : ν.mean (fun v => ((univ.filter fun y => p v ∧ y ∈ J v).card:ℝ)) ≤
      n*(c/n/10000) := by
    rw [ν.mean_count univ (fun y v => p v ∧ y ∈ J v)]
    simpa only [card_univ,Fintype.card_fin] using sum_real_upper univ
      (f:=fun y => ν.prob (fun v => p v ∧ y ∈ J v)) (fun y _ => pair y)
  have u := ν.markov (P:=fun v => p v ∧ ¬ ((J v).card:ℝ) ≤ c) (r:=c)
    (fun v _ => Nat.cast_nonneg (α:=ℝ) (univ.filter fun y => p v ∧ y ∈ J v).card)
    (fun v _ h => by simpa [h.1] using (not_le.mp h.2).le)
  have z : (n:ℝ)*(c/n/10000) ≤ c*(1/10000) := by
    by_cases hn : (n:ℝ) = 0
    · rw [hn,zero_mul];positivity
    exact le_of_eq (by field_simp)
  have b := le_of_mul_le_mul_left (u.trans (q.trans z)) hc
  refine (ν.split_le (P:=fun v => ¬ p v) (Q:=fun v => p v ∧ ¬ ((J v).card:ℝ) ≤ c)
    (fun v _ a => or_iff_not_imp_left.mpr (fun k => ⟨not_not.mp k,a⟩))).trans ?_
  linarith only [b,rare]

lemma most_points (ν : Babai.Law E) (J : Ω → Finset (Fin n))
    (e : ∀ x, ν.prob (fun v => x ∉ J v) ≤ 1/1000) :
    ∃ v ∈ E, (99/100:ℝ)*n ≤ (J v).card := by
  obtain ⟨v,hv,b⟩ := exists_max_image _ (fun v => ((J v).card:ℝ)) ν.nonempty
  refine ⟨v,hv,le_trans ?_ (ν.cap _ _ b)⟩
  have q : ν.mean (fun w => ((J w).card:ℝ)) = ∑ x, ν.prob (fun w => x ∈ J w) := by
    simpa only [filter_mem_eq_inter,univ_inter] using
      ν.mean_count univ (fun x w => x ∈ J w)
  rw [q]
  rw [mul_comm]
  have u : ((univ:Finset (Fin n)).card:ℝ) = n := by simp
  rw [← u]
  apply sum_real_lower
  intro x _
  have h := e x
  rw [ν.complement (fun v => x ∈ J v)] at h
  linarith only [h]

end Diameter250.Initial.Duo
end

/- Improved/CellLoss.lean -/
/-!
# Controlling the exceptional cells
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


lemma squareUpper (xy : x ≠ y) :
    (trials D.μ).mean (fun w => ((cell D.J D.Y x y w).card:ℝ)^2) ≤ 50*K^3 :=
  cell_moment D.draw D.cap xy D.one D.width D.scale D.factor D.hi
    (D.lo.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _)))
        (zero_le_one.trans D.one)))

lemma squareLower (xy : x ≠ y) :
    (trials D.μ).mean (fun w => ((cell D.F D.W x y w).card:ℝ)^2) ≤ 50*K^3 :=
  cell_moment D.draw (D.cap.down D.valid.sub) xy D.one D.width D.scale D.factor
    ((Nat.cast_le.mpr (card_le_card D.stable.sub)).trans D.hi)
    (D.lo.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _)))
        (zero_le_one.trans D.one)))

lemma mixed {i j : Fin n} (xy : x ≠ y) (ij : i ≠ j) :
    (trials D.μ).mean (fun w =>
      ((cell D.F D.W x y w).card:ℝ)*(cell D.J D.Y i j w).card) ≤ 50*K^3 := by
  let X := fun w => ((cell D.F D.W x y w).card:ℝ)
  let Y := fun w => ((cell D.J D.Y i j w).card:ℝ)
  have b := (trials D.μ).mono (f:=fun w => 2*(X w*Y w)) (g:=fun w => X w^2+Y w^2)
    (fun w _ => by linarith only [sq_nonneg (X w-Y w)])
  rw [(trials D.μ).scale,(trials D.μ).mean_add] at b
  change (trials D.μ).mean (fun w => X w*Y w) ≤ _
  have c : (trials D.μ).mean (fun w => X w^2) ≤ 50*K^3 := D.squareLower xy
  have d : (trials D.μ).mean (fun w => Y w^2) ≤ 50*K^3 := D.squareUpper ij
  linarith only [b,c,d]

def bill (T : Finset (Fin n)) (x y : Fin n) (w : Trial n) : ℝ :=
  ∑ i ∈ imagesAt S (10*r) T x,
    ∑ j ∈ (imagesAt S (10*r) T y).erase i, ((cell D.J D.Y i j w).card:ℝ)

def lost (T : Finset (Fin n)) (t : ℝ) (x y : Fin n) (w : Trial n) :=
    cell D.F D.W x y w \ limited S (10*r) (T ∪ D.guards w) t

lemma removed (hw : w ∈ ((ball S r ×ˢ ball S r) ×ˢ ball S r) ×ˢ ball S r)
    (xy : x ≠ y) (ht : 0 ≤ t) :
    t*((D.lost T t x y w).card:ℝ) ≤
      ((cell D.F D.W x y w).card:ℝ)*D.bill T x y w := by
  by_cases g : (D.lost T t x y w).Nonempty
  · obtain ⟨z,hz⟩ := g
    obtain ⟨e,v⟩ := mem_sdiff.mp hz
    have q : t ≤ D.bill T x y w :=
      (le_of_not_ge (fun h => v (in_limited.mpr h))).trans (D.determined hw xy e)
    rw [mul_comm t]
    exact mul_le_mul (Nat.cast_le.mpr (card_le_card sdiff_subset)) q ht (Nat.cast_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp g,card_empty,Nat.cast_zero,mul_zero]
  unfold bill
  positivity

lemma average_loss (xy : x ≠ y) (ht : 0 ≤ t) (hm : 0 ≤ M)
    (h : x ∈ limited S (10*r) T M) (j : y ∈ limited S (10*r) T M) :
    (trials D.μ).mean (fun w => t*((D.lost T t x y w).card:ℝ)) ≤
      M*(M*(50*K^3)) := by
  apply le_trans ((trials D.μ).mono (fun w hw => D.removed (T:=T) hw xy ht))
  unfold bill
  simp_rw [mul_sum]
  rw [(trials D.μ).linear_sum _ (fun i w => ∑ j ∈ (imagesAt S (10*r) T y).erase i,
    ((cell D.F D.W x y w).card:ℝ)*(cell D.J D.Y i j w).card)]
  have non : 0 ≤ 50*K^3 := by have := D.one; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (in_limited.mp h) (mul_nonneg hm non))
  apply sum_real_upper
  intro i _
  rw [(trials D.μ).linear_sum _ (fun j w =>
    ((cell D.F D.W x y w).card:ℝ)*(cell D.J D.Y i j w).card)]
  apply le_trans _ (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
    (card_le_card (erase_subset i _))).trans (in_limited.mp j)) non)
  exact sum_real_upper _ fun u hu => D.mixed xy (Ne.symm (mem_erase.mp hu).1)

end Kit

end Diameter250.Initial.Duo
end

/- Improved/SquareStep.lean -/
/-!
# Squaring the number of points with few images
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


lemma count_losses (T U V : Finset (Fin n)) (ht : 0 ≤ t) (w : Trial n) :
    t * (reached D.F U V D.W w).card ≤
      t * (limited S (10*r) (T ∪ D.guards w) t).card +
      ∑ x ∈ U, ∑ y ∈ V, t*((D.lost T t x y w).card:ℝ) := by
  let L := limited S (10*r) (T ∪ D.guards w) t
  have sub : reached D.F U V D.W w ⊆
      L ∪ U.biUnion fun x => V.biUnion fun y => D.lost T t x y w := by
    intro z hz
    by_cases zL : z ∈ L
    · exact mem_union_left _ zL
    obtain ⟨x,hx,y,hy,e⟩ := reached_iff.mp hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr
      ⟨y,hy,mem_sdiff.mpr ⟨e,zL⟩⟩⟩)
  have c := ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le))) _)
  have e := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr c) ht
  simp only [Nat.cast_add,Nat.cast_sum,mul_add,mul_sum,L] at e
  exact e

lemma count_charge (ht : 0 ≤ t) (hm : 0 ≤ M) (hu : U ⊆ limited S (10*r) T M)
    (hv : V ⊆ limited S (10*r) T M) (dis : Disjoint U V) :
    t * (trials D.μ).mean (fun w => ((reached D.F U V D.W w).card:ℝ)) ≤
      t * (trials D.μ).mean (fun w =>
        ((limited S (10*r) (T ∪ D.guards w) t).card:ℝ)) +
      U.card*(V.card*(M*(M*(50*K^3)))) := by
  have u := (trials D.μ).mono (fun w _ => D.count_losses T U V ht w)
  rw [(trials D.μ).mean_add,(trials D.μ).scale,(trials D.μ).scale] at u
  apply u.trans
  apply add_le_add le_rfl
  rw [(trials D.μ).linear_sum U (fun x w => ∑ y ∈ V, t*((D.lost T t x y w).card:ℝ))]
  apply sum_real_upper
  intro x hx
  rw [(trials D.μ).linear_sum V (fun y w => t*((D.lost T t x y w).card:ℝ))]
  apply sum_real_upper
  intro y hy
  exact D.average_loss (fun e => disjoint_left.mp dis hx (e.symm ▸ hy)) ht hm (hu hx) (hv hy)

def largeCost (K : ℝ) := 400*K^4

lemma large_ge (h : 1 ≤ K) : 1 ≤ largeCost K :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)

include D
lemma choose_pins (hm : 0 < M) (hu : U ⊆ limited S (10*r) T M)
    (hv : V ⊆ limited S (10*r) T M) (dis : Disjoint U V)
    (su : 100*(U.card:ℝ) ≤ s) (sv : 100*(V.card:ℝ) ≤ s) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ (T.card:ℝ)+2*b ∧
      (U.card:ℝ)*V.card/(8*K) ≤ ((limited S (10*r) P (largeCost K*M^2)).card:ℝ) := by
  let t := largeCost K*M^2
  have kp := zero_lt_one.trans_le D.one
  have tp := mul_pos (zero_lt_one.trans_le (large_ge D.one)) (sq_pos_of_pos hm)
  have u := D.count_charge tp.le hm.le hu hv dis
  have c := cell_coverage D.draw (D.cap.down D.valid.sub) D.simple D.enough
    D.width D.one D.scale D.factor su sv D.lo
  let g := fun w => ((limited S (10*r) (T ∪ D.guards w) t).card:ℝ)
  obtain ⟨w,_,a⟩ := exists_max_image _ g (trials D.μ).nonempty
  have up : (trials D.μ).mean g ≤ g w := (trials D.μ).cap _ _ a
  have eq : t*((U.card:ℝ)*V.card/(8*K)) = U.card*(V.card*(M*(M*(50*K^3)))) := by
    unfold t largeCost
    field_simp
    ring
  have z : t*((U.card:ℝ)*V.card/(4*K)) ≤ t*g w + U.card*(V.card*(M*(M*(50*K^3)))) :=
    ((mul_le_mul_of_nonneg_left c tp.le).trans u).trans
      (add_le_add (mul_le_mul_of_nonneg_left up tp.le) le_rfl)
  refine ⟨T ∪ D.guards w,pin_union _ _ le_rfl (D.price w),?_⟩
  change _ ≤ g w
  apply le_of_mul_le_mul_left _ tp
  rw [show t*((U.card:ℝ)*V.card/(4*K)) = 2*(t*((U.card:ℝ)*V.card/(8*K))) by ring] at z
  linarith only [eq,z]

lemma square (T : Finset (Fin n)) (hm : 0 < M)
    (n0 : 3 ≤ (limited S (10*r) T M).card)
    (sz : 100*((limited S (10*r) T M).card:ℝ) ≤ s) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ (T.card:ℝ)+2*b ∧
      ((limited S (10*r) T M).card:ℝ)^2/(72*K) ≤
        ((limited S (10*r) P (largeCost K*M^2)).card:ℝ) := by
  let X := limited S (10*r) T M
  obtain ⟨U,hu,cu⟩ := exists_subset_card_eq (s:=X)
    (show X.card/2 ≤ X.card by omega)
  let V := X \ U
  have hv : V ⊆ X := sdiff_subset
  have cv : V.card = X.card-U.card := card_sdiff_of_subset hu
  have su : 100*(U.card:ℝ) ≤ s :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu)) (by norm_num)).trans sz
  have sv : 100*(V.card:ℝ) ≤ s :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv)) (by norm_num)).trans sz
  have d : Disjoint U V := disjoint_left.mpr fun _ h u => (mem_sdiff.mp u).2 h
  obtain ⟨P,p,q⟩ := D.choose_pins hm hu hv d su sv
  have kp := zero_lt_one.trans_le D.one
  change 3 ≤ X.card at n0
  have ux : (X.card:ℝ) ≤ 3*U.card := by exact_mod_cast (show X.card ≤ 3*U.card by omega)
  have vx : (X.card:ℝ) ≤ 3*V.card := by exact_mod_cast (show X.card ≤ 3*V.card by omega)
  refine ⟨P,p,le_trans ?_ q⟩
  change (X.card:ℝ)^2/(72*K) ≤ _
  field_simp
  linarith only [mul_le_mul ux vx (Nat.cast_nonneg (α:=ℝ) X.card) (by positivity)]

end Kit

end Diameter250.Initial.Duo
end

/- Improved/SquareBudget.lean -/
/-!
# Controlling the list size under repeated squaring
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


def reserve (K : ℝ) := 100*K*(largeCost K)^8

lemma reserve_big (hk : 1 ≤ K) : 100 ≤ reserve K := by
  unfold reserve
  have z := one_le_pow₀ (n:=8) (large_ge hk)
  linarith only [one_le_mul_of_one_le_of_one_le hk z]

lemma list_price (hk : 1 ≤ K) :
    (largeCost K * M^2)^4 ≤ reserve K * M^8 := by
  have c := large_ge hk
  have z := pow_le_pow_right₀ (large_ge hk) (show 4 ≤ 8 by decide)
  have h : largeCost K ^ 4 ≤ reserve K := z.trans
    (le_mul_of_one_le_left (by positivity) (by linarith only [hk]))
  apply (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ M ^ 8))
  ring

lemma next_reserve (hk : 1 ≤ K) (h : reserve K * M^8 ≤ t) :
    reserve K * (largeCost K * M^2)^8 ≤ t^2/(72*K) := by
  have kp := zero_lt_one.trans_le hk
  have rp : 0 ≤ reserve K := le_trans (by norm_num) (reserve_big hk)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
  calc
    _ = (reserve K * M^8)^2 * (72/100) := by unfold reserve;ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)

def turns (n : ℕ) := ⌈4*Real.log (Real.log (n:ℝ))⌉₊

lemma exhaust (h : Tall n) : (n:ℝ) < (2:ℝ)^(2^turns n:ℕ) := by
  have H := h.deep
  have f : 4*log (log (n:ℝ)) ≤ (turns n:ℝ) := Nat.le_ceil (4*Real.log (Real.log (n:ℝ)))
  have d : 2*log (n:ℝ) < (2:ℝ)^turns n := by
    apply (Real.log_lt_log_iff (by have := h.plus;positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) h.plus.ne',Real.log_pow]
    linarith only [H,f,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (turns n))]
  apply (Real.log_lt_log_iff h.pos (by positivity)).mp
  rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [h.plus,d,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (by positivity : (0:ℝ) ≤ 2^turns n)]

end Kit

end Diameter250.Initial.Duo
end

/- Improved/SquareClimb.lean -/
/-!
# How many squaring steps are needed
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


def seed (K : ℝ) := ⌈reserve K * 2^8⌉₊

include D

lemma fees : 0 ≤ b :=
  le_trans (by positivity) D.cost

lemma climb (hn : (seed K:ℝ) ≤ n) (hs : 16 ≤ s) (j : ℕ) :
    ∃ T : Finset (Fin n), ∃ M : ℝ,
      (T.card:ℝ) ≤ seed K + (j:ℝ)*(2*b) ∧
      1 ≤ M ∧ M^4 ≤ s ∧ reserve K * M^8 ≤ ((limited S (10*r) T M).card:ℝ) ∧
      (s ≤ 100*((limited S (10*r) T M).card:ℝ) ∨ (2:ℝ)^(2^j:ℕ) ≤ M) := by
  induction j with
  | zero =>
    obtain ⟨T,_,ct⟩ := exists_subset_card_eq (s:=(univ:Finset (Fin n)))
      (show seed K ≤ #univ by simpa using (Nat.cast_le (α:=ℝ)).mp hn)
    have sub : T ⊆ limited S (10*r) T 2 := fun _ hx =>
      in_limited.mpr ((in_limited.mp (pin_limited S (10*r) T hx)).trans (by norm_num))
    refine ⟨T,2,by simp [ct],by norm_num,by norm_num;exact hs,?_,Or.inr (by norm_num)⟩
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (ct.ge.trans (card_le_card sub)))
  | succ j ih =>
    obtain ⟨T,M,f,hm,ms,hc,g⟩ := ih
    have bf := D.fees
    push_cast
    by_cases z : s ≤ 100*((limited S (10*r) T M).card:ℝ)
    · exact ⟨T,M,by linarith only [bf,f],hm,ms,hc,Or.inl z⟩
    have ms' : (largeCost K * M^2)^4 ≤ s := (list_price D.one (M:=M)).trans
      (hc.trans (by linarith only [not_le.mp z,Nat.cast_nonneg (α:=ℝ) (limited S (10*r) T M).card]))
    have c := le_mul_of_one_le_right (show 0 ≤ reserve K by linarith only [reserve_big D.one])
      (one_le_pow₀ (n:=8) hm)
    have h3 : 3 ≤ (limited S (10*r) T M).card := by
      exact_mod_cast (show (3:ℝ) ≤ (limited S (10*r) T M).card by
        linarith only [reserve_big D.one,c,hc])
    obtain ⟨P,p,q⟩ := D.square T (zero_lt_one.trans_le hm) h3 (le_of_not_ge z)
    refine ⟨P,largeCost K * M^2,by linarith only [p,f],
      one_le_mul_of_one_le_of_one_le (large_ge D.one) (one_le_pow₀ hm),ms',
      (next_reserve D.one hc).trans q,Or.inr ?_⟩
    rw [pow_succ (2:ℕ),pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (g.resolve_left z) _).trans
      (le_mul_of_one_le_left (by positivity) (large_ge D.one))

lemma reach (hn : (seed K:ℝ) ≤ n) 
    (hs : 16 ≤ s) :
    ∃ T : Finset (Fin n), ∃ M : ℝ,
      (T.card:ℝ) ≤ seed K + (turns n:ℝ)*(2*b) ∧ 1 ≤ M ∧ M^4 ≤ s ∧
      s ≤ 100*((limited S (10*r) T M).card:ℝ) := by
  obtain ⟨T,M,f,d,c,hc,g⟩ := D.climb hn hs (turns n)
  refine ⟨T,M,f,d,c,g.resolve_right fun u => ?_⟩
  have p : 1 ≤ reserve K := by linarith only [reserve_big D.one]
  have h : M ≤ M^8 := le_self_pow₀ d (by decide)
  have m := ((h.trans (le_mul_of_one_le_left (by positivity) p)).trans hc).trans
    (Nat.cast_le.mpr (show #(limited S (10*r) T M) ≤ n by simpa using Finset.card_le_univ (limited S (10*r) T M)))
  exact (exhaust D.draw.tall).not_ge (u.trans m)

end Kit

end Diameter250.Initial.Duo
end

/- Improved/PositivePart.lean -/
/-!
# From a short list on s points to a positive fraction of all points
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


include D

lemma choose_row (su : s ≤ 200*(U.card:ℝ)) (us : 100*(U.card:ℝ) ≤ s) :
    ∃ σ ∈ ball S r, (n:ℝ)/1000 ≤ (cover (label σ D.F) U).card := by
  let f := fun g => ((cover (label g D.F) U).card:ℝ)
  obtain ⟨σ,hσ,q⟩ := exists_max_image _ f D.μ.nonempty
  refine ⟨σ,hσ,le_trans ?_ (D.μ.cap _ _ q)⟩
  apply le_trans _ (spread_lower D.draw (D.cap.down D.valid.sub) D.width.le D.enough U)
  have np := D.draw.tall.pos
  have u : 2*(U.card:ℝ)*a/n ≤ 2/100 := by
    rw [div_le_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left us D.width.le,D.factor]
  have v : 1/(n:ℝ) ≤ 1/100 := by rw [div_le_iff₀ np];linarith only [D.draw.tall.huge]
  have w := mul_le_mul_of_nonneg_left su D.width.le
  have y : 1/2 ≤ 1-1/100-1/(n:ℝ)-2*U.card*a/n := by linarith only [u,v]
  linarith only [D.factor,w,
    mul_le_mul_of_nonneg_right y (mul_nonneg (Nat.cast_nonneg U.card) D.width.le),np]

lemma enlarge (hσ : σ ∈ ball S r) (sub : U ⊆ limited S (10*r) T M)
    (hm : 1 ≤ M) (ms : M^4 ≤ s) :
    cover (label σ D.F) U ⊆ limited S (10*r) (T ∪ pull σ D.P) (n/√s) := by
  have hp := D.pos
  have hs := D.scale
  have act := D.valid.move hp (s:=10*r) (by positivity) hσ (by linarith)
  intro y hy
  obtain ⟨x,xU,xy⟩ := in_cover.mp hy
  have h : imagesAt S (10*r) (T ∪ pull σ D.P) y ⊆
      cover (label σ D.J) (imagesAt S (10*r) T x) := by
    apply images_le
    intro g hg
    exact in_cover.mpr ⟨_,(hg.mono le_rfl subset_union_left).image x,
      act.act (hg.mono le_rfl subset_union_right) xy⟩
  apply in_limited.mpr
  apply ((Nat.cast_le.mpr (card_le_card h)).trans ((D.cap.renamed σ).price _)).trans
  have m : M ≤ √s := Real.le_sqrt_of_sq_le
    ((pow_le_pow_right₀ hm (by decide : 2 ≤ 4)).trans ms)
  apply (mul_le_mul_of_nonneg_right ((in_limited.mp (sub xU)).trans m) D.width.le).trans
  rw [le_div_iff₀ (by positivity)]
  exact le_of_eq (by rw [mul_comm (√s),mul_assoc,← sq,sq_sqrt hs.le,D.factor])

def profileFee (K b : ℝ) (n : ℕ) := seed K + (turns n:ℝ)*(2*b)+b

lemma positive_part (hn : (seed K:ℝ) ≤ n) (hs : 200 ≤ s) :
    ∃ T : Finset (Fin n), (T.card:ℝ) ≤ profileFee K b n ∧
      (n:ℝ)/1000 ≤ ((limited S (10*r) T (n/√s)).card:ℝ) := by
  obtain ⟨T,M,f,hm,ms,c⟩ := D.reach hn (by linarith)
  have l : (⌊s/100⌋₊:ℕ) ≤ (limited S (10*r) T M).card :=
    Nat.floor_le_of_le (by linarith only [c])
  obtain ⟨U,hU,e⟩ := exists_subset_card_eq l
  have su : s ≤ 200*(U.card:ℝ) := by rw [e];linarith only [Nat.lt_floor_add_one (s/100),hs]
  have us : 100*(U.card:ℝ) ≤ s := by
    rw [e];linarith only [Nat.floor_le (show 0 ≤ s/100 by linarith only [hs])]
  obtain ⟨σ,hσ,k⟩ := D.choose_row su us
  have p : ((pull σ D.P).card:ℝ) ≤ b := by
    simp only [pull_size]
    linarith only [D.cost,Nat.cast_nonneg (α:=ℝ) D.Q.card]
  exact ⟨T ∪ pull σ D.P,pin_union _ _ f p,
    k.trans (Nat.cast_le.mpr (card_le_card (D.enlarge hσ hU hm ms)))⟩

end Kit

end Diameter250.Initial.Duo
end

/- Improved/Amplify.lean -/
/-!
# Repeated relabelling forces narrow lists for almost every point
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


/-- The constant is absolute. Only large values of s need the list argument. -/
def Wide (s : ℝ) : Prop := 10000 ≤ s ∧ (4:ℝ)^(20000*50:ℕ) ≤ s

def repeats (k : ℕ) := tests (50*k)

lemma many_cost (hs : Wide s) (hk : 1 ≤ k) :
    (4:ℝ)^repeats k * 10000 * s^(8*k) ≤ (√s)^(50*k) := by
  have os : 1 ≤ s := le_trans (by norm_num) hs.1
  have p : (4:ℝ)^repeats k ≤ s^k := by
    rw [repeats,tests,← mul_assoc,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hs.2 _
  have q : (√s)^(50*k) = s^(25*k) := by
    rw [show 50*k = 2*(25*k) by omega,pow_mul,Real.sq_sqrt (by linarith only [os])]
  rw [q]
  have z := mul_le_mul p hs.1 (by norm_num) (by positivity)
  apply (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ s^(8*k))).trans
  rw [← pow_succ,← pow_add]
  exact pow_le_pow_right₀ os (by omega)

lemma small_probability (hs : Wide s) (hk : 1 ≤ k) (hn : 0 < (n:ℝ))
    (h : (√s)^(50*k)*p ≤ (4:ℝ)^repeats k) :
    p ≤ (n/s^(8*k))/n/10000 := by
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  rw [show (n/s^(8*k))/n/10000 = (1:ℝ)/(10000*s^(8*k)) by field_simp]
  apply le_of_mul_le_mul_left _ (pow_pos (Real.sqrt_pos.mpr sp) (50*k))
  apply h.trans
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← mul_assoc]
  exact many_cost hs hk

lemma amplify {μ : Babai.Law (ball S r)} (h : Draw μ) (hr : 0 ≤ r)
    (hs : Wide s) (hk : 1 ≤ k) (hu : (n:ℝ)/1000 ≤ (limited S (10*r) T (n/√s)).card) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ repeats k*(T.card:ℝ) ∧
      (99/100:ℝ)*n ≤ (trusted S (8*r) P (n/s^(8*k))).card := by
  let U := limited S (10*r) T (n/√s)
  let J := fun v : Fin (repeats k) → A n => trusted S (8*r) (collect T v) (n/s^(8*k))
  suffices w : ∀ x, (μ.iid (repeats k)).prob (fun v => x ∉ J v) ≤ 1/1000 by
    obtain ⟨v,_,c⟩ := most_points _ J w
    exact ⟨_,collect_bound T v,c⟩
  intro x
  have np := h.tall.pos
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have lp : 1 ≤ √s := Real.le_sqrt_of_sq_le (by linarith only [hs.1])
  apply le_trans ((μ.iid (repeats k)).prob_mono (Q:=fun v =>
    ¬ ((alternatives S (8*r) (collect T v) x).card:ℝ) ≤ n/s^(8*k))
    (fun _ _ hx c => hx (in_trust.mpr c)))
  refine few_bad _ (fun v => 50*k ≤ hits U x v)
    (fun v => alternatives S (8*r) (collect T v) x) (by positivity) ?_ ?_
  · simp only [not_le]
    exact few_hits h hu x (by omega)
  intro y
  by_cases e : x = y
  · have d : ∀ v : Fin (repeats k) → A n,
        ¬ (50*k ≤ hits U x v ∧ y ∈ alternatives S (8*r) (collect T v) x) :=
      fun _ a => (in_alt.mp a.2).1 e.symm
    exact ((μ.iid (repeats k)).cap _ 0 (fun v _ => (bit_no (d v)).le)).trans (by positivity)
  apply le_trans ((μ.iid (repeats k)).prob_mono (Q:=fun v => 50*k ≤ hits U x v ∧
    y ∈ imagesAt S (8*r) (collect T v) x) (fun _ _ a => ⟨a.1,(in_alt.mp a.2).2⟩))
  exact small_probability hs hk np (survive h hr lp e T _ _)

namespace Kit
variable {K : ℝ} (D : Kit S r a s K b)

include D in
lemma profile (hn : (seed K:ℝ) ≤ n) (hs : Wide s) (hk : 1 ≤ k) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ repeats k * profileFee K b n ∧
      (99/100:ℝ)*n ≤ (trusted S (8*r) P (n/s^(8*k))).card := by
  obtain ⟨T,f,u⟩ := D.positive_part hn (by linarith only [hs.1])
  obtain ⟨P,c,d⟩ := amplify D.draw D.pos hs hk u
  exact ⟨P,c.trans (mul_le_mul_of_nonneg_left f (by positivity)),d⟩

end Kit

end Diameter250.Initial.Duo
end

/- Improved/AllPairs.lean -/
/-!
# Simultaneous tests on all ordered pairs
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


variable {Ω : Type} {E : Finset Ω}

lemma sample_all (ν : Babai.Law E) (P : Fin n → Fin n → Ω → Prop)
    (bad : ∀ x y, x ≠ y → ν.prob (fun v => ¬P x y v) ≤ p)
    (cost : (n:ℝ)^2*p^m < 1) :
    ∃ v ∈ pool E m, ∀ x y : Fin n, x ≠ y → ∃ i, P x y (v i) := by
  let fail := fun v : Fin m → Ω => ∃ x y : Fin n, x ≠ y ∧ ∀ i, ¬ P x y (v i)
  let Q := fun z : Fin n × Fin n => fun v : Fin m → Ω => ∀ i, ¬ P z.1 z.2 (v i)
  let D := univ.filter fun z : Fin n × Fin n => z.1 ≠ z.2
  have e : (ν.iid m).prob fail ≤ D.card*p^m := by
    apply (ν.iid m).union_bound D Q
    · rintro v _ ⟨x,y,xy,f⟩
      exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,xy⟩,f⟩
    intro z hz
    unfold Q
    rw [ν.iid_prob (fun _ w => ¬ P z.1 z.2 w),prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (ν.prob_nonneg _) (bad _ _ (mem_filter.mp hz).2) _
  by_cases pn : 0 ≤ p
  · have u : (D.card:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show D.card ≤ n^2 by simpa [sq] using card_le_univ D)
    by_contra! h
    have t : 1 ≤ (ν.iid m).prob fail := by
      apply (ν.iid m).lower
      intro v hv
      exact (bit_yes (show fail v from h v hv)).ge
    exact cost.not_ge ((t.trans e).trans (mul_le_mul_of_nonneg_right u (pow_nonneg pn m)))
  obtain ⟨v,hv⟩ := (ν.iid m).nonempty
  exact ⟨v,hv,fun x y xy => False.elim (pn ((ν.prob_nonneg _).trans (bad _ _ xy)))⟩

lemma cover_cost (hn : Tall n) (p0 : 0 < p)
    (gain : (m:ℝ) * (-log p) ≥ 3*log (n:ℝ)) :
    (n:ℝ)^2*p^m < 1 := by
  have np := hn.pos
  apply (log_lt_log_iff (by positivity) (by norm_num : (0:ℝ)<1)).mp
  rw [log_mul (by positivity) (by positivity),log_one,log_pow,log_pow]
  push_cast
  linarith only [gain,hn.plus]

lemma root_sq (n : ℕ) : log (n:ℝ) ≤ (root n:ℝ)^2 :=
  Real.sqrt_le_iff.mp (show √(log (n:ℝ)) ≤ (root n:ℝ) from Nat.le_ceil _) |>.2

lemma fixed_cost (hn : Tall n) :
    (n:ℝ)^2*(1/2:ℝ)^(10*root n^2) < 1 := by
  apply cover_cost hn (by norm_num)
  rw [log_div one_ne_zero (by norm_num),log_one]
  push_cast
  linarith only [root_sq n,hn.plus,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (sq_nonneg (root n:ℝ))]

lemma fast_cost (hn : Tall n) :
    (n:ℝ)^2*((1/2:ℝ)^root n)^(10*root n) < 1 := by
  rw [← pow_mul,show root n*(10*root n) = 10*root n^2 by ring]
  exact fixed_cost hn

end Diameter250.Initial.Duo
end

/- Improved/DuoSize.lean -/
/-!
# A common budget for all the pins used by the pair argument
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def allowance (n : ℕ) := (10:ℝ)^20 * log (log (n:ℝ)) * log (n:ℝ) * root n

lemma root_pos (hn : Tall n) : 0 < (root n:ℝ) := by
  exact_mod_cast (show 0 < root n by have := root_big hn;omega)

lemma root_upper (hn : Tall n) : (root n:ℝ)^2 ≤ 4*log (n:ℝ) := by
  have w := pow_le_pow_left₀ (Nat.cast_nonneg _) (root_hi hn) 2
  rw [mul_pow,sq_sqrt hn.plus.le] at w
  linarith only [w]

lemma log_deep (hn : Tall n) :
    1000*log (log (log (n:ℝ))) ≤ log (log (n:ℝ)) := by
  have p : 0 ≤ log (log (n:ℝ)) := by linarith only [hn.deep]
  have u := Real.log_le_rpow_div p (show (0:ℝ) < 1/2 by norm_num)
  rw [← sqrt_eq_rpow] at u
  have v : 2000 ≤ √(log (log (n:ℝ))) :=
    Real.le_sqrt_of_sq_le (by linarith only [hn.deep])
  have w := mul_le_mul_of_nonneg_right v (Real.sqrt_nonneg (log (log (n:ℝ))))
  rw [← sq,Real.sq_sqrt p] at w
  linarith only [u,w]

lemma allowance_lt (hn : Tall n) : allowance n < log (n:ℝ)^(151/100:ℝ) := by
  have lp := hn.plus
  have hp : 0 < log (log (n:ℝ)) := by linarith only [hn.deep]
  unfold allowance
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (root_hi hn) (by positivity))
  rw [← log_lt_log_iff (by positivity) (by positivity),log_rpow lp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) lp.ne',
    log_mul (by positivity) hp.ne',log_mul (by norm_num) (sqrt_pos_of_pos lp).ne',
    log_sqrt lp.le,log_pow]
  push_cast
  linarith only [hn.deep,log_deep hn,log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 10),log_two_lt_d9]

lemma wide_of_root (hn : Tall n) (big : (root n:ℝ) ≤ s) : Wide s := by
  have p := hn.plus
  have k : (15000:ℝ) ≤ root n := by exact_mod_cast root_big hn
  refine ⟨by linarith only [k,big],le_trans ?_ big⟩
  apply le_trans _ (show √(log (n:ℝ)) ≤ (root n:ℝ) from Nat.le_ceil _)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_sqrt p.le]
  push_cast
  linarith only [hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

def scaleK : ℝ := Real.exp 100000

lemma scaleK_large : 10000 ≤ scaleK := by
  unfold scaleK
  linarith only [Real.add_one_le_exp 100000]

lemma scaleK_one : 1 ≤ scaleK := by linarith only [scaleK_large]

lemma seed_cost (hn : Tall n) : (Kit.seed scaleK:ℝ) ≤ log (n:ℝ) := by
  have p := hn.plus
  have cp := zero_lt_one.trans_le scaleK_one
  have z : Kit.reserve scaleK * 2^8 ≤ log (n:ℝ)/2 := by
    unfold Kit.reserve Kit.largeCost
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_div p.ne' (by norm_num),log_mul (by positivity) (by norm_num),
      log_mul (by positivity) (by positivity),log_mul (by norm_num) cp.ne',
      log_pow,log_pow,log_mul (by norm_num) (by positivity),log_pow,scaleK,Real.log_exp]
    push_cast
    linarith only [hn.deep,log_two_lt_d9,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<400),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  have u := Nat.ceil_lt_add_one (show 0 ≤ Kit.reserve scaleK * 2^8 by
    exact mul_nonneg (le_trans (by norm_num) (Kit.reserve_big scaleK_one)) (by norm_num))
  unfold Kit.seed
  linarith only [u,z,hn.long]

end Diameter250.Initial.Duo
end
