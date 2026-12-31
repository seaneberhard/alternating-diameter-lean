import Route.Step06

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Improved, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Improved/Witness.lean -/
/-!
# Testing an ordered pair with a trusted row index
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


def witness (F J : Rows n) (Y : Finset (Fin n)) (y z : Fin n) :=
  (col F y ∩ Y) \ col J z

def outside (F : Rows n) (Y : Finset (Fin n)) (y : Fin n) :=
  Yᶜ.filter fun x => y ∈ F x

@[simp] lemma in_witness : x ∈ witness F J Y y z ↔ y ∈ F x ∧ x ∈ Y ∧ z ∉ J x := by
  simp [witness,and_assoc]

lemma witness_cap (cf : Caps F a) (J : Rows n) (Y : Finset (Fin n)) (y z : Fin n) :
    ((witness F J Y y z).card:ℝ) ≤ a :=
  (Nat.cast_le.mpr (card_le_card (show witness F J Y y z ⊆ col F y from
    sdiff_subset.trans inter_subset_left))).trans (cf.inn _)

lemma witness_count (sub : F ≤ J) (Y : Finset (Fin n)) (y z : Fin n) :
    ((col F y).card:ℝ) ≤ ((witness F J Y y z).card:ℝ) + common (col J) y z +
      ((outside F Y y).card:ℝ) := by
  have s : col F y ⊆ (witness F J Y y z ∪ (col J y ∩ col J z)) ∪ outside F Y y := by
    intro x hx
    have u := in_col.mp hx
    by_cases xy : x ∈ Y
    · apply mem_union_left
      by_cases v : z ∈ J x
      · exact mem_union_right _ (mem_inter.mpr ⟨in_col.mpr (sub _ u),in_col.mpr v⟩)
      exact mem_union_left _ (in_witness.mpr ⟨u,xy,v⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr xy,u⟩)
  unfold common
  exact_mod_cast (((card_le_card s).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma edge_max (h : Draw μ) (cf : Caps F a) (ha : 0 ≤ a) (simple : Loopless F)
    (x y : Fin n) : μ.prob (fun g => y ∈ label g F x) ≤ 2*a/n := by
  have np := h.tall.pos
  by_cases e : x = y
  · subst y
    exact (μ.cap _ 0 (fun g _ => (bit_no (mt in_label.mp (simple (g.val x)))).le)).trans
      (by positivity)
  simp only [in_label]
  apply (edgeMean h e F).trans
  have b : 1+4/(n:ℝ) ≤ 2 := by
    linarith only [(div_le_one np).mpr (show (4:ℝ) ≤ n by linarith only [h.tall.huge])]
  apply (mul_le_mul (div_le_div_of_nonneg_right b (sq_nonneg _)) cf.total_max
    (show 0 ≤ total F from sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp)

lemma little_outside (h : Draw μ) (cf : Caps F a) (ha : 0 ≤ a) (simple : Loopless F)
    (hy : (99/100:ℝ)*n ≤ Y.card) (y : Fin n) :
    μ.mean (fun g => ((outside (label g F) Y y).card:ℝ)) ≤ a/50 := by
  have np := h.tall.pos
  unfold outside
  rw [μ.mean_count _ (fun x g => y ∈ label g F x)]
  have c : (Yᶜ.card:ℝ) ≤ n/100 := by
    have p : (Yᶜ.card:ℝ)+Y.card = n := by exact_mod_cast (by simp : Yᶜ.card+Y.card = n)
    linarith only [hy,p]
  apply (sum_real_upper _ (fun x _ => edge_max h cf ha simple x y)).trans
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by field_simp; ring)

end Diameter250.Initial.Duo
end

/- Improved/WitnessSize.lean -/
/-!
# A positive fraction of relabellings supply many witnesses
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


def points (Y : Finset (Fin n)) (y z : Fin n) (g : A n) :=
  witness (label g D.F) (label g D.J) Y y z

lemma column_size (y : Fin n) :
    (1-1/100-1/(n:ℝ))*a ≤ D.μ.mean (fun g => ((col (label g D.F) y).card:ℝ)) := by
  have cf := (D.cap.down D.valid.sub).flip
  have e : (1-1/100:ℝ)*n*a ≤ total (col D.F) := by rw [total_col];exact D.enough
  have t := singleton_density D.draw cf D.width.le e
  simp only [label_col,label,pull_size]
  exact t.trans (D.draw.pick y (fun x => ((col D.F x).card:ℝ))
    (fun _ => Nat.cast_nonneg _)).1

lemma plenty (hy : (99/100:ℝ)*n ≤ Y.card) (hs : 100 ≤ s) (yz : y ≠ z) :
    (3/4)*a ≤ D.μ.mean (fun g => ((D.points Y y z g).card:ℝ)) := by
  have w := D.μ.mono (fun g _ => witness_count (label_sub g D.valid.sub) Y y z)
  simp only [label_col] at w
  rw [D.μ.mean_add,D.μ.mean_add] at w
  have l := D.column_size y
  simp only [label_col] at l
  have h := l.trans w
  have u := commonMean D.draw D.cap.flip yz
  have v := little_outside D.draw (D.cap.down D.valid.sub) D.width.le D.simple hy y
  have np := D.draw.tall.pos
  have t : 2*a^2/n ≤ a/50 := by
    rw [div_le_iff₀ np,← D.factor]
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg a)]
  have e : 1/(n:ℝ) ≤ 1/100 := by rw [div_le_iff₀ np];linarith only [D.draw.tall.huge]
  unfold points
  linarith only [h,u,v,t,mul_le_mul_of_nonneg_right e D.width.le,D.width]

lemma many_witnesses (hy : (99/100:ℝ)*n ≤ Y.card) (hs : 100 ≤ s) (yz : y ≠ z) :
    D.μ.prob (fun g => ¬ a/4 ≤ ((D.points Y y z g).card:ℝ)) ≤ 1/2 := by
  let P := fun g => ¬ a/4 ≤ ((D.points Y y z g).card:ℝ)
  have c := D.plenty hy hs yz
  have e : (3*a/4) * D.μ.prob P ≤
      D.μ.mean (fun g => a-((D.points Y y z g).card:ℝ)) := by
    apply D.μ.markov
    · intro g _
      exact sub_nonneg.mpr (witness_cap ((D.cap.down D.valid.sub).renamed g) _ _ _ _)
    intro g _ h
    linarith only [not_le.mp h]
  rw [D.μ.mean_sub,D.μ.const] at e
  change D.μ.prob P ≤ _
  apply le_of_mul_le_mul_left _ D.width
  linarith only [c,e,D.width]

end Kit

end Diameter250.Initial.Duo
end

/- Improved/Catch.lean -/
/-!
# A family of large sets in which a fixed point forbids a given image
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


structure Trap (S : Finset (A n)) (r s : ℝ) (P Y : Finset (Fin n))
    (y z : Fin n) (W : Finset (Fin n)) : Prop where
  big : (n:ℝ) ≤ 4*s*W.card
  sub : W ⊆ Y
  ban : ∀ g, Allowed S r P g → g.val y = z → ∀ x ∈ W, g.val x ≠ x

lemma Allowed.collect {v : Fin m → A n} (h : Allowed S r (collect T v) g) (i : Fin m) :
    Allowed S r (pull (v i) T) g :=
  h.mono le_rfl (subset_biUnion_of_mem (fun i => pull (v i) T) (mem_univ i))

namespace Kit
variable {K : ℝ} (D : Kit S r a s K b)
include D

lemma set_traps (hy : (99/100:ℝ)*n ≤ Y.card) (hs : 100 ≤ s) :
    ∃ P : Finset (Fin n), (P.card:ℝ) ≤ 10*(root n:ℝ)^2*D.P.card ∧
      ∀ y z, y ≠ z → ∃ W, Trap S (8*r) s P Y y z W := by
  obtain ⟨v,hv,w⟩ := sample_all D.μ
    (fun y z g => a/4 ≤ ((D.points Y y z g).card:ℝ))
    (fun _ _ yz => D.many_witnesses hy hs yz) (fixed_cost D.draw.tall)
  refine ⟨collect D.P v,by simpa using collect_bound D.P v,?_⟩
  intro y z yz
  obtain ⟨i,hi⟩ := w y z yz
  refine ⟨D.points Y y z (v i),?_,?_,?_⟩
  · linarith only [D.factor,mul_le_mul_of_nonneg_left hi D.scale.le]
  · exact fun _ hx => (in_witness.mp hx).2.1
  intro g hg gy x hx fix
  have rp := D.pos
  have h := D.valid.move rp (s:=8*r) (by positivity) (pool_mem.mp hv i) (by linarith)
  obtain ⟨u,_,f⟩ := in_witness.mp hx
  have e := h.act (hg.collect i) u
  rw [fix,gy] at e
  exact f e

end Kit

end Diameter250.Initial.Duo
end

/- Improved/CoverTraps.lean -/
/-!
# Hitting every trap with a fixed point
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def net (Q : Finset (Fin n)) (v : Fin k → Fin m → A n) :=
  univ.biUnion fun i => collect Q (v i)

lemma net_bound (Q : Finset (Fin n)) (v : Fin k → Fin m → A n) :
    ((net Q v).card:ℝ) ≤ k*(m*(Q.card:ℝ)) := by
  have b := Nat.cast_le (α:=ℝ) |>.mpr (show (net Q v).card ≤
    ∑ i, (collect Q (v i)).card from card_biUnion_le)
  rw [Nat.cast_sum] at b
  exact b.trans (by simpa using sum_real_upper univ (f:=fun i => ((collect Q (v i)).card:ℝ)) (fun i _ => collect_bound Q (v i)))

namespace Screen
variable {R : ℝ} (h : Screen n s R U V m)
variable {ν : Babai.Law (ball S r)} (draw : Draw ν)
include h draw

lemma clear {C : Finset (Fin n)}
    (hr : 0 ≤ r) (guard : Guard S (18*r) Q U V)
    (traps : ∀ y z, y ≠ z → ∃ W, Trap S (8*r) s C (trusted S (8*r) T (n/R^8)) y z W) :
    ∃ H : Finset (Fin n), (H.card:ℝ) ≤ 10*(root n:ℝ)*(m*(Q.card:ℝ)) ∧
      ∀ g, Allowed S (8*r) T g → Allowed S (8*r) C g → Allowed S (8*r) H g →
        ∀ y, g.val y = y := by
  let Y := trusted S (8*r) T (n/R^8)
  let P := fun y z (w : Fin m → A n) =>
    ∃ W, Trap S (8*r) s C Y y z W ∧ (W ∩ mask U w).Nonempty ∧ lucky S (8*r) T R U V w
  have bad : ∀ y z, y ≠ z → (ν.iid m).prob (fun w => ¬P y z w) ≤ (1/2:ℝ)^root n := by
    intro y z yz
    obtain ⟨W,w⟩ := traps y z yz
    exact le_trans ((ν.iid m).prob_mono (fun _ _ f a => f ⟨W,w,a⟩))
      (h.success draw w.big S (8*r) T)
  obtain ⟨v,hv,p⟩ := sample_all (ν.iid m) P bad (fast_cost h.tall)
  refine ⟨net Q v,by simpa using net_bound Q v,?_⟩
  intro g ht hc hq y
  by_contra e
  obtain ⟨i,W,t,⟨x,hx⟩,f⟩ := p y (g.val y) (Ne.symm e)
  obtain ⟨xw,xu⟩ := mem_inter.mp hx
  have move := t.ban g hc rfl x xw
  have pins : Allowed S (8*r) (collect Q (v i)) g :=
    hq.mono le_rfl (subset_biUnion_of_mem (fun j => collect Q (v j)) (mem_univ i))
  have act := guard.masked hr (s:=8*r) (by positivity) (pool_mem.mp hv i) (by linarith)
  exact f x (t.sub xw) xu _ (ht.in_alt move) (act.act pins xu)

end Screen

end Diameter250.Initial.Duo
end

/- Improved/ProfileEnd.lean -/
/-!
# The two cases for the final list size
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def Controls (S : Finset (A n)) (r c : ℝ) :=
  ∃ T : Finset (Fin n), (T.card:ℝ) ≤ c ∧
    ∀ g, Allowed S r T g → 4*(moved g).card ≤ n

lemma Controls.mono (h : Controls S r c) (e : c ≤ b) : Controls S r b := by
  obtain ⟨T,t,w⟩ := h
  exact ⟨T,t.trans e,w⟩

lemma little_support (hy : (99/100:ℝ)*n ≤ Y.card) (w : ∀ x ∈ Y, g.val x = x) :
    4*(moved g).card ≤ n := by
  have sub : moved g ⊆ Yᶜ :=
    fun _ hx => mem_compl.mpr (fun y => Equiv.Perm.mem_support.mp hx (w _ y))
  have p : (Yᶜ.card:ℝ)+Y.card = n := by exact_mod_cast (by simp : Yᶜ.card+Y.card = n)
  have q : 4*(Yᶜ.card:ℝ) ≤ n := by linarith only [hy,p,Nat.cast_nonneg (α:=ℝ) n]
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (by exact_mod_cast q)

lemma too_small (hp : 0 < p) (b : (n:ℝ) < p)
    (hy : (99/100:ℝ)*n ≤ (trusted S r T (n/p)).card) (hg : Allowed S r T g) :
    4*(moved g).card ≤ n := by
  apply little_support hy
  intro x hx
  by_contra e
  have q : (1:ℝ) ≤ (alternatives S r T x).card := by
    exact_mod_cast (show 1 ≤ (alternatives S r T x).card from
      card_pos.mpr ⟨_,hg.in_alt e⟩)
  exact ((div_lt_one hp).mpr b).not_ge (q.trans (in_trust.mp hx))

namespace Kit
variable {K : ℝ} (D : Kit S r a s K b)

def tailFee (n : ℕ) := 10*(root n:ℝ)^2*2 + 10*(root n:ℝ)*(4*log (n:ℝ)*3)
def profileTotal (K b : ℝ) (n : ℕ) := repeats (root n) * profileFee K b n + tailFee n

def Affordable : Prop :=
  (s^root n)^8 ≤ n → D.P.card ≤ 2 ∧
    ∃ U V Q : Finset (Fin n), Q.card ≤ 3 ∧ Guard S (18*r) Q U V ∧
      1 ≤ 2*s*density U ∧ density U ≤ 1/2 ∧
        density V ≤ (1+1/(root n:ℝ))*density U

lemma finish (hn : (seed K:ℝ) ≤ n) (hs : Wide s) (cheap : D.Affordable) :
    Controls S (8*r) (profileTotal K b n) := by
  have h := D.draw.tall
  have sp := D.scale
  have bp := h.plus
  obtain ⟨T,c,q⟩ := D.profile hn hs (show 1 ≤ root n by have := root_big h;omega)
  rw [show 8*root n = root n*8 by omega,pow_mul] at q
  by_cases room : (s^root n)^8 ≤ n
  · obtain ⟨pc,U,V,Q,qc,guard,lo,hi,z⟩ := cheap room
    obtain ⟨m,e⟩ := screen_length h hs.1 room lo hi z
    obtain ⟨P,p,w⟩ := D.set_traps q (by linarith only [hs.1])
    obtain ⟨H,v,f⟩ := e.clear D.draw D.pos guard w
    have bound : ((P ∪ H).card:ℝ) ≤ tailFee n := by
      apply (pin_union _ _ p v).trans
      unfold tailFee
      have hP : (D.P.card:ℝ) ≤ 2 := by exact_mod_cast pc
      have hQ : (Q.card:ℝ) ≤ 3 := by exact_mod_cast qc
      exact add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul e.short hQ (by positivity)
          (by positivity)) (by positivity))
    refine ⟨T ∪ (P ∪ H),pin_union _ _ c bound,?_⟩
    intro g hg
    have u := hg.mono le_rfl (show P ∪ H ⊆ T ∪ (P ∪ H) from subset_union_right)
    exact little_support q (fun x _ => f g (hg.mono le_rfl subset_union_left)
      (u.mono le_rfl subset_union_left) (u.mono le_rfl subset_union_right) x)
  have t : 0 ≤ tailFee n := by unfold tailFee;positivity
  exact ⟨T,c.trans (le_add_of_nonneg_right t),fun _ hg =>
    too_small (by positivity) (not_le.mp room) q hg⟩

end Kit

end Diameter250.Initial.Duo
end

/- Improved/DuoFees.lean -/
/-!
# Paying for the final family of testing sets
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma allowance_base (hn : Tall n) :
    10^20*log (n:ℝ)*root n ≤ allowance n := by
  have p := hn.plus
  unfold allowance
  have z : 10^20 ≤ 10^20*log (log (n:ℝ)) :=
    le_mul_of_one_le_right (by norm_num) (by linarith only [hn.deep])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z p.le) (by positivity)

lemma tail_bound (hn : Tall n) :
    Kit.tailFee n ≤ 10^3*log (n:ℝ)*root n := by
  have q : (1:ℝ) ≤ root n := by exact_mod_cast (show 1 ≤ root n by have := root_big hn;omega)
  unfold Kit.tailFee
  linarith only [root_upper hn,hn.plus,mul_le_mul_of_nonneg_left q hn.plus.le]

lemma main_bill (hn : Tall n) (fee : b ≤ 100000*log (n:ℝ)) :
    Kit.profileTotal scaleK b n ≤ allowance n := by
  have y : 1 ≤ log (log (n:ℝ)) := by linarith only [hn.deep]
  have u : (Kit.turns n:ℝ) ≤ 5*log (log (n:ℝ)) := by
    unfold Kit.turns
    linarith only [y,Nat.ceil_lt_add_one (by linarith only [y] :
      0 ≤ 4*log (log (n:ℝ)))]
  have p := hn.plus
  have c : Kit.profileFee scaleK b n ≤ 10^7*log (log (n:ℝ))*log (n:ℝ) := by
    have z := mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg (α:=ℝ) (Kit.turns n))
    have w := mul_le_mul_of_nonneg_right u p.le
    unfold Kit.profileFee
    linarith only [w,z,fee,seed_cost hn,p,mul_le_mul_of_nonneg_right y p.le]
  have k := root_pos hn
  have f := mul_le_mul_of_nonneg_right c k.le
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right y p.le) k.le
  unfold Kit.profileTotal repeats tests allowance
  push_cast
  linarith only [t,f,tail_bound hn,mul_pos p k]

lemma Controls.impossible (hn : Tall n) (h : Controls S (8*r) (allowance n))
    (hr : (n:ℝ) ≤ r) (esc : Escape S) : False := by
  obtain ⟨T,c,w⟩ := h
  obtain ⟨g,hg,x,y⟩ := esc T (c.trans_lt (allowance_lt hn))
  have a : 2*anchor S ≤ 8*r := by linarith only [anchor_le hn S,hr,hn.pos]
  exact y.not_ge (w g ((show Allowed S (2*anchor S) T g from ⟨hg,x⟩).mono a Subset.rfl))

namespace Kit
variable (D : Kit S r a s scaleK b)

lemma paid (fee : b ≤ 100000*log (n:ℝ))
    (hs : (root n:ℝ) ≤ s) (cheap : D.Affordable) :
    Controls S (8*r) (allowance n) := by
  have h := D.draw.tall
  have c : (seed scaleK:ℝ) ≤ n :=
    (seed_cost h).trans (by linarith only [log_le_sub_one_of_pos h.pos])
  exact (D.finish c (wide_of_root h hs) cheap).mono (main_bill h fee)

end Kit

end Diameter250.Initial.Duo
end

/- Improved/DirectEnd.lean -/
/-!
# Accounting for the direct row test
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


def draws_row (n : ℕ) := 1000000*root n^3

lemma row_cost (hn : Tall n) (hs : 19/10 ≤ s) (small : s ≤ 1000*root n) :
    (n:ℝ)^2*(1-1/(10*s))^draws_row n < 1 := by
  have sp : 0 < s := by linarith only [hs]
  have p : 0 < 1-1/(10*s) := sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (by linarith only [hs]))
  apply cover_cost hn p
  have e : 1/(10*s) ≤ -log (1-1/(10*s)) := by
    linarith only [log_le_sub_one_of_pos p]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold draws_row
  push_cast
  have k := root_pos hn
  linarith only [mul_le_mul_of_nonneg_right (root_sq n) sp.le,
    mul_le_mul_of_nonneg_left small (sq_nonneg (root n:ℝ)),pow_pos k 3]

lemma direct {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : 0 ≤ r)
    (hs : 19/10 ≤ s) (small : s ≤ 1000*root n)
    (p : P.card ≤ 3) (g : Guard S (18*r) P U V)
    (lo : (9/10:ℝ)*n ≤ s*U.card) (hi : s*V.card ≤ (n:ℝ)) :
    Controls S (8*r) (allowance n) := by
  obtain ⟨v,hv,b⟩ := sample_all ν (fun x y σ => σ.val x ∈ U ∧ σ.val y ∉ V)
    (fun _ _ xy => row_chance h xy hs lo hi) (row_cost h.tall hs small)
  refine ⟨collect P v,?_,?_⟩
  · apply (collect_bound P v).trans
    apply le_trans _ (allowance_base h.tall)
    have c : (P.card:ℝ) ≤ 3 := by exact_mod_cast p
    have k := root_pos h.tall
    unfold draws_row
    push_cast
    linarith only [mul_le_mul_of_nonneg_left c (pow_pos k 3).le,
      mul_le_mul_of_nonneg_right (root_upper h.tall) k.le,mul_pos h.tall.plus k]
  intro σ hσ
  have e (x : Fin n) : σ.val x = x := by
    by_contra ne
    obtain ⟨i,u,w⟩ := b x (σ.val x) (Ne.symm ne)
    have a := g.move hr (s:=8*r) (by positivity) (pool_mem.mp hv i) (by linarith)
    exact w (in_pull.mp (a.act (hσ.collect i) (in_pull.mpr u)))
  exact little_support (Y:=univ) (by simp;linarith only [h.tall.pos]) (fun x _ => e x)

end Diameter250.Initial.Duo
end

/- Improved/AxisUse.lean -/
/-!
# Choosing the row for direct separation or masking
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


namespace Axis
variable (E : Axis S r a s j)
include E

lemma direct_test {ν : Babai.Law (ball S r)} (d : Draw ν) (hr : 0 ≤ r)
    (small : s ≤ 1000*root n) : Controls S (8*r) (allowance n) := by
  obtain ⟨x,y⟩ := large_row (b:=(1-1/100)*a^j) E.w.tall
    (le_trans (le_of_eq (by ring)) E.enough)
  have p : (insert x E.P).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (E.cost.trans (E.w.cheap small)) _)
  apply direct (s:=s) d hr (by linarith only [E.w.size]) small p (E.valid.row x)
  · linarith only [mul_le_mul_of_nonneg_left y E.w.plus.le,E.w.factor,E.w.tall.pos]
  linarith only [mul_le_mul_of_nonneg_left (E.cap.out x) E.w.plus.le,E.w.factor]

lemma mask_row (s0 : 1000*(root n:ℝ) ≤ s) (room : (s^root n)^8 ≤ n) :
    ∃ U V Q : Finset (Fin n), Q.card ≤ 3 ∧ Guard S (18*r) Q U V ∧
      1 ≤ 2*s*density U ∧ density U ≤ 1/2 ∧
        density V ≤ (1+1/(root n:ℝ))*density U := by
  let k := (root n:ℝ)
  have hk : 1 ≤ k := by unfold k;exact_mod_cast (show 1 ≤ root n by have := root_big E.w.tall;omega)
  have kp := zero_lt_one.trans_le hk
  have np := E.w.tall.pos
  obtain ⟨x,y⟩ := large_row (b:=(1-1/(2*k))*a^j) E.w.tall
    (le_trans (le_of_eq (by ring)) (E.rich s0))
  have p : (insert x E.P).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (E.cost.trans (E.w.narrow room)) _)
  have z := E.cap.out x
  have v := pow_pos E.w.base j
  have c : 1/2 ≤ 1-1/(2*k) := by
    have e : 1/(2*k) ≤ 1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by linarith only [hk])
    linarith only [e]
  refine ⟨_,_,_,p,E.valid.row x,?_,?_,?_⟩
  · have q := (mul_le_mul_of_nonneg_right c v.le).trans y
    unfold density
    rw [← mul_div_assoc,le_div_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left q E.w.plus.le,E.w.factor]
  · unfold density
    rw [div_le_iff₀ np]
    have e := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (E.valid.sub x))).trans z
    linarith only [e,E.w.factor,mul_le_mul_of_nonneg_left E.w.size v.le]
  have q : 1 ≤ (1+1/k)*(1-1/(2*k)) := by
    field_simp
    linarith only [hk]
  have l := mul_le_mul_of_nonneg_right q v.le
  have e := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 1+1/k)
  unfold density
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ np.le
  change _ ≤ (1+1/k)*_
  linarith only [z,l,e]

end Axis

end Diameter250.Initial.Duo
end

/- Improved/Assembly.lean -/
/-!
# Matching the complementary set to the graph
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


structure Auxiliary (S : Finset (A n)) (r s : ℝ) where
  P : Finset (Fin n)
  U : Finset (Fin n)
  V : Finset (Fin n)
  price : (P.card:ℝ) ≤ 50000*log (n:ℝ)
  act : Guard S (18*r) P U V
  lo : s^2 ≤ scaleK*U.card
  hi : (V.card:ℝ) ≤ scaleK*s^2

lemma Base.run (D : Base S r a) (E : Axis S r a s j)
    (big : 1000*(root n:ℝ) ≤ s) (A : Auxiliary S r s) :
    Controls S (8*r) (allowance n) := by
  let C := 100000*log (n:ℝ)
  have p : (E.P.card:ℝ)+A.P.card ≤ C := by
    unfold C
    linarith only [(Nat.cast_le (α:=ℝ)).mpr E.cost,E.w.steps,A.price,E.w.tall.plus]
  let L : Kit S r (a^j) s scaleK C :=
    ⟨D.μ,D.draw,D.pos,pow_pos D.price j,E.w.plus,E.w.factor,scaleK_one,
      E.F,E.J,A.U,A.V,E.P,A.P,E.valid,A.act,E.cap,E.simple,E.enough,A.lo,A.hi,p⟩
  have q : (root n:ℝ) ≤ s := by linarith only [big,root_pos E.w.tall]
  exact L.paid le_rfl q (fun room => ⟨E.cost.trans (E.w.narrow room),E.mask_row big room⟩)

lemma Width.whole (w : Width n a j s) (thin : 2*j*log a ≤ log (n:ℝ)+1000) :
    Nonempty (Auxiliary S r s) := by
  have p := w.tall.plus
  have np := w.tall.pos
  have sp := w.plus
  have cp := zero_lt_one.trans_le scaleK_one
  refine ⟨⟨∅,univ,univ,by simp;positivity,guard_all,?_,?_⟩⟩
  · rw [card_univ,Fintype.card_fin,← log_le_log_iff (by positivity) (by positivity),
      log_pow,log_mul cp.ne' np.ne',scaleK,log_exp]
    push_cast
    linarith only [w.log_scale,w.reach]
  rw [card_univ,Fintype.card_fin,← log_le_log_iff np (by positivity),
    log_mul cp.ne' (by positivity),log_pow,scaleK,log_exp]
  push_cast
  linarith only [w.log_scale,thin]

lemma adjusted {m : ℕ} (hn : Tall n)
    (guard : Guard S (18*r) P U V) (price : P.card ≤ 1+2*m)
    (len : (m:ℝ) ≤ 2*log (n:ℝ)) (sp : 0 < s)
    (pad : |p-2*log s| ≤ 2000)
    (lo : exp p/2 ≤ U.card) (hi : (V.card:ℝ) ≤ 2*exp p) :
    Nonempty (Auxiliary S r s) := by
  have cp := zero_lt_one.trans_le scaleK_one
  have t : (P.card:ℝ) ≤ 50000*log (n:ℝ) := by
    have c := (Nat.cast_le (α:=ℝ)).mpr price
    push_cast at c
    linarith only [c,len,hn.long]
  refine ⟨⟨P,U,V,t,guard,?_,?_⟩⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left lo cp.le)
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul cp.ne' (by positivity),
      log_pow,log_div (by positivity) (by norm_num),log_exp,scaleK,log_exp]
    push_cast
    linarith only [(abs_le.mp pad).1,log_two_lt_d9]
  apply hi.trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul cp.ne' (by positivity),
    log_mul (by norm_num) (by positivity),log_exp,log_pow,scaleK,log_exp]
  push_cast
  linarith only [(abs_le.mp pad).2,log_two_lt_d9]

end Diameter250.Initial.Duo
end

/- Improved/RotationEst.lean -/
/-!
# Costs of one step in the rotation of set sizes
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}

open Babai.Alt.Slot.Build
variable {L θ : ℝ}


lemma cheap_error (hn : Tall n) :
    2/log (n:ℝ)^2+1/n ≤ 3*(log (n:ℝ))⁻¹ := by
  have p := hn.plus
  have l : 1/(log (n:ℝ))^2 ≤ 1/log (n:ℝ) :=
    one_div_le_one_div_of_le p (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have t := inv_log hn
  simp only [div_eq_mul_inv] at t l ⊢
  linarith only [l,t]

lemma cover_loss (hn : Tall n) (bp : 0 < b) (e : log b = p)
    (hi : 40 < log (n:ℝ)-p) :
    2*(2/log (n:ℝ)^2+1/n+4*b/n) ≤ Tri.charge (log (n:ℝ)) p := by
  have q : b/(n:ℝ) ≤ dropoff (log (n:ℝ)-p) := by
    rw [dropoff,← log_le_iff_le_exp (div_pos bp hn.pos),
      log_div bp.ne' hn.pos.ne',e]
    linarith only [hi]
  have z : 4*b/n = 4*(b/n) := by ring
  rw [z]
  unfold Tri.charge
  linarith only [q,cheap_error hn,inv_pos.mpr hn.plus,
    dropoff_pos p,dropoff_pos (log (n:ℝ)-p)]

lemma expand_charge (hn : Tall n) (hp : 0 < b) (e : log b = p)
    (hi : 40 < log (n:ℝ)-p)
    (l : (1-c)*b ≤ t) (u : t ≤ 2*b) (z : 0 ≤ t) :
    (1-(c+Tri.charge (log (n:ℝ)) p))*b ≤
      (1-2/log (n:ℝ)^2-1/n-2*t/n)*t := by
  have np := hn.pos
  have q : 2/log (n:ℝ)^2+1/n+2*t/n ≤ 2/log (n:ℝ)^2+1/n+4*b/n := by
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [u]) np.le)
  have w := mul_le_mul q u z (by positivity)
  linarith only [w,l,mul_le_mul_of_nonneg_right (cover_loss hn hp e hi) hp.le]

lemma cross_loss (hn : Tall n) (bp : 0 < b) (e : log b = p) :
    10*√b+(2/log (n:ℝ)^2)*b ≤ Tri.charge (log (n:ℝ)) p*b := by
  have d : √b ≤ dropoff p*b := by
    rw [← log_le_log_iff (sqrt_pos_of_pos bp) (mul_pos (dropoff_pos _) bp),
      log_mul (dropoff_pos _).ne' bp.ne',log_sqrt bp.le,dropoff,log_exp,e]
    linarith
  have t : 2/log (n:ℝ)^2 ≤ 3*(log (n:ℝ))⁻¹ := by
    linarith only [cheap_error hn,one_div_pos.mpr hn.pos]
  unfold Tri.charge
  linarith only [d,mul_le_mul_of_nonneg_right t bp.le,mul_pos (dropoff_pos p) bp,
    mul_pos (dropoff_pos (log (n:ℝ)-p)) bp,mul_pos (inv_pos.mpr hn.plus) bp]

lemma two_choices (h : Draw μ) (bp : 0 < b)
    (u : (U.card:ℝ)*W.card/n ≤ 2*b) (v : (V.card:ℝ)*Y.card/n ≤ 2*b) :
    ∃ g ∈ B, (U.card:ℝ)*W.card/n-10*√b ≤ ((U ∩ pull g W).card:ℝ) ∧
      ((V ∩ pull g Y).card:ℝ) ≤ (V.card:ℝ)*Y.card/n+10*√b := by
  let f := fun g => ((U ∩ pull g W).card:ℝ)-(U.card:ℝ)*W.card/n
  let a := fun g => ((V ∩ pull g Y).card:ℝ)-(V.card:ℝ)*Y.card/n
  obtain ⟨g,hg,t⟩ := exists_min_image B (fun g => (f g)^2+(a g)^2) μ.nonempty
  have q := μ.lower _ _ t
  rw [μ.mean_add] at q
  have w : f g ^ 2 + a g ^ 2 ≤ 40*b :=
    (q.trans (add_le_add (hit_variance h U W) (hit_variance h V Y))).trans
      (by linarith only [u,v])
  have d := sq_sqrt bp.le
  have c := sqrt_pos_of_pos bp
  have e : -(10*√b) ≤ f g := by
    by_contra! z
    have l := pow_lt_pow_left₀ (by linarith only [z,c] : 10*√b < -f g) (by positivity)
      (by decide : (2:ℕ) ≠ 0)
    linarith only [l,d,w,sq_nonneg (a g),bp]
  have e' : a g ≤ 10*√b := by
    by_contra! z
    have l := pow_lt_pow_left₀ z (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [l,d,w,sq_nonneg (f g),bp]
  unfold f at e
  unfold a at e'
  exact ⟨g,hg,by linarith only [e],by linarith only [e']⟩

end Diameter250.Initial.Duo
end

/- Improved/RotateSets.lean -/
/-!
# Moving a pair of sets up or down by one factor
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}

open Babai.Alt.Slot.Build
variable {L θ : ℝ}


def Segment (S : Finset (A n)) (r : ℝ) (i : ℕ) (b c : ℝ) :=
  ∃ P U V : Finset (Fin n), P.card ≤ 1+2*i ∧ Guard S (18*r) P U V ∧
    (1-c)*b ≤ U.card ∧ (V.card:ℝ) ≤ (1+c)*b

lemma charge_nn (hn : Tall n) (p : ℝ) : 0 ≤ Tri.charge (log (n:ℝ)) p :=
  add_nonneg (mul_nonneg (by norm_num) (inv_pos.mpr hn.plus).le)
    (mul_nonneg (by norm_num) (add_nonneg (dropoff_pos _).le (dropoff_pos _).le))

namespace Base
variable (D : Base S r a)
include D

lemma expand (seg : Segment S r i s c) (sp : 0 < s) (ec : c ≤ 1/2)
    (f : log (s*a) = p) (hi : 40 < log (n:ℝ)-p) :
    Segment S r (i+1) (s*a) (c+Tri.charge (log (n:ℝ)) p) := by
  obtain ⟨P,U,V,u,h,l,t⟩ := seg
  have hn := D.draw.tall
  have ap := D.price
  obtain ⟨g,hg,w⟩ := exists_max_image _ (fun g => ((cover (label g D.F) U).card:ℝ))
    D.μ.nonempty
  have rp := D.pos
  have z := D.action.move rp (s:=18*r) (by positivity) hg (by linarith)
  refine ⟨_,_,_,?_,h.step z,?_,?_⟩
  · apply (card_union_le _ _).trans
    rw [pull_size];have := D.pins;omega
  · have us : (U.card:ℝ) ≤ 2*s := by
      linarith only [t,(Nat.cast_le (α:=ℝ)).mpr (card_le_card h.sub),
        mul_le_mul_of_nonneg_right ec sp.le,sp]
    have a1 : (1-c)*(s*a) ≤ (U.card:ℝ)*a := by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right l ap.le
    have a2 : (U.card:ℝ)*a ≤ 2*(s*a) := by
      rw [← mul_assoc];exact mul_le_mul_of_nonneg_right us ap.le
    have q := expand_charge hn (mul_pos sp ap) f hi a1 a2 (by positivity)
    apply le_trans _ (D.μ.cap _ _ w)
    apply le_trans _ (spread_lower D.draw (D.deg.down D.action.sub) ap.le D.enough U)
    exact q.trans_eq (by ring)
  apply ((D.deg.renamed g).price _).trans
  linarith only [mul_le_mul_of_nonneg_right t ap.le,
    mul_nonneg (charge_nn hn p) (mul_pos sp ap).le]

lemma best : ∃ x, (1-2/log (n:ℝ)^2)*a ≤ ((D.F x).card:ℝ) :=
  large_row D.draw.tall ((le_of_eq (by ring)).trans D.enough)

lemma meet (seg : Segment S r i s c) (sp : 0 < s) (ec : c ≤ 1/2)
    (f : log (s*a/n) = p) :
    Segment S r (i+1) (s*a/n) (c+Tri.charge (log (n:ℝ)) p) := by
  obtain ⟨P,U,V,u,h,l,t⟩ := seg
  have hn := D.draw.tall
  have ap := D.price
  have lp := hn.plus
  have np := hn.pos
  obtain ⟨x,lo⟩ := D.best
  have hi := D.deg.out x
  have top : (V.card:ℝ) * (D.J x).card/n ≤ (1+c)*(s*a/n) := by
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul t hi (by positivity) ((Nat.cast_nonneg _).trans t)) np.le
  have bnd : (V.card:ℝ) * (D.J x).card/n ≤ 2*(s*a/n) := by
    linarith only [top,mul_le_mul_of_nonneg_right ec (by positivity : 0 ≤ s*a/n),
      (by positivity : 0 < s*a/n)]
  have le := (Nat.cast_le (α:=ℝ)).mpr (card_le_card h.sub)
  have lf := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (D.action.sub x))
  have q := (div_le_div_of_nonneg_right
    (mul_le_mul le lf (by positivity) (by positivity)) np.le).trans bnd
  obtain ⟨g,hg,y,z⟩ := two_choices D.draw (by positivity) q bnd
  have rp := D.pos
  have gd := (D.action.row x).move rp (s:=18*r) (by positivity) hg (by linarith)
  have fee := cross_loss hn (by positivity) f
  refine ⟨_,_,_,?_,h.meet gd,?_,?_⟩
  · apply (card_union_le _ _).trans
    rw [pull_size];have := D.pins;have := card_insert_le x D.P;omega
  · have low : (1-c-2/log (n:ℝ)^2)*(s*a/n) ≤ (U.card:ℝ) * (D.F x).card/n := by
      have cp : 0 ≤ c := by
        by_contra! e
        linarith only [mul_neg_of_neg_of_pos e sp,l,t,le]
      have e := mul_le_mul l lo (by
        have z := hn.long
        have v : 2/log (n:ℝ)^2 ≤ 1 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [z]
        exact mul_nonneg (sub_nonneg.mpr v) ap.le) (Nat.cast_nonneg U.card)
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ np.le
      linarith only [e,mul_nonneg (mul_nonneg cp
        (by positivity : 0 ≤ 2/log (n:ℝ)^2)) (mul_pos sp ap).le]
    linarith only [low,y,fee]
  linarith only [z,top,fee,mul_nonneg
    (by positivity : 0 ≤ 2/log (n:ℝ)^2) (by positivity : 0 ≤ s*a/n)]

end Base

end Diameter250.Initial.Duo
end

/- Improved/Return.lean -/
/-!
# A return of a rotation gives a position at the required scale
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}

open Babai.Alt.Slot.Build
variable {L θ : ℝ}


lemma centre (hl : 0 < L) (z : ℤ) (u : 0 ≤ p) (v : p < L)
    (a : 1000 ≤ q) (b : q ≤ L-1000) (e : |p-q-z*L| ≤ 80) :
    |p-q| ≤ 2000 := by
  have d := abs_le.mp e
  rcases lt_trichotomy z 0 with l|rfl|r
  · have z1 : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_right z1 hl.le,d.2,u,b]
  · push_cast at d
    rw [abs_le];constructor <;> linarith only [d.1,d.2]
  have z1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  linarith only [mul_le_mul_of_nonneg_right z1 hl.le,d.1,v,a]

lemma near_return (spin : Spin L θ 40 k) (w : 1000 < θ) (jp : 1 ≤ j)
    (prev : 2*((j:ℝ)-1)*θ < L-1000) :
    ∃ i ≤ k, ∃ z : ℤ, |(i:ℝ)*θ+2*j*θ-z*L| ≤ 80 := by
  obtain ⟨z,zq⟩ := spin.stop.2
  push_cast at zq
  have t := abs_le.mp zq
  have zp : 0 < z := by
    by_contra! zz
    have e : (z:ℝ) ≤ 0 := by exact_mod_cast zz
    linarith only [mul_nonpos_of_nonpos_of_nonneg e spin.pos.le,t.2,w,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (by linarith only [w] : 0 ≤ θ)]
  have z1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have k1 : j ≤ k+1 := by
    by_contra! g
    have u : (k:ℝ)+1+1 ≤ j := by exact_mod_cast (show k+1+1 ≤ j by omega)
    linarith only [mul_le_mul_of_nonneg_right u (by linarith only [w] : 0 ≤ θ),
      prev,mul_le_mul_of_nonneg_right z1 spin.pos.le,t.1,spin.pos]
  by_cases j2 : 2*j ≤ k+1
  · refine ⟨k+1-2*j,?_,z,?_⟩
    · omega
    rw [Nat.cast_sub j2]
    push_cast
    rw [abs_le];constructor <;> linarith only [t.1,t.2]
  refine ⟨2*(k+1)-2*j,by omega,2*z,?_⟩
  rw [Nat.cast_sub (by omega : 2*j ≤ 2*(k+1))]
  push_cast
  rw [abs_le];constructor <;> linarith only [t.1,t.2]

lemma phase (w : Width n a j s) (big : 1000*(root n:ℝ) ≤ s)
    (miss : log (n:ℝ)+1000 < 2*j*log a) :
    ∃ (k i : ℕ), Spin (log (n:ℝ)) (log a) 40 k ∧ i ≤ k ∧
      |place (log (n:ℝ)) (log a) i-2*log s| ≤ 2000 := by
  have u : 1000 < log a := by linarith only [miss,w.before]
  have ss : 1000 ≤ log s := by
    have e := log_le_log (sqrt_pos_of_pos w.tall.plus)
      ((show √(log (n:ℝ)) ≤ (root n:ℝ) from Nat.le_ceil _).trans
        (show (root n:ℝ) ≤ s by linarith only [big,root_pos w.tall]))
    rw [log_sqrt w.tall.plus.le] at e
    linarith only [e,w.tall.deep]
  have x : (1:ℝ) ≤ j := by exact_mod_cast w.pos
  have upper : log a + 2*40 < log (n:ℝ) := by
    linarith only [w.log_scale,ss,mul_le_mul_of_nonneg_right x (by linarith only [u] : 0 ≤ log a)]
  obtain ⟨k,sp⟩ := spin (by norm_num : (30:ℝ) ≤ 40) (by linarith only [u]) upper
  obtain ⟨i,h,z,d⟩ := near_return sp u w.pos w.before
  obtain ⟨l,r⟩ := place_range w.tall.plus (log a) i
  refine ⟨k,i,sp,h,centre w.tall.plus (z-turns (log (n:ℝ)) (log a) i-2) l r
    (by linarith only [ss]) (by linarith only [w.log_scale,miss]) ?_⟩
  unfold place
  push_cast
  rw [abs_le];constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,w.log_scale]

end Diameter250.Initial.Duo
end

/- Improved/FindSets.lean -/
/-!
# Finding the complementary set and closing the argument from a graph
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}

open Babai.Alt.Slot.Build
variable {L θ : ℝ}


namespace Base
variable (D : Base S r a)
include D

lemma initial : Segment S r 0 1 0 := by
  let x : Fin n := ⟨0,by have := D.draw.tall.size;omega⟩
  exact ⟨_,_,_,by simp,guard_start x,by simp,by simp⟩

lemma rotate (o : Spin (log (n:ℝ)) (log a) 40 k) (ik : i ≤ k) :
    Segment S r i (exp (place (log (n:ℝ)) (log a) i))
      (Tri.fees (log (n:ℝ)) (log a) i) := by
  induction i with
  | zero => simpa only [place_zero,exp_zero,Tri.fees,range_zero,sum_empty] using D.initial
  | succ i ih =>
    have e : i ≤ k := by omega
    have seg := ih e
    have err := Tri.modest o e
    let z := place (log (n:ℝ)) (log a) (i+1)
    have t : Tri.fees (log (n:ℝ)) (log a) (i+1) =
        Tri.fees (log (n:ℝ)) (log a) i + Tri.charge (log (n:ℝ)) z := sum_range_succ _ _
    rw [t]
    rcases o.step i with f|f
    · have u := congrArg exp f
      rw [exp_add,exp_log D.price] at u
      rw [u]
      exact D.expand seg (exp_pos _) err (by rw [← u,log_exp]) (o.between (by omega) ik).2
    have u := congrArg exp f
    rw [exp_sub,exp_add,exp_log D.price,exp_log D.draw.tall.pos] at u
    rw [u]
    exact D.meet seg (exp_pos _) err (by rw [← u,log_exp])

lemma auxiliary (w : Width n a j s) (big : 1000*(root n:ℝ) ≤ s) :
    Nonempty (Auxiliary S r s) := by
  by_cases thin : 2*j*log a ≤ log (n:ℝ)+1000
  · exact w.whole thin
  obtain ⟨k,i,o,c,q⟩ := phase w big (not_le.mp thin)
  obtain ⟨P,U,V,f,h,l,b⟩ := D.rotate o c
  have m := Tri.modest o c
  have l' : (i:ℝ) ≤ 2*log (n:ℝ) := by
    linarith only [(Nat.cast_le (α:=ℝ)).mpr c,o.length,w.tall.plus]
  refine adjusted w.tall h f l' w.plus q ?_ ?_
  · linarith only [l,mul_le_mul_of_nonneg_right m
      (exp_pos (place (log (n:ℝ)) (log a) i)).le]
  linarith only [b,mul_le_mul_of_nonneg_right m
    (exp_pos (place (log (n:ℝ)) (log a) i)).le,exp_pos (place (log (n:ℝ)) (log a) i)]

lemma controls : Controls S (8*r) (allowance n) := by
  obtain ⟨j,s,w⟩ := find_width D.draw.tall D.two D.cap
  obtain ⟨E⟩ := D.axis w
  rcases le_total s (1000*(root n:ℝ)) with small|big
  · exact E.direct_test D.draw D.pos small
  obtain ⟨A⟩ := D.auxiliary w big
  exact D.run E big A

end Base

end Diameter250.Initial.Duo
end

/- Improved/ClippedGraph.lean -/
/-!
# The graph obtained by clipping triples
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma rows_of_bound (h : Bounded H d) : Caps (row H) d := by
  refine ⟨fun x => Nat.cast_le.mpr (h.out x),?_⟩
  intro x
  have c : col (row H) x = Initial.col H x := by ext y;simp
  rw [c]
  exact Nat.cast_le.mpr (h.into x)

lemma from_full (q : Full S (10*r) 1 P G H d) (hr : 0 ≤ r) :
    Guarded S (20*r) P (row G) (row H) := by
  refine ⟨fun _ _ hx => row_iff.mpr (q.sub (row_iff.mp hx)),?_⟩
  intro g hg x y xy
  exact row_iff.mpr (q.acts g (ball_mono (by linarith only [hr] : 20*r ≤ 3*(10*r))
    hg.1) hg.2 (row_iff.mp xy))

lemma dense_initial {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : 0 ≤ r)
    (q : Full S (10*r) 1 P G H d) (t : (1-2* fine n)*n*d ≤ (G.card:ℝ))
    (gt : (n:ℝ) ≤ 2*d) :
    Controls S (8*r) (allowance n) := by
  have c := rows_of_bound q.bounded
  have hi : 100*(d:ℝ) ≤ 51*n := by exact_mod_cast (show 100*d ≤ 51*n by
    have := q.half;omega)
  obtain ⟨x,b⟩ := large_row (F:=row G) (b:=(1-2* fine n)*d) h.tall
    (by rw [show total (row G) = G.card from row_sum G];linarith only [t])
  have p := (card_insert_le x P).trans (show P.card + 1 ≤ 3 by rw [q.pins];decide)
  have k : (1:ℝ) ≤ root n := by exact_mod_cast (show 1 ≤ root n by
    have := root_big h.tall;omega)
  have v : 2*fine n ≤ 1/100 := by
    have w := (log_fine h.tall).trans (root_inverse h.tall)
    have e : 1/(4*(root n:ℝ)) ≤ 1/100 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have f : (15000:ℝ) ≤ root n := by exact_mod_cast root_big h.tall
        linarith only [f])
    simpa only [fine,div_eq_mul_inv] using w.trans e
  apply direct (s:=19/10) h hr le_rfl (by linarith only [k]) p (((from_full q hr).row x).down (by linarith only [hr]))
  · linarith only [b,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg d),gt,h.tall.pos]
  linarith only [c.out x,hi,h.tall.pos]

lemma clipped {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : 0 ≤ r)
    (q : Full S (10*r) 1 P G H d) (t : (1-2* fine n)*n*d ≤ (G.card:ℝ)) :
    Controls S (8*r) (allowance n) := by
  by_cases e : (n:ℝ) ≤ 2*d
  · exact dense_initial h hr q t e
  have c := rows_of_bound q.bounded
  have g := from_full q hr
  have z : Loopless (row G) := fun _ h => q.bounded.simple _ (q.sub (row_iff.mp h))
  have f : (1-2/log (n:ℝ)^2)*n*d ≤ total (row G) := by
    rw [show total (row G) = G.card from row_sum G]
    simpa only [fine,div_eq_mul_inv] using t
  by_cases low : 2 ≤ d
  · let D : Base S r d :=
      ⟨ν,h,hr,by exact_mod_cast low,le_of_not_ge e,P,row G,row H,q.pins.le,g,c,f,fun _ => z⟩
    exact D.controls
  have o : d = 1 := by have := q.pos;omega
  subst d
  have a : (1-2/log (n:ℝ)^2)*n*((1:ℝ)+1) ≤ total (loops (row G)) := by
    rw [z.total_insert]
    push_cast at f
    have p := h.tall.plus
    linarith only [f,mul_nonneg (by positivity : 0 ≤ 2/log (n:ℝ)^2)
      (Nat.cast_nonneg (α:=ℝ) n)]
  let D : Base S r ((1:ℕ)+1:ℝ) :=
    ⟨ν,h,hr,by norm_num,by push_cast;linarith only [h.tall.huge],P,_,_,q.pins.le,g.with_loops,
      c.with_loops,by simpa only [Nat.cast_one] using a,by push_cast;norm_num⟩
  exact D.controls

end Diameter250.Initial.Duo
end
