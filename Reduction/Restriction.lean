import Reduction.Recovery

noncomputable section -- Babai.RecordKey
/-! How the added restriction determines the side information of
every test in a record cell. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Tails
variable {V : Inputs n (m+1)} {Y Z : ArrayG n (m+1)}

def perm (V : Inputs n m) : ArrayG n m := fun i => (V i).2

lemma perm_mem (hV : V ∈ pool (powersetCard t T ×ˢ B) (m+1)) :
    perm V ∈ pool B (m+1) :=
  pool_mem.mpr (fun i => (mem_product.mp (pool_mem.mp hV i)).2)

def record (T : Finset (Fin n)) (V : Inputs n (m+1)) (Y : ArrayG n (m+1)) :=
  (key (perm V) Y,viewAt T (component (perm V) Y 0))

lemma agree (same : record T V Y = record T V Z) (hx : x ∈ T) :
    (transfer (perm V) Y Z).val x = x := by
  have e : viewAt T (component (perm V) Y 0) = viewAt T (component (perm V) Z 0) :=
    congrArg Prod.snd same
  have c : (component (perm V) Y 0).val x = (component (perm V) Z 0).val x :=
    Law.seen_eq.mp e _ hx
  change (component (perm V) Z 0).val.symm ((component (perm V) Y 0).val x) = x
  rw [c,Equiv.symm_apply_apply]

lemma relay (same : record T V Y = record T V Z) (i : Fin (m+1)) (x : Fin n) :
    (Z i).val ((V i).2.val ((transfer (perm V) Y Z).val x)) = (Y i).val ((V i).2.val x) :=
  congrArg (fun w : A n => w.val x) (key_eq (congrArg Prod.fst same) i)

lemma prompts (same : record T V Y = record T V Z)
    (hV : V ∈ pool (powersetCard t T ×ˢ B) (m+1)) (i : Fin (m+1)) :
    Law.testAt (prompt ν s x x) i (V,Y) →
    Law.testAt (prompt ν s x ((transfer (perm V) Y Z).val x)) i (V,Z) := by
  have e : ∀ y ∈ rename (V i).2.val (V i).1, (Z i).val y = (Y i).val y := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    have a := relay same i z
    rw [agree same ((mem_powersetCard.mp (mem_product.mp (pool_mem.mp hV i)).1).1 hz)] at a
    exact a
  change (Y i).val ((V i).2.val x) ∈ _ →
    (Z i).val ((V i).2.val ((transfer (perm V) Y Z).val x)) ∈
      list ν s (rename (V i).2.val (V i).1) ((V i).2.val x) (Z i)
  rw [relay same i x,list_same e]
  exact id

lemma common_location (same : record T V Y = record T V Z)
    (hV : V ∈ pool (powersetCard t T ×ˢ B) (m+1)) (a : located ν s j T V Y x)
    (b : located ν s j T V Z x) :
    x ∈ fixed (transfer (perm V) Y Z) := by
  rw [mem_fixed]
  by_cases hx : x ∈ T
  · exact agree same hx
  have z : (transfer (perm V) Y Z).val x ∉ T := by
    intro u
    exact hx (((transfer (perm V) Y Z).val.injective (agree same u)) ▸ u)
  symm
  apply (b.resolve_left hx).2 _ z
  unfold Law.frequent
  refine le_trans (a.resolve_left hx).1 (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,prompts same hV i (mem_filter.mp hi).2⟩

end Babai.Alt.Finish
end

noncomputable section -- Babai.RecordPack
/-! The separation bound requires only support greater than n/4.
The extra record costs n to the power |T|. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Tails
variable {V : Inputs n (m+1)} {Y Z : ArrayG n (m+1)}

def Far (S : Finset (A n)) (r : ℝ) :=
  ∀ g ∈ ball S (4*r), g ≠ 1 → n < 4*(moved g).card

lemma Far.few (a : Far S r) (hg : g ∈ ball S (4*r)) (b : g ≠ 1) :
    ((fixed g).card:ℝ) ≤ 3/4*n := by
  have p : 4*((fixed g).card:ℝ) ≤ 3*n := by
    exact_mod_cast (show 4*(fixed g).card ≤ 3*n by have := a g hg b;have := fixed_count g;omega)
  linarith

def rect (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (m : ℕ) :=
  pool (ball S (4*r)) m ×ˢ (univ : Finset (↥T → Fin n))

lemma rect_count (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (m : ℕ) :
    ((rect S r T m).card:ℝ) = ((ball S (4*r)).card:ℝ)^m*(n:ℝ)^T.card := by
  simp only [rect,card_product,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,pool_card,Nat.cast_mul,Nat.cast_pow]

lemma Far.pack (a : Far S r) (hr : 0 ≤ r) (hn : 16 ≤ n)
    (hV : V ∈ pool (powersetCard t T ×ˢ ball S r) (m+1)) (ν : Law C) (s : ℝ) (j : ℕ) :
    ∑ Y ∈ pool (ball S r) (m+1), recovered ν s j T (V,Y) ≤
      (pool (ball S r) (m+1)).card * (9/10*n) + (rect S r T m).card*(n:ℝ)^2 := by
  have f : 1 ≤ 9/10*(n:ℝ) := by linarith only [show 16 ≤ (n:ℝ) by exact_mod_cast hn]
  refine pack_records (P:=fun Y x => located ν s j T V Y x) (record T V)
    (a:=3/4*n) (fun _ hy => mem_product.mpr ⟨key_short hr (Subset.refl _)
      (perm_mem hV) hy,mem_univ _⟩) (by positivity) f (by nlinarith [sq_nonneg (n:ℝ)]) ?_
  intro Y hy Z hz same ne
  rw [bit_sum]
  refine le_trans ?_ (a.few (transfer_short hr (Subset.refl _) (perm_mem hV) hy hz)
    (transfer_ne (congrArg Prod.fst same) ne))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨u,w⟩ := (mem_filter.mp hx).2
  exact common_location same hV u w

lemma Far.upper (a : Far S r) (hr : 0 ≤ r) (hn : 16 ≤ n)
    (ht : (powersetCard t T).Nonempty) (μ : Law (ball S r))
    (hc : (ball S r).Nonempty)
    (price : (rect S r T m).card * (n:ℝ)^2 ≤ ((ball S r).card:ℝ)^(m+1)) (s : ℝ) (j : ℕ) :
    ((sample ht μ).batch hc (m+1)).mean (recovered (Law.uniform hc) s j T) ≤ 9/10*n+1 := by
  apply ((sample ht μ).iid (m+1)).cap
  intro V hv
  change ((pool (ball S r) (m+1)).card:ℝ)⁻¹ *
    ∑ Y ∈ pool (ball S r) (m+1), recovered (Law.uniform hc) s j T (V,Y) ≤ _
  apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (pool_ready hc (m+1))))).mpr
  rw [mul_add,mul_one]
  exact (a.pack hr hn hv _ _ _).trans (add_le_add_right
    (by rwa [pool_card,Nat.cast_pow]) _)

end Babai.Alt.Finish
end

noncomputable section -- Babai.WidthMean
/-! Combining the two estimates for one record gives a lower
bound for the mean logarithmic restriction count. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

lemma rect_price (hn : 1 ≤ n)
    (a : m*volume S (4*r)+T.card*log (n:ℝ)+2*log (n:ℝ) ≤ ((m:ℝ)+1)*volume S r) :
    (rect S r T m).card * (n:ℝ)^2 ≤ ((ball S r).card:ℝ)^(m+1) := by
  have c := Vtlean.NonVN.card_pos S r
  have b := Vtlean.NonVN.card_pos S (4*r)
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [rect_count,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  exact a

theorem mean_width (a : Nest.Range n k t u d) (e : d ≤ k-1)
    {μ : Law (ball S r)} (law : μ.Mixes (Tuples n k) (precision n k))
    (hr : 0 ≤ r) (far : Far S r) (hs : 0 ≤ s)
    (cost : (n:ℝ)^2 * Nest.rate n k t u d ≤ 1/2*(n:ℝ)⁻¹)
    (space : (n:ℝ)/6 ≤ (n:ℝ)-t-1)
    (yes : 1000 + 2*(j:ℝ) ≤ (m+1:ℝ)*(p-(n:ℝ)⁻¹))
    (no : (n:ℝ)*(2^(m+1)*(6*exp s/n+(n:ℝ)⁻¹)^j) ≤ 1/100)
    (price : m*volume S (4*r)+u*log (n:ℝ)+2*log (n:ℝ) ≤ ((m:ℝ)+1)*volume S r) :
    (t:ℝ)*(s*(1-p)) ≤ Cube.avg (layer (Fin n) t) (width (ball S r)) := by
  have c : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  have b := a.large
  refine thin.width_mean (ν:=Law.uniform c) ?_ hs (a.ab.trans a.bn)
  by_contra h
  obtain ⟨T,hT,rho⟩ := choose_accurate a e law cost (Law.uniform c) s
  have ht : (powersetCard t T).Nonempty := powersetCard_nonempty.mpr (hT ▸ a.ab.le)
  rw [←hT] at price
  have l := tally_lower ht c rho h space (m:=m+1)
    (by rw [Nat.cast_add,Nat.cast_one];exact yes) no
  have z := far.upper hr b ht μ c (rect_price (by omega) price) s j
  linarith only [l.trans z,show (16:ℝ) ≤ n by exact_mod_cast b]

lemma width_le (h : C.Nonempty) (D : Finset (Fin n)) :
    width C D ≤ log (C.card:ℝ) :=
  Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (h.image _))) (Nat.cast_le.mpr card_image_le)

lemma many_wide (h : t ≤ n) (he : 0 < ε) (hv : 0 < volume S r)
    (w : (1-3*ε)*volume S r ≤ Cube.avg (layer (Fin n) t) (width (ball S r))) :
    (Law.uniform (layer_ready h)).prob
      (fun T => ¬(1-6*ε)*volume S r ≤ width (ball S r) T) ≤ 1/2 := by
  let ν := Law.uniform (layer_ready h)
  let f := fun T => volume S r - width (ball S r) T
  have z : 0 < 6*ε*volume S r := by positivity
  apply le_of_mul_le_mul_left _ z
  have g : ∀ T ∈ layer (Fin n) t, 0 ≤ f T :=
    fun T _ => sub_nonneg.mpr (width_le ⟨1,one_ball _ _⟩ T)
  refine (ν.markov g ?_).trans ?_
  · intro T _ a
    unfold f
    linarith only [lt_of_not_ge a]
  unfold f
  rw [ν.mean_sub,ν.const]
  rw [as_law (layer_ready h)] at w
  linarith only [w]

end Babai.Alt.Finish
end

noncomputable section -- Babai.Chart
/-! A list of at most b labelled arrows, with a support count. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths Arrows
variable {h : Finset (Fin n) → A n}

abbrev Spec (n b : ℕ) := Fin (n+1) × (Fin b → Option (Fin n × Fin n))

lemma spec_bound (h : 2 ≤ n) (b : ℕ) :
    Fintype.card (Spec n b) ≤ n^(3*b+2) := by
  have c : n+1 ≤ n^2 := by nlinarith
  have d : n*n+1 ≤ n^3 := by nlinarith [Nat.mul_le_mul_left (n*n) h]
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,pow_add,pow_mul,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left d _) c

def asksFor (l : Fin b → Option (Fin n × Fin n)) :=
  univ.biUnion (fun i => (l i).elim ∅ (fun p => ({p.1,p.2} : Finset (Fin n))))

lemma asksFor_card (l : Fin b → Option (Fin n × Fin n)) : (asksFor l).card ≤ 2*b := by
  apply card_biUnion_le.trans
  conv_rhs => rw [mul_comm,← Fintype.card_fin b,←card_univ,←Nat.nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i _
  cases l i with
  | none => simp
  | some p =>
    change ({p.1,p.2} : Finset (Fin n)).card ≤ 2
    exact (card_insert_le p.1 {p.2}).trans (by simp)

lemma asked {l : Fin b → Option (Fin n × Fin n)} {i : Fin b}
    (e : l i = some (x,y)) : x ∈ asksFor l ∧ y ∈ asksFor l := by
  exact ⟨mem_biUnion.mpr ⟨i,mem_univ _,by simp [e]⟩,
    mem_biUnion.mpr ⟨i,mem_univ _,by simp [e]⟩⟩

def follows (l : Fin b → Option (Fin n × Fin n)) (v : Sym n) :=
  ∀ i x y, l i = some (x,y) → v x = y

lemma describe (e : D.card ≤ b) (v : Sym n) :
    ∃ l : Fin b → Option (Fin n × Fin n), ∀ w : Sym n, follows l w ↔ Agrees D v w := by
  let f : Fin D.card → ↥D := D.equivFin.symm
  let l := fun i : Fin b => if u : i.val < D.card then
    some ((f ⟨i,u⟩).val, v (f ⟨i,u⟩).val) else none
  refine ⟨l,fun w => ⟨?_,?_⟩⟩
  · intro a x hx
    obtain ⟨i,hi⟩ := D.equivFin.symm.surjective ⟨x,hx⟩
    have t : (f i).val = x := congrArg Subtype.val hi
    exact a (Fin.castLE e i) x (v x) (by simp [l,i.isLt,t])
  intro a i x y q
  unfold l at q
  split at q
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj q)
    exact a _ (Subtype.property _)
  contradiction

end Babai.Alt.Finish
end

noncomputable section -- Babai.ArrowTest
/-! Every arrow specification and moved count can be queried on
at most 2b labels, in addition to the renamed set. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths Arrows
variable {h : Finset (Fin n) → A n}

def sizeEvent (j : Fin (n+1)) (v : Sym n) := v.support.card = j.val

def specTest (h : Finset (Fin n) → A n) (a : Spec n b) (D : Finset (Fin n)) (v : Sym n) :=
  bit ((moved (h D)).card = a.1.val ∧
    ∀ i x y, a.2 i = some (x,y) → (h D).val (v x) = v y)

lemma specTest_q (h : Finset (Fin n) → A n) (a : Spec n b) (D : Finset (Fin n)) :
    Queries (asksFor a.2) (specTest h a D) := by
  intro v w e
  unfold specTest
  congr 1
  refine propext (and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun x => forall_congr' fun y => forall_congr' fun c => ?_)
  rw [e x (asked c).1,e y (asked c).2]

lemma specTest_size (hn : 1 ≤ n) (h : Finset (Fin n) → A n) (a : Spec n b)
    (D : Finset (Fin n)) (v : Sym n) :
    |specTest h a D v| ≤ (n:ℝ) :=
  (abs_of_nonneg (bit_pos _)).le.trans ((bit_le _).trans (Nat.one_le_cast.mpr hn))

lemma specTest_eq (h : Finset (Fin n) → A n) (a : Spec n b) (D : Finset (Fin n)) (v : Sym n) :
    specTest h a (rename v D) v =
      bit (sizeEvent a.1 (readout h D v) ∧ follows a.2 (readout h D v)) := by
  have p := Equiv.Perm.support_conj (τ:=(h (rename v D)).val) (σ:=v⁻¹)
  rw [inv_inv] at p
  have g : (readout h D v).support.card = (moved (h (rename v D))).card := by
    rw [readout,p,card_map]
  simp only [specTest,sizeEvent,g,follows,readout_apply]

def testErr (μ : Law B) (h : Finset (Fin n) → A n) (u : ℕ) (a : Spec n b)
    (P : Finset (Fin n)) :=
  Cube.avg (above u P) (discrepancy μ (specTest h a))

def careful (μ : Law B) (h : Finset (Fin n) → A n) (u b : ℕ) (ε : ℝ)
    (P : Finset (Fin n)) :=
  ∀ a : Spec n b, |testErr μ h u a P| ≤ ε

lemma many_careful (a : Nest.Range n k t u d) (e : d+2*b ≤ k)
    (law : μ.Mixes (Tuples n k) (precision n k)) (pos : 0 < ε)
    (cost : (n:ℝ)^(3*b+2)*Nest.rate n k t u d ≤ 1/4*ε)
    (h : Finset (Fin n) → A n) :
    (Law.uniform (layer_ready (a.ab.trans a.bn).le)).prob
      (fun P => ¬careful μ h u b ε P) ≤ 1/4 := by
  have hn := a.large
  let ρ := Law.uniform (layer_ready (a.ab.trans a.bn).le)
  have g (y : Spec n b) (_ : y ∈ univ) :
      ρ.mean (fun P => |testErr μ h u y P|) ≤ Nest.rate n k t u d :=
    larger a law (U:=asksFor y.2) (by have := asksFor_card y.2;omega)
      (specTest_q h y) (specTest_size (by omega) h y)
  refine le_trans (ρ.prob_mono ?_) (ρ.bad_cost univ (testErr μ h u) pos g ?_)
  · exact fun P _ ne all => ne (fun y => all y (mem_univ _))
  rw [card_univ]
  have nn : 0 ≤ Nest.rate n k t u d := by unfold Nest.rate precision;positivity
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast spec_bound (by omega : 2 ≤ n) b)
    nn).trans cost

end Babai.Alt.Finish
end

noncomputable section -- Babai.CountDrift
/-! Conditioning the two comparison laws on one common moved count. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths Arrows
variable {h : Finset (Fin n) → A n}

variable {H K : Type*} {F : Finset H} {F' : Finset K} {κ : Law F} {κ' : Law F'}
  {V : H → Sym n} {V' : K → Sym n} {c : Fin (n+1)}

def ofSize (c : Fin (n+1)) (V : H → Sym n) (w : H) := sizeEvent c (V w)

lemma common_size (κ : Law F) (V : H → Sym n) :
    ∃ c, ((n:ℝ)+1)⁻¹ ≤ κ.prob (ofSize c V) := by
  let f : H → Fin (n+1) := fun w => ⟨(V w).support.card, Nat.lt_succ_of_le
    (by simpa using card_le_univ (V w).support)⟩
  have e (c : Fin (n+1)) : κ.prob (ofSize c V) = κ.mass f c :=
    κ.prob_congr (fun x _ => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩)
  simp_rw [e]
  by_contra! h
  have a := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin (n+1))) (fun i _ => h i)
  rw [κ.mass_sum f (fun _ _ => mem_univ _),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_inv_cancel₀ (by positivity)] at a
  exact (lt_irrefl _) a

lemma scaled_prob {P : H → Prop} [DecidablePred P] (a : 0 < κ.prob P) (Q : H → Prop) :
    κ.prob P * (κ.givenEvent a).prob Q = κ.prob (fun x => P x ∧ Q x) := by
  rw [Law.cond_prob,mul_inv_cancel_left₀ a.ne']

lemma conditional_error {P : H → Prop} {P' : K → Prop} [DecidablePred P] [DecidablePred P']
    {Q : H → Prop} {Q' : K → Prop} (a : 0 < κ.prob P) (b : 0 < κ'.prob P')
    (d : |κ.prob P - κ'.prob P'| ≤ ε)
    (z : |κ.prob (fun x => P x ∧ Q x) - κ'.prob (fun x => P' x ∧ Q' x)| ≤ ε) :
    κ.prob P * |(κ.givenEvent a).prob Q - (κ'.givenEvent b).prob Q'| ≤ 2*ε := by
  have c := (κ'.givenEvent b).prob_nonneg Q'
  have r := (κ'.givenEvent b).prob_le_one Q'
  rw [←scaled_prob a,←scaled_prob b] at z
  obtain ⟨l,u⟩ := abs_le.mp z
  obtain ⟨i,j⟩ := abs_le.mp d
  have v : 0 ≤ ε := (abs_nonneg _).trans d
  rw [←abs_of_pos a,←abs_mul,abs_le]
  constructor <;> linarith only [l,u,mul_le_mul_of_nonneg_right i c,
    mul_le_mul_of_nonneg_right j c,mul_le_mul_of_nonneg_left r v]

lemma cond_sym (a : SymmetricOff P κ V) (b : 0 < κ.prob (ofSize c V)) :
    SymmetricOff P (κ.givenEvent b) V := by
  intro v hv f
  let g := fun w : Sym n => bit (sizeEvent c w)*f w
  change (κ.prob (ofSize c V))⁻¹ * κ.mean (fun z =>
    bit (ofSize c V z) * f (v*V z*v⁻¹)) = _ * κ.mean (fun z => g (V z))
  rw [←a v hv g]
  congr 1
  apply κ.congr
  intro w _
  rw [show g (v*V w*v⁻¹) = bit (sizeEvent c (v*V w*v⁻¹))*f (v*V w*v⁻¹) from rfl,
    sizeEvent,Equiv.Perm.support_conj,card_map]
  rfl

end Babai.Alt.Finish
end

noncomputable section -- Babai.ReadoutLaw
/-! Typical restrictions yield a comparison of the joint laws of
the support count and any short list of arrows. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths Arrows
variable {h : Finset (Fin n) → A n}

variable {H K : Type*} {F : Finset H} {F' : Finset K} {κ : Law F} {κ' : Law F'}
  {V : H → Sym n} {V' : K → Sym n} {c : Fin (n+1)}

def Close (κ : Law F) (V : H → Sym n) (κ' : Law F') (V' : K → Sym n) (b : ℕ) (ε : ℝ) :=
  ∀ c : Fin (n+1), ∀ l : Fin b → Option (Fin n × Fin n),
    |κ.prob (fun x => ofSize c V x ∧ follows l (V x)) -
     κ'.prob (fun x => ofSize c V' x ∧ follows l (V' x))| ≤ ε

def realTurn (h : Finset (Fin n) → A n) (x : Finset (Fin n) × A n) := readout h x.1 x.2.val

def idealTurn (h : Finset (Fin n) → A n) (x : Finset (Fin n) × Sym n) := readout h x.1 x.2

lemma careful.close (a : careful μ h u b ε P) (q : (above u P).Nonempty) :
    Close ((Law.uniform q).independent μ) (realTurn h)
      ((Law.uniform q).independent (randomPerm n)) (idealTurn h) b ε := by
  intro c l
  have z := a (c,l)
  rw [testErr,as_law q] at z
  unfold discrepancy at z
  simp only [specTest_eq,Law.mean_sub] at z
  exact z

lemma Close.base (a : Close κ V κ' V' b ε) (c : Fin (n+1)) :
    |κ.prob (ofSize c V) - κ'.prob (ofSize c V')| ≤ ε := by
  simpa only [follows,reduceCtorEq,IsEmpty.forall_iff,implies_true,and_true] using
    a c (fun _ => none)

lemma Close.conditional (a : Close κ V κ' V' b ε)
    (w : 0 < κ.prob (ofSize c V)) (z : 0 < κ'.prob (ofSize c V'))
    (cost : 2*ε ≤ κ.prob (ofSize c V)*δ) :
    Compared (κ.givenEvent w) V (κ'.givenEvent z) V' b δ := by
  intro D hD v
  obtain ⟨l,h⟩ := describe hD v
  have t := a c l
  simp_rw [h] at t
  exact le_of_mul_le_mul_left ((conditional_error w z (a.base c) t).trans cost) w

lemma Close.pick (a : Close κ V κ' V' b ε)
    (low : ε ≤ ((n:ℝ)+1)⁻¹/2) (hd : 0 ≤ δ)
    (cost : 2*ε ≤ ((n:ℝ)+1)⁻¹/2*δ) :
    ∃ c : Fin (n+1), ∃ w : 0 < κ.prob (ofSize c V), ∃ z : 0 < κ'.prob (ofSize c V'),
      Compared (κ.givenEvent w) V (κ'.givenEvent z) V' b δ := by
  obtain ⟨c,hc⟩ := common_size κ' V'
  have p : 0 < ((n:ℝ)+1)⁻¹ := by positivity
  have g : ((n:ℝ)+1)⁻¹/2 ≤ κ.prob (ofSize c V) := by
    linarith only [hc,(abs_le.mp (a.base c)).1,low]
  exact ⟨c,lt_of_lt_of_le (by positivity) g,p.trans_le hc,a.conditional _ _
    (cost.trans (mul_le_mul_of_nonneg_right g hd))⟩

end Babai.Alt.Finish
end

noncomputable section -- Babai.ChartPrice
/-! Error allowances for choosing a common size and transferring
the two-path experiments. -/

open Real Finset
namespace Babai.Alt.Finish
open Classical
variable {n k d m t i j u L a b : ℕ}
  {p q N r s R ε δ γ E : ℝ}
open Vtlean.NonVN Nest Cube
variable {S B C : Finset (A n)} {v w g : A n} {σ τ : Sym n}
  {I P Q T D : Finset (Fin n)} {x y z : Fin n} {μ : Law B} {ν : Law C}

open Paths Arrows
variable {h : Finset (Fin n) → A n}

variable {H K : Type*} {F : Finset H} {F' : Finset K} {κ : Law F} {κ' : Law F'}
  {V : H → Sym n} {V' : K → Sym n} {c : Fin (n+1)}

open Blocks

def tolerance (n b : ℕ) := ((n:ℝ)^(b+8))⁻¹

lemma tolerance_cond (a : Size n q) (b : ℕ) :
    tolerance n b ≤ ((n:ℝ)+1)⁻¹/2 ∧
    2*tolerance n b ≤ ((n:ℝ)+1)⁻¹/2*((n:ℝ)^(b+5))⁻¹ := by
  have hn := a.large.pos
  have l : 4*((n:ℝ)+1) ≤ (n:ℝ)^3 := by
    have h : 10 ≤ (n:ℝ) := by linarith only [a.card]
    nlinarith only [h,pow_le_pow_right₀ a.large.one.le (by decide : 2 ≤ 3),
      mul_le_mul_of_nonneg_left h hn.le]
  unfold tolerance
  constructor
  · field_simp
    linarith only [l,pow_le_pow_right₀ a.large.one.le (by omega : 3 ≤ b+8),hn]
  rw [show b+8 = b+5+3 by omega,pow_add _ (b+5) 3]
  field_simp
  linarith only [l]

lemma price_transfer (a : Size n q) (b : ℕ) :
    (n:ℝ)^b * (((bank+bank:ℕ):ℝ) * ((n:ℝ)^(b+5))⁻¹) ≤ ((n:ℝ)^4)⁻¹ := by
  have np := a.large.pos
  rw [pow_add]
  field_simp
  exact bank_le a.large.L

lemma Close.transport (a : Size n q) (l : Close κ V κ' V' b (tolerance n b)) :
    ∃ c : Fin (n+1), ∃ w : 0 < κ.prob (ofSize c V), ∃ z : 0 < κ'.prob (ofSize c V'),
      Transfer (κ.givenEvent w) V (κ'.givenEvent z) V' b (bank+bank) ((n:ℝ)^4)⁻¹ := by
  obtain ⟨e,f⟩ := tolerance_cond a b
  obtain ⟨c,w,z,j⟩ := l.pick e (by positivity) f
  exact ⟨c,w,z,⟨_,by positivity,j,price_transfer a b⟩⟩

lemma count_range (fixed : ∀ w ∈ F, Fixes P (V w))
    (move : ∀ w ∈ F, n < 4*(V w).support.card) (e : N = (n:ℝ)-P.card) (np : 0 < N)
    (a : 0 < κ.prob (ofSize c V)) :
    1/4 ≤ c.val/N ∧ c.val/N ≤ 1 := by
  obtain ⟨w,hw⟩ := (κ.givenEvent a).nonempty
  obtain ⟨hw,d⟩ := mem_filter.mp hw
  change (V w).support.card = c.val at d
  have u := move w hw
  have r : (V w).support.card ≤ Pᶜ.card :=
    card_le_card (fun x hx => mem_compl.mpr fun v =>
      Equiv.Perm.mem_support.mp hx (fixed w hw x v))
  rw [card_compl,Fintype.card_fin] at r
  have q : P.card ≤ n := by simpa using card_le_univ P
  rw [le_div_iff₀ np,div_le_one np,←d]
  constructor
  · linarith only [show (n:ℝ) < 4*(V w).support.card by exact_mod_cast u,e,
      Nat.cast_nonneg (α:=ℝ) P.card]
  rw [e,←Nat.cast_sub q]
  exact Nat.cast_le.mpr r

end Babai.Alt.Finish
end
