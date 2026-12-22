import Reduction.ReadSparse
import Reduction.ReadLengths
import Reduction.ReadTwoWords
import Reduction.OverlapLocal

/-! Images of arbitrary lists in a cycle class. The same centraliser
controls all lengths. Starting at 2r gives the product-ball input for
the records while keeping the outer radius at 36r. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Overlap
variable {n k t d a K N m q : ℕ} {S : Finset (A n)} {g : A n} {r R : ℝ}

/-- At radius 2r we only have separation up to 18 times that radius.
The commutator in the prime descent has length at most 14 times it. -/
theorem powerCommuters (hn : 1 ≤ n) (hL : 10^8 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (hg : Sparse g) (pow : ShortPowers S r g N) (sep : Separated S (18*r))
    (ha : 0 < a) (haN : a ≤ N) :
    commuters S (6*r) (g^a) = commuters S (6*r) g := by
  have hfix : ∀ w ∈ ball S (2*(6*r)+2*r), w ≠ 1 → 5 * (fixed w).card ≤ 4*n := by
    intro w hw hw'
    have hf := (sep.mono (by linarith : 2*(6*r)+2*r ≤ 18*r)).isolated hn hL w hw hw'
    omega
  ext v
  rw [mem_commuters,mem_commuters]
  constructor
  · rintro ⟨hv,hc⟩
    exact ⟨hv,commuteOfDivisors ha hr (by positivity) (fun p hp _ => hg p hp)
      (fun u hu hlt => pow u (Nat.pos_of_dvd_of_pos hu ha) (hlt.le.trans haN))
      hfix hv hc⟩
  · rintro ⟨hv,hc⟩
    exact ⟨hv,(Commute.pow_right hc a).eq⟩

/-- Lemma 8.4, lines 1040–1047. The list may have repeated entries, or none at all.
The first inequality is the count before the estimate on the centraliser. -/
theorem list_image_inequalities (hn : 1 ≤ n) (hL : 10^8 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (fam : Family g N m) (pow : ShortPowers S r g N) (sep : Separated S (18*r))
    (T : Fin t → Fin n) (d : ℕ) :
    (ball S r).card * (listImages S r T (colour g d)).card ≤
      (commuters S (6*r) g).card * (ball S (8*r)).card ∧
    (ThinCentralizer S g r →
      ((listImages S r T (colour g d)).card:ℝ) ≤ 2*exp (2*(volume S (18*r)-volume S r))) := by
  obtain ⟨a,ha,haN,sub⟩ : ∃ a, 0 < a ∧ a ≤ N ∧ colour g d ⊆ fixed (g^a) := by
    by_cases hd : 0 < d ∧ d ≤ n
    · exact ⟨d,hd.1,hd.2.trans fam.enough,colour_fixed dvd_rfl⟩
    refine ⟨1,by decide,hn.trans fam.enough,?_⟩
    intro x hx
    have eq := mem_colour.mp hx
    exact (hd ⟨(period_pos g x).trans_eq eq,eq.ge.trans (period_le g x)⟩).elim
  have commute := powerCommuters hn hL hr fam.sparse pow sep ha haN
  have fixes (y) (hy : y ∈ listImages S r T (colour g d)) : g^a • y = y :=
    funext fun i => mem_fixed.mp (sub ((mem_filter.mp hy).2 i))
  constructor
  · rw [← commute]
    exact fixed_images_mul T hr (pow a ha haN) (filter_subset _ _) fixes
  intro thin
  have tc : ThinCentralizer S (g^a) r := by
    unfold ThinCentralizer
    rw [commute]
    exact thin
  exact tc.fixed_images T hr (pow a ha haN) (filter_subset _ _) fixes

/-- Every occurring length contributes at least that many letters. -/
theorem largest_colour_sqrt (g : A n) (hn : 1 ≤ n) :
    ∃ d, 0 < d ∧ d ≤ n ∧ √(n:ℝ) ≤ ((colour g d).card:ℝ) := by
  let D := univ.image (period g)
  have nonempty : D.Nonempty := ⟨_,mem_image_of_mem (period g) (mem_univ (⟨0,hn⟩ : Fin n))⟩
  obtain ⟨d,hd,best⟩ := exists_max_image D (fun i => (colour g i).card) nonempty
  let m := (colour g d).card
  have lengths : D ⊆ Icc 1 m := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨period_pos g x,(period_le_colour g x).trans
      (best _ (mem_image_of_mem (period g) (mem_univ x)))⟩
  have count : (univ : Finset (Fin n)).card ≤ m * D.card :=
    card_le_mul_card_image_of_maps_to (f:=period g) (fun x hx => mem_image_of_mem _ hx)
      m (fun i hi => best i hi)
  have size : n ≤ m^2 := by
    simpa [sq] using count.trans (Nat.mul_le_mul_left m (card_le_card lengths))
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  exact ⟨period g x,period_pos g x,period_le g x,
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast size⟩⟩

/-- Only transport into the largest class of equal periods is used. -/
theorem gain_from_images (hn : 1 ≤ n) (hL : 20 ≤ log (n:ℝ))
    (few : ∀ {s : ℕ} (T : Fin s → Fin n) (d : ℕ),
      ((listImages S r T (colour g d)).card:ℝ) ≤ 2*exp (2*(volume S (36*r)-volume S r)))
    (hk : 1 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)) (lev : Level S r k) :
    k * log (n:ℝ) ≤ 5*(volume S (36*r)-volume S r) := by
  obtain ⟨d,_,_,big⟩ := largest_colour_sqrt g hn
  let F := colour g d
  let x : Tuples n k := Fin.castLEEmb (by have := lev.1; omega)
  have images : (univ : Finset (Fin k ↪ ↥F)).card ≤ (listImages S r x F).card := by
    refine card_le_card_of_injOn (fun y => ⇑(inLabels k F y)) ?_ ?_
    · intro y _
      obtain ⟨u,hu,e⟩ := lev.transport hk x (inLabels k F y)
      refine mem_filter.mpr ⟨mem_reachable.mpr ⟨u,hu,?_⟩,fun i => (y i).property⟩
      exact congrArg (fun z : Tuples n k => ⇑z) e
    · intro y _ z _ e
      exact (inLabels k F).injective (Function.Embedding.ext (congrFun e))
  rw [card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe] at images
  have room : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := small.trans
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))
  have price := desc_size hL hn hk room big ((Nat.cast_le.mpr images).trans (few x d))
  linarith only [price]

/-- At the exact cutoff of the reading proof there is enough room to
test both ends of q disjoint arrows. The other parameter is the number
of arrows sampled, independent of the choice of a short conjugate. -/
theorem image_scales (hn : 0 < n) (hl : 10^8 ≤ log (n:ℝ))
    (hh : √(n:ℝ) ≤ (m:ℝ)) (hm : (m:ℝ) ≤ (n:ℝ)^(99/100:ℝ))
    (h : Level S r (start n)) :
    let t := ⌈100*(n:ℝ)*log n/m⌉₊
    ∃ q : ℕ, ∃ μ : Law (ball S r),
      1000000 ≤ n ∧ 1000000 ≤ m ∧ 1000000*m ≤ n ∧ 20*q ≤ n ∧
      log (n:ℝ) ≤ q ∧ 9*(q:ℝ) ≤ 60*log (n:ℝ) ∧ 0 < t ∧
      2*t*m ≤ 202*q*n ∧ 100*log (n:ℝ) ≤ (t:ℝ)*m/n ∧
      Spread μ (fun g => g) (2*q) (n:ℝ)⁻¹ := by
  intro t
  obtain ⟨u,q,sc,_,un,hq,_,uq⟩ := mask_scales hn hl hh hm
  obtain ⟨μ,sample⟩ := h.sample sc hq
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by have := sc.many; omega)
  have rare : 1000000*m ≤ n := by
    have a : (1000000:ℝ) ≤ (n:ℝ)^(1/100:ℝ) := by
      rw [rpow_def_of_pos np]
      exact le_trans (by linarith only [hl]) (add_one_le_exp _)
    have b := mul_le_mul a hm mp.le (by positivity)
    rw [← rpow_add np,show (1/100:ℝ)+99/100 = 1 by norm_num,rpow_one] at b
    exact_mod_cast b
  have room : 20*q ≤ n := by
    have x := sc.below.trans (Nat.mul_le_mul_right m un)
    rw [mul_comm n] at x
    have := Nat.le_of_mul_le_mul_right x hn
    omega
  have lo : 100*(n:ℝ)*log n ≤ (t:ℝ)*m := (div_le_iff₀ mp).mp (Nat.le_ceil _)
  have tu : t ≤ u := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ mp]
    have low : 100*(q:ℝ)*n ≤ (u:ℝ)*m := by exact_mod_cast sc.below
    linarith only [low,mul_le_mul_of_nonneg_right sc.logarithmic np.le]
  have tp : 0 < t := Nat.ceil_pos.mpr
    (div_pos (mul_pos (by positivity) (by linarith only [hl])) mp)
  refine ⟨q,μ,sc.large,sc.many,rare,room,sc.logarithmic,by linarith only [uq,hl],
    tp,?_,?_,sample.spread⟩
  · linarith only [(Nat.mul_le_mul_right m tu).trans sc.above]
  · rw [le_div_iff₀ np]
    linarith only [lo]

/-- A centraliser estimate at twice the radius gives both the advertised
list bound and the slightly stronger version required by ListData. -/
theorem images_of_thin (hn : 0 < n) (hl : 10^8 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (fam : Family g N m) (pow : ShortPowers S r g N) (cap : n^2 ≤ N)
    (sep : Separated S (36*r)) (thin : ThinCentralizer S g (2*r)) :
    ListData S r g ∧
    (∀ {s : ℕ} (T : Fin s → Fin n) (d : ℕ),
      ((listImages S r T (colour g d)).card:ℝ) ≤ 2*exp (2*(volume S (36*r)-volume S r))) ∧
    (∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) → Level S r k →
      k * log (n:ℝ) ≤ 5*(volume S (36*r)-volume S r)) := by
  have few {s : ℕ} (T : Fin s → Fin n) (d : ℕ) :
      ((listImages S (2*r) T (colour g d)).card:ℝ) ≤
        2*exp (2*(volume S (36*r)-volume S r)) := by
    refine ((list_image_inequalities hn hl (by positivity : 0 ≤ 2*r) fam
      (pow.mono (by linarith)) (sep.mono (by linarith)) T d).2 thin).trans ?_
    rw [show 18*(2*r) = 36*r by ring]
    gcongr
    exact volume_le (ball_mono <| by linarith)
  have sub {s : ℕ} (T : Fin s → Fin n) (d : ℕ) {u : ℝ} (hu : u ≤ 2*r) :
      ((listImages S u T (colour g d)).card:ℝ) ≤
        2*exp (2*(volume S (36*r)-volume S r)) := by
    refine le_trans ?_ (few T d)
    exact Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (reachable_mono S T hu)))
  have actual {s : ℕ} (T : Fin s → Fin n) (d : ℕ) :
      ((listImages S r T (colour g d)).card:ℝ) ≤
        2*exp (2*(volume S (36*r)-volume S r)) := sub T d (by linarith)
  refine ⟨⟨fun a ha hi => pow a ha (hi.trans cap),?_⟩,actual,
    fun _ hk hsmall lev => gain_from_images hn (by linarith only [hl]) actual hk hsmall lev⟩
  intro s T d _ _
  exact sub T d (by linarith only [Nat.floor_le hr])

/-- All numerical hypotheses for the two-word decoder at the exact cutoff. -/
theorem imageCentraliser (hn : 0 < n) (hl : 10^8 ≤ log (n:ℝ)) (hr : 0 ≤ r)
    (fam : Family g N m) (pow : ShortPowers S r g N) (cap : n^(2*10^11) ≤ N)
    (opening : Level S r (start n)) (sep : Separated S (18*r)) :
    ThinCentralizer S g r := by
  obtain ⟨a,ha,hN,e⟩ := fam.witness
  have hm := (sep _ (ball_mono (by linarith : r ≤ 18*r) (pow a ha hN))
    (fam.nontriv a ha hN)).le
  rw [e] at hm
  obtain ⟨q,μ,nlarge,mlarge,rare,room,logq,cut,tp,ht,many,spread⟩ :=
    image_scales hn hl fam.root_le hm opening
  have hc := sameColour_bound fam hn
    ((Nat.pow_le_pow_right hn (by decide : 1000000 ≤ 2*10^11)).trans cap) rare
  have short := (short_lengths fam cap hn hl hm).le
  exact twoWordsThin fam pow hr sep hl nlarge mlarge room logq cut tp ht many hc short spread

/-- Proposition 8.1, with all powers through n⁴ at the enlarged radius,
one permutation for all subsequent radii, and the product-ball estimate. -/
theorem prop8_1 (hK : 10^12 ≤ K) (hn : 0 < n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ R) (h : Level S R (start n)) :
    ∃ g, ShortPowers S ((n:ℝ)^(K+10)*R) g (n^4) ∧
      ∀ r ≥ (n:ℝ)^(K+10)*R, Separated S (36*r) →
        ListData S r g ∧
        (∀ {s : ℕ} (T : Fin s → Fin n) (d : ℕ),
          ((listImages S r T (colour g d)).card:ℝ) ≤ 2*exp (2*(volume S (36*r)-volume S r))) ∧
        (∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) → Level S r k →
          k * log (n:ℝ) ≤ 5*(volume S (36*r)-volume S r)) := by
  have hl : 10^8 ≤ log (n:ℝ) := by
    have k' : (10:ℝ)^12 ≤ K := by exact_mod_cast hK
    linarith only [k',hL]
  have init : R ≤ (n:ℝ)^(K+10)*R :=
    le_mul_of_one_le_left hr (one_le_pow₀ (Nat.one_le_cast.mpr hn))
  obtain ⟨g,m,fam,pow⟩ := chooseSparseFamily (by omega : 1 ≤ K) hn hL hr h
  refine ⟨g,fun a ha ha' => pow a ha (ha'.trans (Nat.pow_le_pow_right hn (by omega : 4 ≤ K))),?_⟩
  intro r rs sep
  have r0 := hr.trans (init.trans rs)
  have cap : n^(2*10^11) ≤ n^K := Nat.pow_le_pow_right hn (by omega)
  have thin := imageCentraliser hn hl (by positivity : 0 ≤ 2*r) fam
    (pow.mono (by linarith)) cap (h.radius (by linarith)) (sep.mono (by linarith))
  exact images_of_thin hn hl r0 fam (pow.mono rs) (Nat.pow_le_pow_right hn (by omega : 2 ≤ K)) sep thin

/-- The precise interface used by the diameter iteration. -/
theorem setup_lists (hK : 10^12 ≤ K) (hn : 0 < n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ R) (h : Level S R (start n)) :
    ∃ g, ∀ r ≥ (n:ℝ)^(K+10)*R, Separated S (36*r) → ListData S r g := by
  obtain ⟨g,_,later⟩ := prop8_1 hK hn hL hr h
  exact ⟨g,fun r hrs sep => (later r hrs sep).1⟩

/-- Keep the sharper k log n estimate alongside the list data throughout
the iteration. No second choice of the word g is needed. -/
theorem setup_lists_gain (hK : 10^12 ≤ K) (hn : 0 < n)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hr : 0 ≤ R) (h : Level S R (start n)) :
    ∃ g, ∀ r ≥ (n:ℝ)^(K+10)*R, Separated S (36*r) →
      ListData S r g ∧
      (∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) → Level S r k →
        k * log (n:ℝ) ≤ 5*(volume S (36*r)-volume S r)) := by
  obtain ⟨g,_,later⟩ := prop8_1 hK hn hL hr h
  refine ⟨g,?_⟩
  intro r hrs sep
  obtain ⟨lists,_,gain⟩ := later r hrs sep
  exact ⟨lists,gain⟩

end Babai.Alt.Reading
end
