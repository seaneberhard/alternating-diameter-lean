import Reduction.Orbits
import Reduction.ReadCommon
import Reduction.ReadPath

/-! §6. Three independent conjugates. Transfer the two retained-path
moments by comparing complete traces multiplicatively. Turn these into
a high probability bound for the reachable set and intersect with the
common-fixed-letter event. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Paths Blocks Nest
namespace Giant

variable {n k L : ℕ} {B : Finset (A n)} {μ : Law B} {q ε : ℝ}
  {g : A n} {X : Tuples n 1} {l l' : List (Fin 3)}

private lemma turn_relative (law : μ.Mixes (Tuples n k) ε) (hk : k+2 ≤ n)
    (g : A n) (D : Finset (Fin n)) (hd : 2*D.card ≤ k) (v : Sym n) :
    |μ.prob (fun w => Agrees D v (Blocks.colour g w)) -
      (randomPerm n).prob (fun w => Agrees D v (Many.turn g w))| ≤
      ε * (randomPerm n).prob (fun w => Agrees D v (Many.turn g w)) := by
  let f (w : Sym n) := bit (Agrees D v (Many.turn g w))
  have hu : (D ∪ D.image v).card ≤ k := by
    have : (D.image v).card ≤ D.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  refine query_diff (f:=f) law hk hu ?_ (fun _ => bit_pos _)
  intro a b e
  unfold f
  congr 1
  exact propext (forall_congr' fun x => forall_congr' fun hx => by
    rw [Many.turn_apply,Many.turn_apply,e x (mem_union_left _ hx),
      e (v x) (mem_union_right _ (mem_image_of_mem _ hx))])

set_option maxHeartbeats 800000 in
private lemma turn_trace (law : μ.Mixes (Tuples n k) ε) (hk : k+2 ≤ n)
    (he : 0 ≤ ε) (small : ε ≤ 1)
    (len : 2*(l.length+l'.length) ≤ k) (g : A n) (X : Tuples n 1) (Y : Tape n 3) :
    let a := (tapes μ (Blocks.colour g) 3).prob (Both X l l' Y)
    let b := (tapes (randomPerm n) (Many.turn g) 3).prob (Both X l l' Y)
    |a-b| ≤ 7*ε*b := by
  dsimp only
  let D (i : Fin 3) := asks X Y i l ∪ asks X Y i l'
  let Q (i : Fin 3) := Agrees (D i) (Y i)
  have e : Both X l l' Y = fun Z => ∀ i, Q i (Z i) := funext fun Z => propext both_iff
  rw [e,tapes_joint,tapes_joint]
  let a (i : Fin 3) := μ.prob (fun w => Q i (Blocks.colour g w))
  let b (i : Fin 3) := (randomPerm n).prob (fun w => Q i (Many.turn g w))
  have ha (i) : 0 ≤ a i := μ.prob_nonneg _
  have hb (i) : 0 ≤ b i := Law.prob_nonneg _ _
  have h (i) : |a i - b i| ≤ ε * b i := by
    refine turn_relative law hk g (D i) ?_ (Y i)
    have z : (D i).card ≤ l.length * 1 + l'.length * 1 :=
      (card_union_le _ _).trans (Nat.add_le_add asks_count asks_count)
    omega
  have down : (∏ i, (1-ε) * b i) ≤ ∏ i, a i :=
    prod_le_prod (fun i _ => mul_nonneg (by linarith) (hb i))
      (fun i _ => by linarith only [(abs_le.mp (h i)).1])
  have up : (∏ i, a i) ≤ ∏ i, (1+ε) * b i :=
    prod_le_prod (fun i _ => ha i) (fun i _ => by linarith only [(abs_le.mp (h i)).2])
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at down up
  have bpos : 0 ≤ ∏ i, b i := prod_nonneg fun i _ => hb i
  have c : (1+ε)^3 ≤ 1+7*ε := by
    have s := mul_le_of_le_one_right he small
    nlinarith only [s,mul_le_mul_of_nonneg_left s he]
  have d : 1-7*ε ≤ (1-ε)^3 := by
    nlinarith only [he,sq_nonneg ε,mul_le_of_le_one_right (sq_nonneg ε) small]
  change |(∏ i, a i) - ∏ i, b i| ≤ 7*ε*∏ i, b i
  exact abs_le.mpr ⟨by linarith only [down,mul_le_mul_of_nonneg_right d bpos],
    by linarith only [up,mul_le_mul_of_nonneg_right c bpos]⟩

/-- Relative error weighted by disjoint uniform trace probabilities. -/
theorem transfer (law : μ.Mixes (Tuples n k) ε) (hk : k+2 ≤ n)
    (he : 0 ≤ ε) (small : ε ≤ 1) (len : 2*(l.length+l'.length) ≤ k)
    (g : A n) (X : Tuples n 1) (C : Tape n 3 → Prop)
    (determined : ∀ Y Z, Both X l l' Y Z → (C Z ↔ C Y)) :
    |(tapes μ (Blocks.colour g) 3).prob C -
      (tapes (randomPerm n) (Many.turn g) 3).prob C| ≤ 7*ε := by
  let ν := tapes μ (Blocks.colour g) 3
  let ν₀ := tapes (randomPerm n) (Many.turn g) 3
  let f := traces X l l'
  let J := univ.image f
  have allY (Y : Tape n 3) : f Y ∈ J := mem_image_of_mem _ (mem_univ _)
  change |ν.prob C - ν₀.prob C| ≤ _
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : 0 ≤ 7*ε) (ν₀.prob_le_one C))
  rw [ν.prob_cells f C (fun Y _ => allY Y),ν₀.prob_cells f C (fun Y _ => allY Y),
    ←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨Y,_,rfl⟩ := mem_image.mp hi
  have eq (Z) : f Z = f Y ↔ Both X l l' Y Z := traces_iff
  by_cases a : C Y
  · have e : (fun Z => f Z = f Y ∧ C Z) = Both X l l' Y :=
      funext fun Z => propext ((and_iff_left_of_imp fun h =>
        (determined Y Z ((eq Z).mp h)).mpr a).trans (eq Z))
    rw [e]
    exact turn_trace law hk he small len g X Y
  have none (Z) (h : f Z = f Y ∧ C Z) := a ((determined Y Z ((eq Z).mp h.1)).mp h.2)
  rw [ν.zero_prob (fun Z _ => none Z),ν₀.zero_prob (fun Z _ => none Z),
    sub_self,abs_zero,mul_zero]

def draw3 (L : ℕ) := Law.uniform (legalStrings_ready L)
def pairs3 (L : ℕ) := (draw3 L).independent (draw3 L)
def mass (X : Tuples n 1) (L : ℕ) (Y : Tape n 3) :=
  (draw3 L).prob (fun l => clean X Y l)
def collision (X : Tuples n 1) (L : ℕ) (Y : Tape n 3) :=
  (pairs3 L).prob (fun l => Meet X l.1 l.2 Y)
def reach (X : Tuples n 1) (L : ℕ) (Y : Tape n 3) :=
  (legalStrings L).image (dest X Y)

lemma same (L : ℕ) : (pairs3 L).prob (fun a => a.1 = a.2) ≤ ((2:ℝ)^L)⁻¹ := by
  rw [pairs3,Law.independent_prob]
  apply Law.cap
  intro l hl
  change ((legalStrings L).card:ℝ)⁻¹ * (∑ r ∈ legalStrings L, bit (l = r)) ≤ _
  rw [sum_eq_single_of_mem l hl (fun j _ ne => bit_no (Ne.symm ne)),
    bit_yes rfl,mul_one]
  exact inv_anti₀ (by positivity) (by exact_mod_cast legalStrings_card L)

/-- The two retained-path estimates at the opening law. -/
theorem moments (law : μ.Mixes (Tuples n k) ε) (hk : k+2 ≤ n)
    (he : 0 ≤ ε) (small : ε ≤ 1) (budget : 4*L ≤ k) (hd : 4*(L:ℝ)+1 < n)
    (g : A n) (X : Tuples n 1) :
    let ν := tapes μ (Blocks.colour g) 3
    1 - (L:ℝ) * ((fixed g).card / ((n:ℝ)-2*L) + L * ((n:ℝ)-2*L-1)⁻¹) - 7*ε ≤
        ν.mean (mass X L) ∧
      ν.mean (collision X L) ≤ ((n:ℝ)-4*L-1)⁻¹ + ((2:ℝ)^L)⁻¹ + 7*ε := by
  intro ν
  have np : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have h := fresh_model np g 3
  let ν₀ := tapes (randomPerm n) (Many.turn g) 3
  have hf : (n:ℝ)*(1-(moved g).card/(n:ℝ)) ≤ (fixed g).card := by
    have e : ((fixed g).card:ℝ)+(moved g).card = n := by exact_mod_cast fixed_count g
    rw [mul_sub,mul_one,mul_div_cancel₀ _ np.ne']
    linarith only [e]
  constructor
  · rw [show ν.mean (mass X L) = (draw3 L).mean (fun l => live ν X l) from
      ν.swap (draw3 L) (fun Y l => bit (clean X Y l))]
    apply Law.lower
    intro l hl
    obtain ⟨len,leg⟩ := legalStrings_mem hl
    have a := path_survival (X:=X) h hf hd len.le leg
    have b := transfer (l:=l) (l':=[]) law hk he small (by simp only [List.length_nil];omega) g X
      (fun Y => clean X Y l) (fun _ _ e => e.1.clean_iff)
    change |live ν X l - live ν₀ X l| ≤ _ at b
    linarith only [a,(abs_le.mp b).1]
  rw [show ν.mean (collision X L) = (pairs3 L).mean (fun l => ν.prob (Meet X l.1 l.2))
    from ν.swap (pairs3 L) (fun Y l => bit (Meet X l.1 l.2 Y))]
  have c : 0 ≤ ((n:ℝ)-4*L-1)⁻¹ := inv_nonneg.mpr (by linarith)
  refine le_trans ?_ (add_le_add_left
    (add_le_add_right (same L) (((n:ℝ)-4*L-1)⁻¹)) (7*ε))
  rw [Law.prob,← (pairs3 L).const (((n:ℝ)-4*L-1)⁻¹),
    ← (pairs3 L).const (7*ε),← Law.mean_add,← Law.mean_add]
  apply Law.mono
  rintro ⟨l,r⟩ hr
  obtain ⟨a,b⟩ := mem_product.mp hr
  have la : l.length = L := (legalStrings_mem a).1
  have lb : r.length = L := (legalStrings_mem b).1
  change ν.prob (Meet X l r) ≤ _ + bit (l = r) + _
  by_cases e : l = r
  · rw [bit_yes e]; linarith only [ν.prob_le_one (Meet X l r),he,c]
  rw [bit_no e,add_zero]
  have m := path_collision (X:=X) h hd la.le lb.le e
  have tr := transfer (l:=l) (l':=r) law hk he small (by rw [la,lb];omega) g X (Meet X l r) (by
    intro Y Z e
    rw [Meet,Meet,Together,Together,e.1.clean_iff,e.2.clean_iff,e.1.eq,e.2.eq])
  change |ν.prob (Meet X l r) - ν₀.prob (Meet X l r)| ≤ _ at tr
  linarith only [m,(abs_le.mp tr).2]

set_option maxHeartbeats 800000 in
theorem scores (sz : Size n q) (law : μ.Mixes (Tuples n k) (precision n k))
    (hk : k+2 ≤ n) (low : 1 ≤ k) (budget : 4*L ≤ k)
    (hl : (L:ℝ) ≤ q) (hl' : (n:ℝ)^10 ≤ 2^L) (hi : ((fixed g).card:ℝ) ≤ q^990)
    (X : Tuples n 1) :
    let ν := tapes μ (Blocks.colour g) 3
    1-(q^8)⁻¹ ≤ ν.mean (mass X L) ∧
      (n:ℝ)*ν.mean (collision X L) ≤ 1+(q^8)⁻¹ := by
  intro ν
  have np := sz.large.pos
  have qp := sz.pos
  have card := sz.card
  have room : 10^8*q ≤ (n:ℝ) := by
    simpa only [pow_one] using (sz.step (by decide : 1 < 1000)).trans_eq sz.total
  have hd : 4*(L:ℝ)+1 < n := by linarith only [hl,room,sz.big]
  have ep : 0 ≤ precision n k := by unfold precision; positivity
  have es : precision n k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ sz.large.one.le)
  have tiny : 7 * precision n k ≤ ((n:ℝ)^4)⁻¹ := by
    have a := pow_le_pow_right₀ sz.large.one.le (by omega : 4+1 ≤ 10*k)
    rw [pow_succ] at a
    unfold precision
    field_simp
    linarith only [a,mul_le_mul_of_nonneg_right (show 7 ≤ (n:ℝ) by linarith)
      (pow_nonneg np.le 4)]
  obtain ⟨fst,snd⟩ := moments law hk ep es budget hd g X
  have cost : ((fixed g).card:ℝ) / ((n:ℝ)-2*L) + L * ((n:ℝ)-2*L-1)⁻¹ ≤
      2*((q^10)⁻¹+(q^10)⁻¹) := by
    have p : (n:ℝ)/2 ≤ (n:ℝ)-2*L-1 := by linarith only [hl,room,sz.big]
    have a (x y : ℝ) (xx : 0 ≤ x) (u : x ≤ q^990) (v : (n:ℝ)/2 ≤ y) :
        x/y ≤ 2*(q^10)⁻¹ := by
      refine (div_le_div_of_nonneg_left xx (by positivity) v).trans ?_
      rw [← sz.total]
      refine (div_le_div_of_nonneg_right u (by positivity : 0 ≤ q^1000 / 2)).trans_eq ?_
      field_simp
    rw [← div_eq_mul_inv,mul_add]
    exact add_le_add (a _ _ (by positivity) hi (by linarith))
      (a _ _ (by positivity) (hl.trans (le_self_pow₀ sz.one (by decide))) p)
  have c : (n:ℝ)*((n:ℝ)-4*L-1)⁻¹ ≤ 1+(q^10)⁻¹ := by
    have step : 10^8*q^11 ≤ (n:ℝ) := (sz.step (by decide)).trans_eq sz.total
    have b : 0 < (n:ℝ)-4*L-1 := by linarith
    field_simp
    linarith only [step,mul_le_mul_of_nonneg_right hl (pow_nonneg qp.le 10),
      le_self_pow₀ sz.one (show (11:ℕ) ≠ 0 by decide),
      pow_le_pow_right₀ sz.one (by decide : 10 ≤ 11),sz.big,hl]
  constructor
  · have lower := (sz.first_rate (p:=1-(q^10)⁻¹) hl (by linarith)).2
    refine le_trans ?_ fst
    linarith only [lower,mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) L),tiny]
  have a : (n:ℝ) * ((2:ℝ)^L)⁻¹ ≤ (n:ℝ)⁻¹ := by
    field_simp
    exact (pow_le_pow_right₀ sz.large.one.le (by decide : 2 ≤ 10)).trans hl'
  have b : (n:ℝ) * ((n:ℝ)^4)⁻¹ ≤ (n:ℝ)⁻¹ := by
    field_simp
    exact one_le_pow₀ sz.large.one.le
  have d : 3*(q^10)⁻¹ ≤ (q^8)⁻¹ := by
    field_simp
    linarith only [sz.sliver (by decide : 0 < 2)]
  refine (mul_le_mul_of_nonneg_left snd np.le).trans ?_
  linarith only [c,a,b,d,sz.negligible 10 (by decide),mul_le_mul_of_nonneg_left tiny np.le]

/-- A linear form of Cauchy--Schwarz for later averaging. -/
lemma linear (X : Tuples n 1) (L : ℕ) (Y : Tape n 3) :
    2*(n:ℝ)*mass X L Y ≤ ((reach X L Y).card:ℝ)+(n:ℝ)^2*collision X L Y := by
  have h : (mass X L Y)^2 ≤ ((reach X L Y).card:ℝ)*collision X L Y :=
    (draw3 L).collision_size (fun l => clean X Y l) (dest X Y) _
      (fun _ hl => mem_image_of_mem _ hl)
  have c : 0 ≤ collision X L Y := (pairs3 L).prob_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ)),
    sq_nonneg (((reach X L Y).card:ℝ)-(n:ℝ)^2*collision X L Y)]

/-- Quantitative failure bound for one fixed starting point. -/
theorem likely {W : Finset (Tape n 3)} (ν : Law W) (sz : Size n q)
    (fst : 1-(q^8)⁻¹ ≤ ν.mean (mass X L)) (snd : (n:ℝ)*ν.mean (collision X L) ≤ 1+(q^8)⁻¹) :
    ν.prob (fun Y => ¬ (1-(q^6)⁻¹)*(n:ℝ) < ((reach X L Y).card:ℝ)) ≤ 3*(q^2)⁻¹ := by
  let count (Y : Tape n 3) := ((reach X L Y).card:ℝ)
  have full (Y : Tape n 3) : count Y ≤ (n:ℝ) := by
    have a := Finset.card_le_univ (reach X L Y)
    rw [tuple_card,Nat.descFactorial_one] at a
    exact Nat.cast_le.mpr a
  have m : 2*(n:ℝ)*ν.mean (mass X L) ≤ ν.mean count + (n:ℝ)^2*ν.mean (collision X L) := by
    rw [←ν.scale,←ν.scale,←ν.mean_add]
    exact ν.mono fun Y _ => linear X L Y
  have np := sz.large.pos
  have qp := sz.pos
  have hp : 0 < (q^6)⁻¹*(n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  refine (ν.markov (P:=fun Y => ¬ (1-(q^6)⁻¹)*(n:ℝ) < ((reach X L Y).card:ℝ))
    (f:=fun Y => (n:ℝ)-count Y) (fun Y _ => sub_nonneg.mpr (full Y))
    (fun Y _ h => by change _ ≤ (n:ℝ)-((reach X L Y).card:ℝ);linarith only [not_lt.mp h])).trans ?_
  rw [ν.mean_sub,ν.const]
  have e : (q^6)⁻¹*(n:ℝ)*(3*(q^2)⁻¹) = 3*(q^8)⁻¹*n := by field_simp
  rw [e]
  linarith only [m,mul_le_mul_of_nonneg_left fst np.le,mul_le_mul_of_nonneg_left snd np.le]

def point : Tuples n 1 ↪ Fin n :=
  ⟨fun x => x 0,fun x y e => Function.Embedding.ext fun i => by
    rw [Subsingleton.elim i 0]; exact e⟩

lemma belongs {H : Subgroup (A n)} {Y : Tape n 3} (m : ∀ i, ∃ v : H, v.val.val = Y i)
    (X : Tuples n 1) (l : List (Fin 3)) : point (dest X Y l) ∈ orb H (point X) := by
  induction l with
  | nil => rw [Paths.start];exact orb_self _ _
  | cons i l ih =>
    obtain ⟨v,e⟩ := m i
    rw [← orb_shift ih]
    refine mem_orb.mpr ⟨v,?_⟩
    change v.val.val (dest X Y l 0) = _
    rw [e]
    rfl

end Giant

open Giant

/-- Three conjugates at radius s+2r. Their common fixed set and the
large starting orbit come from the same sample. -/
theorem giant_orbit {n : ℕ} {q r s : ℝ} {S : Finset (A n)} {g : A n}
    (sz : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s) (level : Level S r (start n))
    (hg : g ∈ ball S s) (lo : q^970 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B ⊆ ball S (s+2*r), ∃ (F : Finset (Fin n)) (x : Fin n),
      fixes B F ∧ q^910/2 ≤ (F.card:ℝ) ∧
        (1-(q^6)⁻¹)*(n:ℝ) ≤ ((orb (gen B) x).card:ℝ) := by
  obtain ⟨k,μ,law⟩ := level
  obtain ⟨L,len,hl,pow⟩ := sz.steps
  have hn := sz.large.size
  let X : Tuples n 1 := Fin.castLEEmb (by omega)
  let ν := tapes μ (Blocks.colour g) 3
  have fixed_event := common_three sz (sz.exact_kernel law k (by omega)) lo
  have a := scores sz law k (by omega) (by omega) hl pow hi X
  have b := likely ν sz a.1 a.2
  obtain ⟨Y,hy,hf,he⟩ := ν.avoid_two fixed_event b (by
    linarith only [sz.tiny (by decide : 0 < 10),sz.tiny (by decide : 0 < 2)])
  replace hf := not_not.mp hf
  replace he := not_not.mp he
  obtain ⟨w,hw,rfl⟩ := (@mem_image _ _ (fun _ _ => Classical.propDecidable _) _ _ _).mp hy
  let Y := produce (Blocks.colour g) w
  let B := univ.image fun i => back (w i) g
  refine ⟨B,?_,common Y,point X,?_,hf,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact back_length hr hs (pool_mem.mp hw i) hg
  · intro v hv x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact common_mem.mp hx i
  have m (i : Fin 3) : ∃ v : gen B, v.val.val = Y i :=
    ⟨⟨back (w i) g,Subgroup.subset_closure (mem_image_of_mem _ (mem_univ i))⟩,rfl⟩
  have sub : (reach X L Y).map point ⊆ orb (gen B) (point X) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    obtain ⟨l,_,rfl⟩ := mem_image.mp ha
    exact belongs m X l
  have c := card_le_card sub
  rw [card_map] at c
  exact he.le.trans (Nat.cast_le.mpr c)

end Babai.Alt.Reading
end
