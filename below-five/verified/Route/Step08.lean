import Route.Step07

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Improved, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Improved/TwoToThree.lean -/
/-!
# From a law on two letters to growth on triples
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


/-- A comparison on triples costs only a power of log n in the pair radius. -/
theorem expansion (hn : Tall n) (hr : (n:ℝ) ≤ r) (mix : Level S r 2)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S)
    (top : 3 ≤ stop n) :
    Grows S (r+(3*(10*r)+3*(10*r))) 3 (Tri.margin n^5*1) := by
  by_contra fail
  have rp := hn.pos.le.trans hr
  have f := hn.plus
  obtain ⟨P,G,H,d,q,t⟩ := scaled_obstruction (k:=1) (r:=10*r) hn
    (Tri.margin_size hn).1 (by unfold fine;positivity : 0 < fine n) (finer hn)
    (Tri.margin_size hn).2 (by push_cast;linarith only [spare_delta hn]) top
    (by positivity) rp (Grows.base (by decide) mix) le_rfl fail
  obtain ⟨ν,h⟩ := draw_of_level hn mix
  exact (clipped h rp q t).impossible hn hr (Tri.escape hn v far)

end Diameter250.Initial.Duo
end

/- Improved/FourRadius.lean -/
/-!
# Word length of the first transports on triples and quadruples

The obstruction uses words of at most quadratic length. When the
volume condition holds earlier we can shorten these words. The
passage from expansion to transport takes polylogarithmically many steps.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

lemma spare_factor (hn : Tall n) : 6*(n:ℝ)^2 ≤ (n:ℝ)^(203/100:ℝ) := by
  have t := hn.pos
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_rpow t]
  push_cast
  linarith only [hn.L,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

lemma available (hn : Tall n) : cost S ≤ (n:ℝ)^(203/100:ℝ) := by
  apply le_trans _ (spare_factor hn)
  have b := le_self_pow₀ hn.one.le (by decide : (2:ℕ) ≠ 0)
  have a := anchor_le hn S
  unfold cost
  linarith only [b,a,mul_le_mul_of_nonneg_left a hn.pos.le]

lemma cost_quick (hn : Tall n)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ))) :
    cost S ≤ (n:ℝ)^(161/100:ℝ) := by
  have c : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)*(n:ℝ) :=
    le_mul_of_one_le_right (by positivity) hn.one.le
  have e : 6*((n:ℝ)^(1/1000:ℝ)*(n:ℝ)) ≤ (n:ℝ)^(161/100:ℝ) := by
    have pos := hn.pos
    rw [←rpow_add_one pos.ne',←log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow hn.pos,log_rpow hn.pos]
    linarith only [hn.L,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  rw [cost,anchor_eq v]
  linarith only [c,e]

lemma pay_quick (hn : Tall n) : 122*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := by
  have l := hn.plus
  have t := hn.pos
  have n1 : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have price_pos : 0 < margin n := by have := (margin_size hn).1;omega
  let u := (margin n:ℝ)^5
  have pos : 1 ≤ u := one_le_pow₀ (Nat.one_le_cast.mpr price_pos)
  have u0 := zero_lt_one.trans_le pos
  have x : 1 ≤ log (n:ℝ)^2 := one_le_pow₀ n1
  have c : (countSteps n (margin n^5):ℝ) ≤ 5*u*log (n:ℝ)^2 := by
    rw [countSteps,Nat.cast_pow]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    change (u+1)*(log (n:ℝ)^2+1)+1 ≤ _
    nlinarith only [pos,x,mul_le_mul pos x zero_le_one u0.le,
      le_mul_of_one_le_left (by positivity : 0 ≤ log (n:ℝ)^2) pos,
      le_mul_of_one_le_right u0.le x]
  have m : (margin n:ℝ) ≤ 101*log (n:ℝ)^2 := by
    unfold margin
    linarith only [x,Nat.ceil_lt_add_one (show 0 ≤ 100*log (n:ℝ)^2 by positivity)]
  have k := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr price_pos) m
  rw [log_mul (by norm_num) (by positivity),log_pow] at k
  apply (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 122)).trans
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) u0.ne',log_pow,log_rpow t]
  rw [log_pow]
  push_cast at k ⊢
  have fee : 12*log (log (n:ℝ)) + 1000 ≤ 1/1000*log (n:ℝ) := by
    linarith only [hn.long,hn.toRoom.logs,hn.deep]
  linarith! only [k,fee,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 122),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101)]

lemma pay (hn : Tall n) : 122*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/100:ℝ) :=
  (pay_quick hn).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

theorem third (hn : Tall n) (mix : Level S ((n:ℝ)^(201/100:ℝ)) 2)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 3 ≤ stop n) :
    Reaches (ball S ((n:ℝ)^(202/100:ℝ))) (Tuples n 3) := by
  have t := hn.pos
  let r := (n:ℝ)^(201/100:ℝ)
  have hr : (n:ℝ) ≤ r := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have b : Grows S (r+(3*(10*r)+3*(10*r))) 3 (margin n^5*1) :=
    Duo.expansion hn hr mix v far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (pay hn)
    (show 0 ≤ (n:ℝ)^(201/100:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [←rpow_add t]
  norm_num

theorem fourth (hn : Tall n) (mix : Level S ((n:ℝ)^(203/100:ℝ)) 3)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 4 ≤ stop n) :
    Reaches (ball S ((n:ℝ)^(204/100:ℝ))) (Tuples n 4) := by
  have t := hn.pos
  let r := (n:ℝ)^(203/100:ℝ)
  have c : 14*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/100:ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ) ≤ 122)
      (Nat.cast_nonneg _)).trans (pay hn)
  have b : Grows S (r+(3*r+3*r)) 4 (margin n^5*1) := expansion hn (available hn) mix v far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right c
    (show 0 ≤ (n:ℝ)^(203/100:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [←rpow_add t]
  norm_num

theorem third_quick (hn : Tall n) (mix : Level S ((n:ℝ)^(1613/1000:ℝ)) 2)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 3 ≤ stop n) :
    Reaches (ball S ((n:ℝ)^(1614/1000:ℝ))) (Tuples n 3) := by
  have t := hn.pos
  let r := (n:ℝ)^(1613/1000:ℝ)
  have hr : (n:ℝ) ≤ r := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have b : Grows S (r+(3*(10*r)+3*(10*r))) 3 (margin n^5*1) :=
    Duo.expansion hn hr mix v far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (pay_quick hn)
    (show 0 ≤ (n:ℝ)^(1613/1000:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [←rpow_add t]
  norm_num

theorem fourth_quick (hn : Tall n) (mix : Level S ((n:ℝ)^(1617/1000:ℝ)) 3)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 4 ≤ stop n)
    (hr : cost S ≤ (n:ℝ)^(1617/1000:ℝ)) :
    Reaches (ball S ((n:ℝ)^(1618/1000:ℝ))) (Tuples n 4) := by
  have t := hn.pos
  let r := (n:ℝ)^(1617/1000:ℝ)
  have c : 14*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/1000:ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ) ≤ 122)
      (Nat.cast_nonneg _)).trans (pay_quick hn)
  have b : Grows S (r+(3*r+3*r)) 4 (margin n^5*1) := expansion hn hr mix v far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right c
    (show 0 ≤ (n:ℝ)^(1617/1000:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [←rpow_add t]
  norm_num

end Diameter250.Initial.Tri
end

/- Improved/Lift.lean -/
/-!
# Accounting for words in the stabilizer
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

open Equiv Perm
namespace Active
variable {I : Finset (Fin n)} (e : Active I m)

def short (S : Finset (A n)) := e.restrictSet (ball S (2*anchor S))

lemma large_word {g : A m} (h : g ∈ e.short S) : e.extend g ∈ ball S (2*anchor S) :=
  (e.restrict_iff).mp h

lemma product (w : List (A m)) (h : ∀ a ∈ w, a ∈ e.short S ∨ a⁻¹ ∈ e.short S) :
    e.extend w.prod ∈ ball S ((w.length:ℝ)*(2*anchor S)) := by
  have h0 := anchor_nonneg S
  induction w with
  | nil => rw [List.prod_nil,map_one];exact one_ball _ _
  | cons a w ih =>
    rw [List.forall_mem_cons] at h
    have ha : e.extend a ∈ ball S (2*anchor S) := by
      rcases h.1 with l|l
      · exact e.large_word l
      simpa only [map_inv,inv_inv] using mem_ball_inv (e.large_word l)
    rw [List.prod_cons,map_mul,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact mem_ball_mul (by positivity) (by positivity) ha (ih h.2)

lemma words {g : A m} (_hn : Tall n) (le : m ≤ n) (rad : Tri.cost S ≤ r)
    (h : g ∈ ball (e.short S) ((m:ℝ)*2)) : e.extend g ∈ ball S r := by
  obtain ⟨w,hw,cap,rfl⟩ := (mem_ball_iff (by positivity)).mp h
  apply ball_mono _ (e.product w hw)
  apply le_trans _ rad
  have u : (m:ℝ) ≤ n := Nat.cast_le.mpr le
  have h0 := anchor_nonneg S
  calc
    _ ≤ (n:ℝ)*2*(2*anchor S) :=
      mul_le_mul_of_nonneg_right (cap.trans (mul_le_mul_of_nonneg_right u (by norm_num)))
        (by positivity)
    _ = (n:ℝ)*(2*(2*anchor S)) := mul_assoc _ _ _
    _ ≤ Tri.cost S := by
      unfold Tri.cost
      exact le_add_of_nonneg_left (by positivity)

lemma pin_cost (hn : Tall n) (hm : Tall m) (le : m ≤ n) (small : I.card ≤ stop n)
    {T : Finset (Fin m)} (cap : (T.card:ℝ) < log (m:ℝ)^(151/100:ℝ)) :
    ((I ∪ T.image e.letter).card:ℝ)*log (n:ℝ) < log (n:ℝ)^(257/100:ℝ) := by
  have l := hn.plus
  have p := rpow_pos_of_pos l (151/100)
  have a : (I.card:ℝ) ≤ log (n:ℝ)^(151/100:ℝ) := by
    apply le_trans (by linarith only [Nat.cast_le (α:=ℝ) |>.mpr small,short_stop hn,l] :
        (I.card:ℝ) ≤ log (n:ℝ))
    exact (rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le (by linarith only [hn.L])
      (by norm_num))
  have b := cap.trans_le (rpow_le_rpow hm.plus.le (log_le_log hm.pos (Nat.cast_le.mpr le))
    (by norm_num))
  have c : ((I ∪ T.image e.letter).card:ℝ) ≤ 2 * log (n:ℝ)^(151/100:ℝ) := by
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add,card_image_of_injective _ e.injective_letter]
    linarith only [a,b]
  have d : 2 < log (n:ℝ)^(6/100:ℝ) := by
    rw [←log_lt_log_iff (by norm_num) (by positivity),log_rpow l]
    linarith only [hn.deep,log_two_lt_d9]
  apply (mul_le_mul_of_nonneg_right c l.le).trans_lt
  apply (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right d p) l).trans_le
  rw [←rpow_add l,←rpow_add_one l.ne',show (6:ℝ)/100+151/100+1 = 257/100 by norm_num]

theorem escape (hn : Tall n) (hm : Tall m) (le : m ≤ n) (small : I.card ≤ stop n)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) :
    ShortEscape (e.short S) := by
  intro T cap
  obtain ⟨g,hg,ne,p⟩ := nontrivial_fixer (by have := hn.size;omega) (anchor_nonneg S) rfl
    ((e.pin_cost hn hm le small cap).trans_le (anchor_volume v))
  have u := e.undo (v:=g) (fun i hi => p i (mem_union_left _ hi))
  have h : e.project g ∈ e.short S := e.restrict_iff.mpr (by rwa [u])
  refine ⟨e.project g, subset_ball (by norm_num) h, ?_,?_⟩
  · intro i hi
    apply e.injective_letter
    rw [←e.extends_on,u]
    exact p _ (mem_union_right _ (mem_image_of_mem _ hi))
  have a := e.support (e.project g)
  rw [u] at a
  have hg' : g ∈ ball S (2*(n:ℝ)) :=
    ball_mono (mul_le_mul_of_nonneg_left (anchor_le hn S) (by norm_num)) hg
  exact le.trans_lt ((far g hg' ne).trans_le (Nat.mul_le_mul_left _ a))

end Active
end Diameter250.Initial
end

/- Improved/Projection.lean -/
/-!
# The two graphs on the letters outside the pinned set
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

open Equiv Perm
namespace Active
variable {I : Finset (Fin n)} (e : Active I m)
variable {G H : Arcs n} {P : Finset (Fin n)}

def graph (G : Arcs n) : Arcs m :=
  univ.filter fun v => (e.letter v.1,e.letter v.2) ∈ G

def rest (P : Finset (Fin n)) := univ.filter fun x => e.letter x ∈ P

@[simp] lemma edge {x y : Fin m} :
    (x,y) ∈ e.graph G ↔ (e.letter x,e.letter y) ∈ G := by simp [graph]

@[simp] lemma rest_mem {x : Fin m} : x ∈ e.rest P ↔ e.letter x ∈ P := by simp [rest]

lemma rest_card (sub : I ⊆ P) : (e.rest P).card ≤ P.card - I.card := by
  have b : (e.rest P).image e.letter ⊆ P \ I := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_sdiff.mpr ⟨e.rest_mem.mp hx,e.free x⟩
  have a := card_le_card b
  rwa [card_image_of_injective _ e.injective_letter,card_sdiff_of_subset sub] at a

lemma all_edges (a : Full S r k P G H d) (sub : I ⊆ P) :
    G.card ≤ (e.graph G).card := by
  apply le_trans _ (card_image_le (f:=fun u : Fin m × Fin m => (e.letter u.1,e.letter u.2)))
  apply card_le_card
  rintro ⟨x,y⟩ he
  obtain ⟨p,q⟩ := a.avoids he
  obtain ⟨i,rfl⟩ := e.covers (x:=x) (fun h => p (sub h))
  obtain ⟨j,rfl⟩ := e.covers (x:=y) (fun h => q (sub h))
  exact mem_image.mpr ⟨(i,j),e.edge.mpr he,rfl⟩

lemma restriction (h : Bounded H d) : Bounded (e.graph H) d := by
  constructor
  · intro x
    have z : (row (e.graph H) x).image e.letter ⊆ row H (e.letter x) := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact row_iff.mpr (e.edge.mp (row_iff.mp hy))
    rw [← card_image_of_injective _ e.injective_letter]
    exact (card_le_card z).trans (h.out _)
  · intro x
    have z : (col (e.graph H) x).image e.letter ⊆ col H (e.letter x) := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact col_iff.mpr (e.edge.mp (col_iff.mp hy))
    rw [← card_image_of_injective _ e.injective_letter]
    exact (card_le_card z).trans (h.into _)
  exact fun i he => h.simple _ (e.edge.mp he)

theorem diagram (a : Full S r k P G H d) (sub : I ⊆ P)
    (hm : Tall m) (size : m + I.card = n) (few : k-I.card ≤ root m) :
    Diagram (e.rest P) (e.graph G) (e.graph H) d := by
  have p := a.pins
  have q := card_le_card sub
  refine ⟨hm,a.pos,by have := a.half;omega,
    (e.rest_card sub).trans (by omega),?_,e.restriction a.bounded,?_⟩
  · rintro ⟨i,j⟩ h
    exact e.edge.mpr (a.sub (e.edge.mp h))
  have u : (m:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have dx : δ n ≤ δ m := le_rfl
  have c : 0 ≤ 1-2*δ m := by linarith only [(tiny hm).2]
  apply le_trans _ (a.edges.trans (Nat.cast_le.mpr (e.all_edges a sub)))
  have g : 1-2*δ m ≤ 1-2*δ n := by linarith only [dx]
  exact mul_le_mul_of_nonneg_right (mul_le_mul g u (Nat.cast_nonneg _) (c.trans g))
    (Nat.cast_nonneg _)

theorem shifts (hn : Tall n) (le : m ≤ n) (rad : Tri.cost S ≤ r)
    (a : Full S r k P G H d) :
    Shifts (e.short S) ((m:ℝ)*2) (e.restrictSet (ball S r)) (e.rest P)
      (e.graph G) (e.graph H) := by
  intro v hv g hg pin x y he
  let w := v*g*v⁻¹
  have hw : e.extend w ∈ ball S (3*r) := by
    unfold w
    rw [map_mul,map_mul,map_inv]
    have p := (Tri.cost_nonneg S).trans rad
    exact ball_mono (by linarith only : r+2*r ≤ 3*r) <|
      conjugate_length p p (e.words hn le rad hg) (e.restrict_iff.mp hv)
  have fix : Pins (e.extend w) P := by
    intro z hz
    by_cases zi : z ∈ I
    · exact e.extends_off w _ zi
    obtain ⟨i,rfl⟩ := e.covers zi
    rw [e.extends_on]
    apply congrArg e.letter
    change v.val (g.val (v.val.symm i)) = i
    rw [pin _ (mem_image_of_mem _ (e.rest_mem.mpr hz)),apply_symm_apply]
  have h := a.acts _ hw fix (e.edge.mp he)
  have move (i : Fin m) : (e.extend w).val (e.letter (v.val i)) = e.letter (v.val (g.val i)) := by
    rw [e.extends_on]
    change e.letter (v.val (g.val (v.val.symm (v.val i)))) = _
    rw [symm_apply_apply]
  rw [move,move] at h
  exact e.edge.mpr h

end Active
end Diameter250.Initial
end

/- Improved/Block.lean -/
/-!
# Expanding a whole block by the same law
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
open Filter
variable {a b j : ℕ}

def width (n : ℕ) := root n / 4

def Ample (n : ℕ) := ∀ m : ℕ, n ≤ 2*m → Tall m

lemma eventually_ample : ∀ᶠ n : ℕ in atTop, Ample n := by
  obtain ⟨u,threshold⟩ := eventually_atTop.1 eventually_tall
  filter_upwards [eventually_ge_atTop (2*u)] with n h
  exact fun m e => threshold _ (by omega)

lemma width_le (hm : Tall m) (le : n ≤ 2*m) (hn : Tall n) : width n + 6 ≤ root m := by
  have mp := hm.pos
  have h := Real.log_le_log hn.pos (show (n:ℝ) ≤ 2*m by exact_mod_cast le)
  rw [log_mul (by norm_num) mp.ne'] at h
  have q : log (n:ℝ) ≤ 4*log (m:ℝ) := by linarith only [h,hm.L,log_two_lt_d9]
  have u : √(log (n:ℝ)) ≤ 2*√(log (m:ℝ)) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hm.plus.le]
    linarith only [q]
  have a : root n ≤ 2 * root m := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact u.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  unfold width
  have := root_big hm
  omega

lemma ample_size (hn : Tall n) (small : a ≤ stop n) (e : m+a = n) : n ≤ 2*m := by
  have q := Real.log_le_sub_one_of_pos hn.pos
  have h : 2*(a:ℝ) ≤ n := by
    linarith only [q,short_stop hn,Nat.cast_le (α:=ℝ) |>.mpr small,hn.plus]
  have y : 2*a ≤ n := by exact_mod_cast h
  omega

/-- Pin b−4 letters permanently. Only the remaining prefix must be
paid for when testing another random translate of the same slice. -/
theorem advance {L : ℕ} (hn : Tall n) (amp : Ample n) (rad : Tri.cost S ≤ r)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S)
    (low : 4 ≤ b) (mix : Level S r b) (above : b < k+2) (locality : k+2 ≤ b+width n)
    (top : k+2 ≤ stop n) (hR : 0 ≤ R) (large : 1 ≤ L)
    (gap : Grows S R (k+1) L) : Grows S (R+(3*r+3*r)) (k+2) (toll*L) := by
  by_contra miss
  obtain ⟨P,G,H,d,q⟩ := obstruction hn top ((Tri.cost_nonneg S).trans rad) hR gap large miss
  have p := q.pins
  obtain ⟨I,sub,size⟩ := exists_subset_card_eq (by omega : b-4 ≤ P.card)
  let m := Fintype.card {x : Fin n // x ∉ I}
  let e : Active I m := (Fintype.equivFin _).symm
  have total : m + I.card = n := by
    unfold m
    rw [Fintype.card_subtype_compl, Fintype.card_fin,Fintype.card_coe]
    have y := mix.1
    omega
  have near := ample_size hn (by omega : I.card ≤ stop n) total
  have hm := amp m near
  have lm : m ≤ n := by omega
  obtain ⟨ν,hν⟩ := e.sampling hn hm lm (by omega : I.card+4 ≤ b) mix
  have z := e.diagram q sub hm total (by have := width_le hm near hn;omega)
  let o : Scene (e.short S) ((m:ℝ)*2) :=
    ⟨_,_,_,_,_,ν,z,e.shifts hn lm rad q,le_rfl,hν⟩
  exact o.impossible (e.escape hn hm lm (by omega) v far)

theorem expand_block (hn : Tall n) (amp : Ample n) (rad : Tri.cost S ≤ r)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (low : 4 ≤ b)
    (mix : Level S r b) (locality : j ≤ width n) (top : b+j ≤ stop n) :
    Grows S ((1+6*(j:ℝ))*r) (b+j) (toll^j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero,one_mul,pow_zero,Nat.add_zero]
    exact Grows.base (by omega) mix
  | succ j ih =>
    have prev : Grows S ((1+6*(j:ℝ))*r) (b+j) (toll^j) := ih (by omega) (by omega)
    have hr := (Tri.cost_nonneg S).trans rad
    rw [pow_succ',Nat.cast_succ,
      show (1+6*((j:ℝ)+1))*r = (1+6*(j:ℝ))*r + (3*r+3*r) by ring,
      show b+(j+1)=b+j-1+2 by omega]
    rw [show b+j=b+j-1+1 by omega] at prev
    intro X Y push small
    exact advance (k:=b+j-1) hn amp rad v far low mix (by omega) (by omega) (by omega)
      (by positivity) (pow_pos toll_pos j) prev push small

theorem block (hn : Tall n) (amp : Ample n) (rad : Tri.cost S ≤ r)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (low : 4 ≤ b)
    (mix : Level S r b) (locality : j ≤ width n) (top : b+j ≤ stop n) :
    Reaches (ball S (step n^width n*r)) (Tuples n (b+j)) := by
  have gap : Grows S ((1+6*(j:ℝ))*r) (b+j) (toll^j) := expand_block hn amp rad v far low mix locality top
  have hr := (Tri.cost_nonneg S).trans rad
  have big : height n ≤ (width n:ℝ) := by
    have v : root n ≤ 5*width n := by
      unfold width
      have := root_big hn
      omega
    have u : (root n:ℝ) ≤ 5*width n := by exact_mod_cast v
    linarith only [u,root_lo hn,lowerH hn]
  have c : ((b+j:ℕ):ℝ) ≤ log (n:ℝ) :=
    (Nat.cast_le.mpr top).trans (by linarith only [short_stop hn,hn.plus])
  apply (gap.transport hn (by positivity) c).mono
  apply ball_mono
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (pay_block_aux toll_pos toll_log hn locality big) hr

end Diameter250.Initial
end
