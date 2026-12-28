import Six.OrbitRestricted
import Six.OrbitSmall

/-! The random permutation on one free block and d small blocks.
See paper.tex lines 487–523. -/
noncomputable section
open Equiv Finset GroupDiameter Classical
open Equiv.Perm (viaEmbeddingHom)
open Six.OrbitAverage Six.OrbitSquare Six.OrbitSmall

namespace Six.OrbitDraw

variable {ℓ h d m s t b : ℕ}

theorem free (f : Fin h ↪ Fin ℓ) (p : Perm (Fin ℓ)) (q : Perm (Fin h))
    (eq : ∀ a, p (f a) = f (q a)) : Free p q := by
  let D := univ.map f
  have inv (a : Fin ℓ) : p a ∈ D ↔ a ∈ D := by
    constructor
    · intro ha
      obtain ⟨z,_,hz⟩ := mem_map.mp ha
      obtain ⟨x,rfl⟩ := q.surjective z
      exact mem_map.mpr ⟨x,mem_univ _,p.injective ((eq x).trans hz)⟩
    · intro ha
      obtain ⟨z,_,rfl⟩ := mem_map.mp ha
      exact mem_map.mpr ⟨q z,mem_univ _,(eq z).symm⟩
  refine ⟨D,inv,by simp [D],?_⟩
  let r : Perm D := p.subtypePerm inv
  let u : Fin h → D := fun x => ⟨f x,mem_map.mpr ⟨_,mem_univ _,rfl⟩⟩
  let label := fun x => Quotient.mk (Perm.SameCycle.setoid r) (u x)
  have surj : Function.Surjective label := by
    rintro ⟨⟨y,hy⟩⟩
    obtain ⟨x,_,rfl⟩ := mem_map.mp hy
    exact ⟨x,rfl⟩
  have same (x y : Fin h) : q.SameCycle x y ↔ label x = label y := by
    have rel : Function.Semiconj u q r := fun a => Subtype.ext (eq a).symm
    constructor
    · intro he
      obtain ⟨k,hk⟩ := he.exists_nat_pow_eq
      apply Quotient.sound
      exact ⟨(k:ℤ),by rw [zpow_natCast,← show u ((q^k) x) = (r^k) (u x) from rel.iterate_right k x,hk]⟩
    · intro he
      have hr : r.SameCycle (u x) (u y) := Quotient.exact he
      obtain ⟨k,hk⟩ := hr.exists_nat_pow_eq
      refine ⟨(k:ℤ),?_⟩
      rw [zpow_natCast]
      exact f.injective (congrArg Subtype.val ((rel.iterate_right k x).trans hk))
  exact (Perm.numCycles_eq_card surj same).symm.le

def width (h m : ℕ) : Option (Fin d) → ℕ
  | none => h
  | some _ => 2*m

abbrev X (h d m : ℕ) := Σ j : Option (Fin d), Fin (width h m j)

abbrev G (h d m : ℕ) := (j : Option (Fin d)) → Perm (Fin (width h m j))

def action (h d m : ℕ) : G h d m →* Perm (X h d m) where
  toFun g := {
    toFun := fun x => ⟨x.1, g x.1 x.2⟩
    invFun := fun x => ⟨x.1,(g x.1).symm x.2⟩
    left_inv := by intro x; simp
    right_inv := by intro x; simp
  }
  map_one' := by apply Equiv.ext; intro x; simp
  map_mul' := by intro g k; apply Equiv.ext; intro x; simp

def combine : Samples d m × Perm (Fin h) ≃ G h d m :=
  (Equiv.prodComm _ _).trans (Equiv.piOptionEquivProd
    (β:=fun j : Option (Fin d) => Perm (Fin (width h m j)))).symm

def draw (f : X h d m ↪ Fin ℓ) (z : Samples d m) (ξ : Perm (Fin h)) :=
  viaEmbeddingHom f (action h d m (combine (z,ξ)))

theorem size (h d m : ℕ) : Fintype.card (X h d m) = h + d*(2*m) := by
  unfold X
  rw [Fintype.card_sigma]
  rw [Fintype.sum_option]
  calc
    _ = h + ∑ _i : Fin d, 2*m := congrArg₂ (·+·) (Fintype.card_fin h)
      (sum_congr rfl fun _ _ => Fintype.card_fin (2*m))
    _ = _ := by simp

theorem character (f : X h d m ↪ Fin ℓ) (bound : 256*(h+d*(2*m)) ≤ ℓ)
    {r : ℕ} (V : UnitaryRep (Perm (Fin ℓ)) (Fin r)) :
    (r:ℝ)^(255/256:ℝ) ≤ (unif (Samples d m)).ex fun z =>
      (unif (Perm (Fin h))).ex fun ξ => (V.character ((draw f z ξ)^2)).re := by
  have a := OrbitRestricted.lower
    (OrbitIndicator.blocks (width (d:=d) h m)) (action h d m) (by rwa [size]) f V
  rw [Fintype.card_fin, ← ex_unif_equiv combine, ex_unif_pair] at a
  exact a







def point (f : X h d m ↪ Fin ℓ) (i : Fin d) (x : Fin (2*m)) :=
  f ⟨some i,x⟩

theorem carried (f : X h d m ↪ Fin ℓ) (z : Samples d m) (ξ : Perm (Fin h))
    (i : Fin d) (x : Fin (2*m)) (k : ℕ) :
    (draw f z ξ ^ k) (point f i x) = point f i ((z i ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,ih]
    unfold draw point
    rw [viaEmbeddingHom_apply_image,pow_succ']
    rfl

theorem period (f : X h d m ↪ Fin ℓ) (z : Samples d m) (ξ : Perm (Fin h))
    (i : Fin d) (x : Fin (2*m)) :
    Function.minimalPeriod (draw f z ξ) (point f i x) = Function.minimalPeriod (z i) x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  change (draw f z ξ ^ k) (point f i x) = point f i x ↔ (z i ^ k) x = x
  rw [carried]
  exact (show Function.Injective (point f i) from
    fun _ _ he => eq_of_heq (Sigma.mk.inj (f.injective he)).2).eq_iff

theorem successful (f : X h d m ↪ Fin ℓ) (z : Samples d m) (ok : Good s z)
    (ξ : Perm (Fin h)) : Successful (draw f z ξ) m s := by
  constructor
  · intro j hj hjm
    obtain ⟨i,x,hx⟩ := ok.1 ⟨j-1,by omega⟩
    exact ⟨point f i x,(period f z ξ i x).trans (hx.trans (by simp [Nat.sub_add_cancel hj]))⟩
  let U := univ.filter fun j => OrbitCycle.Hit (2*m) (z j)
  obtain ⟨e⟩ : Nonempty (Fin s ↪ U) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact ok.2)
  choose x hx using fun i => (mem_filter.mp (e i).property).2
  refine ⟨fun i => point f (e i) (x i), fun i => (period _ _ _ _ _).trans (hx i), ?_⟩
  intro i j h
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  rw [carried] at hk
  exact e.injective (Subtype.ext (Option.some.inj (Sigma.mk.inj (f.injective hk)).1))

theorem fallback (f : X h d m ↪ Fin ℓ) (z : Samples d m) (ξ : Perm (Fin h))
    (fit : h + d*(2*m) + s*m ≤ ℓ) :
    ∃ a : Fin (s*m) ↪ Fin ℓ, ∀ i, draw f z ξ (a i) = a i := by
  obtain ⟨a⟩ : Nonempty (Fin (s*m) ↪ ((univ.map f)ᶜ : Finset (Fin ℓ))) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, card_compl,card_map,card_univ,size,Fintype.card_fin,Fintype.card_fin]
      omega)
  refine ⟨a.trans (.subtype _), fun i => viaEmbeddingHom_of_ne _ (fun x hx => ?_)⟩
  exact mem_compl.mp (a i).property (mem_map.mpr ⟨x,mem_univ _,hx⟩)



/-- A product of actual symmetric groups with the required trace estimate
and fallback. The hypotheses are solely integer inequalities. -/
theorem exists_draw (hm : 0 < m)
    (bound : 256*(h+d*(2*m)) ≤ ℓ) (fit : h+d*(2*m)+s*m ≤ ℓ)
    (total : ℓ = t + s*m) (hw : h = (b+s)*m)
    (pos : 0 < b+s) (large : (m+1)*(2*h) < 2^m) :
    ∃ a : Draw t ℓ h s m b, Character a ∧ a.bad ≤ loss d s m := by
  obtain ⟨f⟩ : Nonempty (X h d m ↪ Fin ℓ) :=
    Function.Embedding.nonempty_of_card_le (by rw [size,Fintype.card_fin]; omega)
  have fr (z : Samples d m) (ξ : Perm (Fin h)) : Free (draw f z ξ) ξ := by
    let e : Fin h ↪ Fin ℓ := ⟨fun a => f ⟨none,a⟩,fun _ _ eq =>
      eq_of_heq (Sigma.mk.inj (f.injective eq)).2⟩
    refine free e _ ξ fun a => ?_
    exact viaEmbeddingHom_apply_image f (action h d m (combine (z,ξ))) ⟨none,a⟩
  refine ⟨⟨Samples d m,unif _,draw f,Good s,fr,successful f,fun z ξ => fallback f z ξ fit,
    total,hw,pos,large⟩,?_,probability hm⟩
  exact fun V => character f bound V

end Six.OrbitDraw
