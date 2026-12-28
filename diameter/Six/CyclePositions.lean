import Six.CycleGreedy

/-!
# Labels for the joint score moment

Paper.tex, lines 145–165. Slot none encodes the two initial images of a
row. Each other slot encodes both ends of a shifted hit.
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleSample Six.CycleGreedy Six.CycleConcentration
namespace Six.CyclePositions

variable {n h j T N H : ℕ} {w : A n} {a b : Fin n}

def pick (p : Fin n × Fin n) (s : Bool) := if s then p.1 else p.2

def position (w : A n) (p : Fin n × Fin n) (t : Fin j → Fin T) :
    Option (Fin j) × Bool → Fin n
  | (none,s) => pick p s
  | (some k,s) => step w (t k) (pick p s)

def legal (w : A n) (p : Fin n × Fin n) (U Z : A n) (N : ℕ) (t : Fin j → Fin T) :=
  Function.Injective (position w p t) ∧
    ∀ k, (t k).val ∈ CycleRead.hits w.val N T U.val Z.val p.1 p.2

lemma rows (U Z : A n) (ha : T < period w a) (hb : T < period w b) (ne : a ≠ b)
    (bound : H + 4*j + 4 ≤ (CycleRead.hits w.val N T U.val Z.val a b).card) :
    ∃ F : (Fin j → Fin H) ↪ (Fin j → Fin T), ∀ x, legal w (a,b) U Z N (F x) := by
  classical
  let E := CycleRead.hits w.val N T U.val Z.val a b
  have sub (i) (hi : i ∈ E) : i < T := mem_range.mp (mem_filter.mp hi).1
  let f (i : Fin T) (s : Bool) := step w i (pick (a,b) s)
  have hp (s : Bool) : T < period w (pick (a,b) s) := by
    cases s
    · exact hb
    exact ha
  have hf (s : Bool) : Function.Injective (fun i => f i s) := by
    intro i l he
    exact Fin.ext (Nat.succ.inj ((period_inj ((show i.val+1 ≤ T from i.isLt).trans_lt (hp s))
      ((show l.val+1 ≤ T from l.isLt).trans_lt (hp s))).mp he))
  have hi : Function.Injective (pick (a,b)) := by
    intro s t e
    cases s <;> cases t <;> simp_all only [pick,Bool.false_eq_true,↓reduceIte,ne.symm]
  have hs (i : Fin T) : Function.Injective (f i) := (w^(i.val+1)).val.injective.comp hi
  let R : Finset (Fin n) := {a,b}
  have hR : R.card = 2 := by simp [R,ne]
  obtain ⟨F,hF⟩ := pack f hf hs (E.attachFin sub) R (H:=H) (j:=j)
    (by rw [card_attachFin,hR]; exact bound)
  have mid (s : Bool) : pick (a,b) s ∈ R := by cases s <;> simp [R,pick]
  refine ⟨F,?_⟩
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := hF x
  refine ⟨?_,fun k => (mem_attachFin sub).mp (h₁ k)⟩
  rintro ⟨_|i,s⟩ ⟨_|l,t⟩ e
  · exact Prod.ext rfl (hi e)
  · change pick (a,b) s = f (F x l) t at e
    exact (h₂ l t (e ▸ mid s)).elim
  · change f (F x i) s = pick (a,b) t at e
    exact (h₂ i s (e.symm ▸ mid t)).elim
  have e' : (i,s) = (l,t) := h₃ e
  cases e'
  rfl

lemma same (w : A n) (p : Fin n × Fin n) (t : Fin j → Fin T)
    (s : Option (Fin j) × Bool) :
    w.val.SameCycle (pick p s.2) (position w p t s) := by
  rcases s with ⟨_|i,s⟩
  · exact Perm.SameCycle.refl _ _
  exact ⟨((t i).val+1:ℕ),by rw [zpow_natCast]; rfl⟩

def locations (w : A n) (p : Fin h → Fin n × Fin n) (t : Fin h → Fin j → Fin T)
    (i : Fin h × Option (Fin j) × Bool) := position w (p i.1) (t i.1) i.2

lemma disjoint (p : Fin h → Fin n × Fin n) (t : Fin h → Fin j → Fin T)
    (sep : ∀ i l, i ≠ l → ∀ s r, ¬w.val.SameCycle (pick (p i) s) (pick (p l) r))
    (inj : ∀ i, Function.Injective (position w (p i) (t i))) :
    Function.Injective (locations w p t) := by
  rintro ⟨i,s⟩ ⟨l,r⟩ e
  by_cases ne : i = l
  · subst l; exact Prod.ext rfl (inj i e)
  change position _ _ _ _ = position _ _ _ _ at e
  have eq := same w (p i) (t i) s
  rw [e] at eq
  exact (sep i l ne s.2 r.2 (eq.trans (same w (p l) (t l) r).symm)).elim

end Six.CyclePositions
end
