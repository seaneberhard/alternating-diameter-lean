import Six.PromoMask
import Six.PromoFibre

/-! Recovering the auxiliary draw, paper.tex 1312–1316, 1950–1954 and 3076.
The two narrow lists use ranks in a selected set of fixed size. Ranks stand
for shifted-back letters, which are again uniform on this set. The wide
tests must be recovered before the ranks can be interpreted. -/

namespace Six.PromoRecovery
open PromoDecoder PromoFibre

variable {α β θ X ι : Type*} {t m w : ℕ}

/-- Shift, word, and input list of a test. -/
abbrev Test (X β θ : Type*) (m : ℕ) := θ × Equiv.Perm β × (Fin m → X)
abbrev Data (α β θ : Type*) (m : ℕ) := Test (Letter α β) β θ m

/-- A recorded word acts on a masked output by undoing the mask, shifting,
and applying the original test word. -/
def outputMap (M σ g : Equiv.Perm β) : Equiv.Perm β := M.symm.trans (σ.trans g)

theorem outputMap_apply (M σ g : Equiv.Perm β) (y : β) :
    outputMap M σ g (M y) = g (σ y) := by simp [outputMap]

theorem outputMap_injective (M σ : Equiv.Perm β) :
    Function.Injective (outputMap M σ) := by
  intro g g' he
  ext y
  simpa only [outputMap_apply, Equiv.apply_symm_apply] using
    congrArg (fun q : Equiv.Perm β => q (M (σ.symm y))) he

def encodeTest (e : α ↪ β) (σ : θ → Equiv.Perm β) (M : Equiv.Perm β)
    (f : X ↪ α) (z : Test X β θ m) : Data α β θ m :=
  (z.1, outputMap M (σ z.1) z.2.1, record f (M ∘ e) ∘ z.2.2)

theorem encodeTest_injective (e : α ↪ β) (σ : θ → Equiv.Perm β)
    (M : Equiv.Perm β) (f : X ↪ α) :
    Function.Injective (encodeTest (m := m) e σ M f) := by
  rintro ⟨s,g,x⟩ ⟨s',g',x'⟩ he
  simp only [encodeTest, Prod.mk.injEq] at he
  obtain ⟨hs,hq,hx⟩ := he
  subst s'
  have hg := outputMap_injective M (σ s) hq
  have hl : x = x' := by
    funext i
    exact f.injective (congrArg Prod.fst (congrFun hx i))
  rw [hg, hl]

/-- One test word suffices for all concatenated pairs, even from other tests. -/
theorem shared_word (e : α ↪ β) (σ : Equiv.Perm β) (τ : Equiv.Perm α)
    (hs : ∀ x, σ (e x) = e (τ x)) (M g : Equiv.Perm β) (f : X ↪ α)
    (x : X) :
    g (e (τ (record f (M ∘ e) x).1)) = outputMap M σ g (record f (M ∘ e) x).2 := by
  change g (e (τ (f x))) = outputMap M σ g (M (e (f x)))
  rw [outputMap_apply, hs]

abbrev Wide (α β θ : Type*) (t w : ℕ) := Fin t → Test α β θ w
abbrev Draw (α β θ X : Type*) (t w m : ℕ) :=
  Wide α β θ t w × Test X β θ m × Test X β θ m
abbrev Recorded (α β θ : Type*) (t w m : ℕ) :=
  (Fin t → Data α β θ w) × Data α β θ m × Data α β θ m

def encode (e : α ↪ β) (σ : θ → Equiv.Perm β) (M : Equiv.Perm β)
    (select : Wide α β θ t w → (X ↪ α)) (z : Draw α β θ X t w m) :
    Recorded α β θ t w m :=
  (fun i => encodeTest e σ M (Function.Embedding.refl α) (z.1 i),
   encodeTest e σ M (select z.1) z.2.1,
   encodeTest e σ M (select z.1) z.2.2)

/-- Different wide outcomes can give different selected sets. Equality of
the wide data fixes that set before the narrow data are compared. -/
theorem encode_injective (e : α ↪ β) (σ : θ → Equiv.Perm β) (M : Equiv.Perm β)
    (select : Wide α β θ t w → (X ↪ α)) :
    Function.Injective (encode (m := m) e σ M select) := by
  rintro ⟨v,x,y⟩ ⟨v',x',y'⟩ he
  simp only [encode, Prod.mk.injEq] at he
  have hv : v = v' := funext fun i =>
    encodeTest_injective e σ M (Function.Embedding.refl α) (congrFun he.1 i)
  subst v'
  exact Prod.ext rfl (Prod.ext (encodeTest_injective e σ M (select v) he.2.1)
    (encodeTest_injective e σ M (select v) he.2.2))

/-- The independence requirement of the reciprocal calculation is fulfilled
for each retained auxiliary set. -/
theorem recovers (e : α ↪ β) (σ : θ → Equiv.Perm β) (M : ι → Equiv.Perm β)
    (select : Wide α β θ t w → (X ↪ α)) (W : Finset ι) (G : Finset (Draw α β θ X t w m)) :
    Recovers W G (fun z => encode e σ (M z.1) select z.2) :=
  fun i _ => (encode_injective e σ (M i) select).injOn

end Six.PromoRecovery
