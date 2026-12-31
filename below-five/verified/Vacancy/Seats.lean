import Vacancy.Circuit
import Vacancy.Degrees

/-!
# Reading the vacancy words in the induced action
-/
open Finset Equiv TwoReadings JoinActions Ten.Law
open scoped Classical
noncomputable section
namespace Vacancy
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P A Q : Finset Ω} {R : ℝ} {x : ℕ → Ω} {j i k : ℕ} {E : Ω → Ω → Prop}

structure Seats (x : ℕ → Ω) (j : ℕ) (Q : Finset Ω) (z : ℕ → Q) : Prop where
  cycle : Circuit z j
  label : ∀ p, 1 ≤ p → p ≤ j → (z p).val=x p

theorem seats (l : Line A E x j) (pos : 1 ≤ j) :
    ∃ Q ⊆ A, Q.card=j ∧ ∃ z : ℕ → Q, Seats x j Q z := by
  let Q := (Icc 1 j).image x
  have sub : Q ⊆ A := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact l.hit _ (mem_Icc.mp hp).2
  have size : Q.card=j := by
    have inj : Set.InjOn x (↑(Icc 1 j)) := by
      intro a ha b hb
      exact l.inj _ (mem_Icc.mp ha).2 _ (mem_Icc.mp hb).2
    unfold Q
    rw [card_image_of_injOn inj,Nat.card_Icc]
    omega
  have mem (p) (lo : 1 ≤ p) (hi : p ≤ j) : x p ∈ Q :=
    mem_image_of_mem x (mem_Icc.mpr ⟨lo,hi⟩)
  let z (p) : Q := if h : x p ∈ Q then ⟨x p,h⟩ else ⟨x 1,mem 1 le_rfl pos⟩
  have label (p) (lo : 1 ≤ p) (hi : p ≤ j) : (z p).val=x p := by
    simp [z,mem p lo hi]
  refine ⟨Q,sub,size,z,⟨?_,?_⟩,label⟩
  · intro a ha le b hb hi eq
    apply l.inj _ le _ hi
    rw [← label a ha le,← label b hb hi,eq]
  · intro t
    obtain ⟨a,ha,e⟩ := mem_image.mp t.property
    obtain ⟨lo,hi⟩ := mem_Icc.mp ha
    exact ⟨a,lo,hi,Subtype.ext ((label a lo hi).trans e)⟩

variable {z : ℕ → Q}

theorem on_seats (q : Seats x j Q z) (l : 1 ≤ i) (h : i ≤ j) {g : G}
    (t : Turn f x j i g) (cost : d.dist g ≤ R) (pin : Fixes f g P) :
    ∃ a ∈ letters f d P Q R, Runs z j i a := by
  have stays (y : Q) : f g y ∈ Q := by
    obtain ⟨a,lo,hi,rfl⟩ := q.cycle.all y
    rw [q.label _ lo hi]
    rcases lt_trichotomy a i with p|rfl|p
    · rw [t.1 a lo p,← q.label (a+1) (by omega) (by omega)]
      exact (z _).property
    · rw [t.2.1,← q.label 1 le_rfl (by omega)]
      exact (z _).property
    rw [t.2.2 a p hi,← q.label _ lo hi]
    exact (z _).property
  let u (y : Q) : Q := ⟨f g y,stays y⟩
  have inj : Function.Injective u := fun _ _ e =>
    Subtype.ext ((f g).injective (congrArg (fun t : Q => t.val) e))
  let a := Equiv.ofBijective u ⟨inj,Finite.surjective_of_injective inj⟩
  have act (p) (lo : 1 ≤ p) (hi : p ≤ j) : (a (z p)).val = f g (x p) := by
    change f g (z p).val = _
    rw [q.label _ lo hi]
  refine ⟨a,letter_iff.mpr ⟨g,cost,pin,fun _ => rfl⟩,?_,?_,?_⟩
  · intro p lo hi
    apply Subtype.ext
    rw [act p lo (by omega),q.label (p+1) (by omega) (by omega),t.1 p lo hi]
  · apply Subtype.ext
    rw [act i l h,q.label 1 le_rfl (by omega),t.2.1]
  · intro p lo hi
    apply Subtype.ext
    rw [act p (by omega) hi,q.label p (by omega) hi,t.2.2 p lo hi]

theorem small_turn (hr : 0 ≤ R) (l : Line A (edge f d P A R) x j) (q : Seats x j Q z)
    (lo : 1 ≤ i) (hi : i ≤ j) (chord : edge f d P A R (x i) (x 0)) :
    ∃ a ∈ letters f d P Q (A.card*R), Runs z j i a := by
  obtain ⟨g,c,p,t⟩ := close l lo hi chord
  have le : (i:ℝ)+1 ≤ A.card := by exact_mod_cast (show i+1 ≤ A.card from hi.trans_lt l.length)
  exact on_seats q lo hi t (c.trans (mul_le_mul_of_nonneg_right le hr)) p

theorem dense (hr : 0 ≤ R) (many : 2*(k+2)*A.card < pairs (edge f d P A R) A) :
    ∃ Z ⊆ A, Z.card=k ∧ Full f d ((k*bill A.card:ℕ)*(A.card*R)) P Z := by
  obtain ⟨x,i,j,l,a,b,room,c,d'⟩ := choose_path (fun _ _ => reverse _ _)
    (fun _ h => h.1 rfl) many
  obtain ⟨Q,sub,size,z,s⟩ := seats l (by omega)
  obtain ⟨u,hu,p⟩ := small_turn hr l s (by omega) b.le c
  obtain ⟨v,hv,q⟩ := small_turn hr l s (by omega) le_rfl d'
  have large : k+2 ≤ Q.card := by omega
  obtain ⟨Z,t,eq,ok⟩ := realise (by positivity) large (joined s.cycle a b p q hu hv)
  refine ⟨Z,t.trans sub,eq,?_⟩
  intro σ
  obtain ⟨g,cost,fix,act⟩ := ok σ
  refine ⟨g,cost.trans ?_,fix,act⟩
  have sm := card_le_card sub
  unfold bill
  gcongr

#print axioms dense
end Vacancy
end
