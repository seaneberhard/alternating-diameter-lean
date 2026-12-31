import OrderJoin.Room
import OrderJoin.Cycles

/-!
# Realising many prescribed divisors of the order

Use at most t(t+2) points, including two reserve points for each
length. Disjoint cycles and any parity corrections on the reserve
points cannot cancel one another.
-/
open Finset Equiv ShortNormal
open scoped Classical
noncomputable section
namespace TwoReadings
variable {Ω : Type*} [Fintype Ω] {i : Ω} {X : Finset (Perm Ω)}
local notation "N" => Fintype.card Ω
local notation "B" => (2*N^3+8)

def Inside (U : Finset Ω) (g : Perm Ω) := ∀ z, z ∉ U → g z=z

theorem put {V : Finset Ω} {k : ℕ} (size : V.card = k+2)
    (two : 2 ≤ k) (sub : V ⊆ part X i) :
    ∃ g, Inside V g ∧ Path (alphabet X) (k*(2*B)) g ∧ k ∣ orderOf g := by
  have h : ∃ l : List Ω, l.Nodup ∧ l.length=k+2 ∧ (∀ z, z ∈ l ↔ z ∈ V) :=
    ⟨V.toList,V.nodup_toList,by simpa using size,fun z => mem_toList⟩
  obtain ⟨_ | ⟨r, _ | ⟨s,l⟩⟩,nd,len,mem⟩ := h
  · simp at len
  · simp at len
  have equal : l.length=k := by simp only [List.length_cons] at len; omega
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have place (z) (hz : z ∈ r::s::l) : z ∈ part X i := sub ((mem z).mp hz)
  obtain ⟨g,off,p,d⟩ := oneCycle l nd.2.2 (by omega) (fun z hz => place z (by simp [hz]))
    (place r (by simp)) (place s (by simp)) nd.1.1 nd.1.2 nd.2.1
  rw [equal] at p d
  exact ⟨g,fun z hz => off z (fun ht => hz ((mem z).mp ht)),p,d⟩

structure Space (X : Finset (Perm Ω)) (t : ℕ) : Prop where
  enough : 7*N ≤ 10*(wide X).card
  small : 20*(t*(t+2)) < 7*N
  room : (2*(t+2))^3 ≤ N^2

theorem pack {t : ℕ} (sp : Space X t) (k : ℕ) (kt : k ≤ t) :
    ∃ (U : Finset Ω) (g : Perm Ω), U.card ≤ k*(t+2) ∧ Inside U g ∧
      Path (alphabet X) (k*(t*(2*B))) g ∧ (∀ j, 1 ≤ j → j ≤ k → j ∣ orderOf g) := by
  induction k with
  | zero =>
    refine ⟨∅,1,by simp,fun _ _ => rfl,by rw [zero_mul]; exact Path.zero,?_⟩
    intro j hj jk
    omega
  | succ k ih =>
    obtain ⟨U,g,paid,off,p,d⟩ := ih (by omega)
    by_cases two : 2 ≤ k+1
    · have low : 20*U.card < 7*N :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (paid.trans (Nat.mul_le_mul_right _ (by omega)))) sp.small
      obtain ⟨i,hi⟩ := fresh U (t+2) low sp.enough sp.room
      obtain ⟨V,free,size⟩ := le_card_iff_exists_subset_card.mp
        (show k+1+2 ≤ (part X i \ U).card from le_trans (by omega) hi)
      obtain ⟨v,f,q,e⟩ := put size two (free.trans sdiff_subset)
      have no : Perm.Disjoint g v := by
        intro z
        by_cases hz : z ∈ V
        · exact Or.inl (off z (mem_sdiff.mp (free hz)).2)
        exact Or.inr (f z hz)
      refine ⟨U ∪ V,g*v,?_,?_,?_,?_⟩
      · apply (card_union_le _ _).trans
        rw [size,Nat.succ_mul]
        omega
      · intro z hz
        rw [mem_union,not_or] at hz
        rw [Perm.mul_apply,f z hz.2,off z hz.1]
      · rw [Nat.succ_mul]
        exact p.append (q.mono (Nat.mul_le_mul_right _ kt))
      · intro j pos le
        rw [no.orderOf]
        rcases Nat.eq_or_lt_of_le le with rfl|lt
        · exact e.trans (Nat.dvd_lcm_right _ _)
        exact (d j pos (by omega)).trans (Nat.dvd_lcm_left _ _)
    · have eq : k=0 := by omega
      subst k
      refine ⟨∅,1,by simp,fun _ _ => rfl,Path.zero.mono (Nat.zero_le _),?_⟩
      intro j pos le
      have : j=1 := by omega
      rw [this]
      exact one_dvd _

#print axioms pack
end TwoReadings
end
