import Improved.CoverTraps
import Improved.Amplify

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
