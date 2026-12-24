import Improved.Possibilities

/-!
# A weighted bound for the survival of an ordered pair
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


def vote (Z : ℝ) (F : Rows n) (x y : Fin n) (g : A n) :=
  1 + Z * bit (g.val y ∈ F (g.val x))

lemma vote_mean (h : Draw μ) (xy : x ≠ y) (hz : 0 < a)
    (d : ∀ u, ((F u).card:ℝ) ≤ n/a) :
    μ.mean (vote a F x y) ≤ 4 := by
  have c := h.twin xy (fun u v => bit (v ∈ F u)) (fun _ _ => bit_pos _)
  simp only [cardBits] at c
  have np := h.tall.pos
  have f := (sum_real_upper univ (f:=fun u => ((F u).card:ℝ)) fun u _ => d u)
  rw [card_univ,Fintype.card_fin] at f
  have e := c.trans (mul_le_mul_of_nonneg_left f (by positivity))
  unfold vote
  rw [μ.mean_add,μ.const,μ.scale]
  have j := mul_le_mul_of_nonneg_left e hz.le
  rw [show a*((1+4/(n:ℝ))/(n:ℝ)^2*(n*(n/a))) = 1+4/n by field_simp] at j
  have b : 4/(n:ℝ) ≤ 1 := by rw [div_le_iff₀ np];linarith only [h.tall.huge]
  linarith only [j,b]

def shortRows (S : Finset (A n)) (r : ℝ) (T : Finset (Fin n)) (a : ℝ) : Rows n :=
  fun x => if x ∈ limited S (10*r) T (n/a) then imagesAt S (10*r) T x else ∅

lemma short_cap (hp : 0 < a) (x : Fin n) :
    ((shortRows S r T a x).card:ℝ) ≤ n/a := by
  unfold shortRows
  split
  · exact in_limited.mp ‹_›
  simpa using (by positivity : (0:ℝ) ≤ n/a)

def collect (T : Finset (Fin n)) (v : Fin m → A n) :=
  univ.biUnion (fun i => pull (v i) T)

lemma collect_bound (T : Finset (Fin n)) (v : Fin m → A n) :
    ((collect T v).card:ℝ) ≤ m*(T.card:ℝ) := by
  have h : (collect T v).card ≤ m*T.card :=
    card_biUnion_le.trans (by simp)
  exact_mod_cast h

lemma listed {v : Fin m → A n} (hv : v ∈ pool (ball S r) m)
    (hr : 0 ≤ r) (h : y ∈ imagesAt S (8*r) (collect T v) x)
    (i : Fin m) (hit : (v i).val x ∈ limited S (10*r) T (n/a)) :
    (v i).val y ∈ shortRows S r T a ((v i).val x) := by
  obtain ⟨g,hg,rfl⟩ := in_images.mp h
  have sub : pull (v i) T ⊆ collect T v := subset_biUnion_of_mem (fun i => pull (v i) T) (mem_univ i)
  have e := (hg.mono le_rfl sub).turn hr (by positivity) (pool_mem.mp hv i)
    (show 8*r+2*r ≤ 10*r by linarith)
  simpa [shortRows,hit] using e.image ((v i).val x)

end Diameter250.Initial.Duo
