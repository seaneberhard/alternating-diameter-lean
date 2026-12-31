import Families.Numbers

/-!
# Merging two whole families of witnesses

Each cost includes twice the price of a single move. The height
update therefore only multiplies by four. Keeping the identity
as a possible output is harmless because a whole family survives.
-/
open Real Finset Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n m q : ℕ} {H K J : Subgroup (A n)} {X : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v : A n} {d : Gauge (A n)} {B R L : ℝ}
local notation "O" => Ten.LocalBreak.orbit

variable {D E : Set (Fin n)} {t : ℝ}

def Good (J : Subgroup (A n)) (d : Gauge (A n)) (t L : ℝ)
    (D : Set (Fin n)) (U : Finset (A n)) :=
  num n 2.5 < (U.card:ℝ) ∧ ∀ a ∈ U, a ∈ J ∧ fixes a D ∧ d.dist a + 2*t ≤ L

def Done (J : Subgroup (A n)) (d : Gauge (A n)) (t L : ℝ) (D : Set (Fin n)) :=
  ∃ U, Good J d t L D U

theorem Good.cheap (a : Good J d t L D U) (sub : J ≤ H) (pt : 0 ≤ t) (cap : L ≤ R) :
    Cheap H d R U :=
  ⟨fun _ h => sub (a.2 _ h).1,fun _ h => by linarith only [(a.2 _ h).2.2,pt,cap]⟩

theorem merge_cost (pt : 0 ≤ t) (x : d.dist a + 2*t ≤ L) (y : d.dist b + 2*t ≤ L)
    (z : d.dist u ≤ t) : d.dist (shift (diff a b) u) + 2*t ≤ L*4 := by
  have j := d.triangle (b*a)⁻¹ (a*b)
  rw [d.rev] at j
  have k := d.triangle u⁻¹ (diff a b)
  rw [d.rev] at k
  have h := d.triangle (u⁻¹*diff a b) u
  unfold shift
  unfold diff at k h ⊢
  linarith only [x,y,z,pt,h,j,k,d.triangle a b,d.triangle b a]

theorem merge (s : Threshold n) (safe : Safe d (4*R)) (h : Exclusion H d (4*R))
    (pt : 0 ≤ t) (top : t ≤ R) (cap : L ≤ R) (sub : J ≤ H)
    (supply : num n 3.998 ≤ (W.card:ℝ)) (base : Cheap J d t W)
    (left : stable J D) (right : stable J E)
    (x : Done J d t L D) (y : Done J d t L E) : Done J d t (L*4) (D ∪ E) := by
  obtain ⟨U,u⟩ := x
  obtain ⟨V,v⟩ := y
  have w : Cheap H d R W := ⟨fun _ e => sub (base.1 _ e),fun _ e => (base.2 _ e).trans top⟩
  refine ⟨collect U V W,many s safe h (pt.trans top) (u.cheap sub pt cap) (v.cheap sub pt cap)
    w u.1 v.1 supply,?_⟩
  intro z hz
  obtain ⟨c,hc,g,hg,rfl⟩ := mem_pairs.mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_pairs.mp hc
  obtain ⟨ma,fa,ca⟩ := u.2 _ ha
  obtain ⟨mb,fb,cb⟩ := v.2 _ hb
  have mc : diff a b ∈ J := J.mul_mem (J.inv_mem (J.mul_mem mb ma)) (J.mul_mem ma mb)
  have mg := base.1 _ hg
  refine ⟨J.mul_mem (J.mul_mem (J.inv_mem mg) mc) mg,?_,merge_cost pt ca cb (base.2 _ hg)⟩
  have f := (left.union right).shift (J.inv_mem mg) (kill_union left right ma mb fa fb)
  simpa only [signal,inv_inv,shift] using f

#print axioms merge
end Families
end
