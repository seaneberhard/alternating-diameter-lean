import Improved.HitBoth

/-!
# Expected size of a union of cells
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


def both (F : Rows n) (U V : Finset (Fin n)) (w : Labels n) :=
  cover (leftRows F w) U ∩ cover (rightRows F w) V

def reached (F : Rows n) (U V W : Finset (Fin n)) (w : Trial n) :=
  both F U V w.1 ∩ pull w.2 W

lemma reached_iff {w : Trial n} :
    z ∈ reached F U V W w ↔ ∃ x ∈ U, ∃ y ∈ V, z ∈ cell F W x y w := by
  simp only [reached,both,mem_inter,in_cover,cell,meetRows]
  constructor
  · rintro ⟨⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩,m⟩
    exact ⟨x,hx,y,hy,⟨ex,ey⟩,m⟩
  rintro ⟨x,hx,y,hy,⟨ex,ey⟩,m⟩
  exact ⟨⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩,m⟩

lemma relabelling (F : Rows n) (U V : Finset (Fin n)) (i j g : A n) :
    (both F U V ((i,j),g)).card =
      (front F (U.image g.val) i ∩ front F (V.image g.val) j).card := by
  unfold both leftRows rightRows
  rw [pull_cover g _ U,pull_cover g _ V,pull_inter,pull_size]
  rfl

lemma first_coverage (h : Draw μ) (f : Caps F a) (loops : Loopless F)
    (full : (1-1/100:ℝ)*n*a ≤ total F)
    (ap : 0 < a) (su : U.card*a/n ≤ (1:ℝ)/100) (sv : V.card*a/n ≤ (1:ℝ)/100) :
    U.card*a*(V.card*a)/(2*n) ≤
      (labels μ).mean (fun w => ((both F U V w).card:ℝ)) := by
  change _ ≤ (μ.independent μ).mean (fun t => μ.mean (fun g => ((both F U V (t,g)).card:ℝ)))
  rw [(μ.independent μ).swap μ (fun t g => ((both F U V (t,g)).card:ℝ))]
  apply μ.lower
  intro g _
  have c := double_cover (U:=U.image g.val) (V:=V.image g.val)
    h f loops full ap (by rwa [card_image_of_injective _ g.val.injective])
      (by rwa [card_image_of_injective _ g.val.injective])
  rw [card_image_of_injective _ g.val.injective,
    card_image_of_injective _ g.val.injective] at c
  exact c.trans_eq ((μ.independent μ).congr fun ⟨i,j⟩ _ =>
    congrArg (Nat.cast : ℕ → ℝ) (relabelling F U V i j g).symm)

lemma raw_coverage (h : Draw μ) (f : Caps F a) (loops : Loopless F)
    (full : (1-1/100:ℝ)*n*a ≤ total F)
    (ap : 0 < a) (su : U.card*a/n ≤ (1:ℝ)/100) (sv : V.card*a/n ≤ (1:ℝ)/100)
    (W : Finset (Fin n)) :
    (1/2)/(n:ℝ)*W.card*(U.card*a*(V.card*a)/(2*n)) ≤
      (trials μ).mean (fun w => ((reached F U V W w).card:ℝ)) := by
  have np := h.tall.pos
  have n2 : (2:ℝ) ≤ n := by linarith only [h.tall.huge]
  have b : 1/2 ≤ 1-1/(n:ℝ) := by
    linarith only [(div_le_iff₀ np).mpr (by linarith only [n2] : (1:ℝ) ≤ 1/2*n)]
  change _ ≤ (labels μ).mean (fun l => μ.mean (fun g =>
    ((both F U V l ∩ pull g W).card:ℝ)))
  refine le_trans (mul_le_mul_of_nonneg_left
    (first_coverage h f loops full ap su sv) (by positivity :
      0 ≤ (1/2)/(n:ℝ)*W.card)) ?_
  rw [←(labels μ).scale]
  apply (labels μ).mono
  intro w _
  apply le_trans _ (hit_first h (both F U V w) W).1
  gcongr

lemma cell_coverage {K : ℝ} (h : Draw μ) (f : Caps F a) (loops : Loopless F)
    (full : (1-1/100:ℝ)*n*a ≤ total F)
    (ap : 0 < a) (kp : 1 ≤ K) (sp : 0 < s) (eq : a*s=n)
    (su : 100*(U.card:ℝ) ≤ s) (sv : 100*(V.card:ℝ) ≤ s)
    (big : s^2 ≤ K*W.card) :
    (U.card:ℝ)*V.card/(4*K) ≤
      (trials μ).mean (fun w => ((reached F U V W w).card:ℝ)) := by
  have np := h.tall.pos
  have k0 : 0 < K := by linarith
  have cap (y : ℝ) (a' : 100*y ≤ s) : y*a/n ≤ 1/100 := by
    rw [div_le_iff₀ np,←eq]
    linarith only [mul_le_mul_of_nonneg_left a' ap.le]
  apply le_trans _ (raw_coverage h f loops full ap (cap _ su) (cap _ sv) W)
  refine le_trans (b:= (1/2)/(n:ℝ)*(s^2/K) * (U.card*a*(V.card*a)/(2*n))) ?_ ?_
  · rw [←eq]
    field_simp
    norm_num
  gcongr
  exact (div_le_iff₀ k0).mpr (by rwa [mul_comm])

end Diameter250.Initial.Duo
