import Reduction.Lists

/-!
# Reuse the list estimate when counting the record

For a fixed power and two displayed outputs b,Q,T, one can read YD
as Q applied to T. Thus the training list D has at most J possible
values. Retaining D verbatim does not cost |F|^u choices.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Decoder
open Classical
variable {n u m q : ℕ} {F : Finset (Fin n)} {S : Finset (A n)}
  {r J θ η s H : ℝ} {g X V : A n}

abbrev Label (n u : ℕ) := ℕ × A n × Block n u

def labels (S : Finset (A n)) (r : ℝ) (u : ℕ) : Finset (Label n u) :=
  range (n^2) ×ˢ ball S (4*r) ×ˢ pool (univ : Finset (Fin n)) u

def trainingLists (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (j : Label n u) :=
  listImages S r (fun i => j.2.1.val (j.2.2 i)) F

def tickets (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (u : ℕ) :
    Finset (Ticket n u) :=
  (labels S r u).biUnion fun j =>
    (trainingLists S r F j).image fun D => ((D,j.1),j.2)

lemma actual_ticket (hr : 0 ≤ r) (powers : ShortPowers S r g (n^2))
    (hv : V ∈ ball S r) (hx : X ∈ ball S r) {v : Trial n u}
    (h : v ∈ draws (ball S r) F u) :
    make g (X⁻¹*V) v ∈ tickets S r F u := by
  let a := make g (X⁻¹*V) v
  let j : Label n u := (a.1.2,a.2)
  have mem := mem_product.mp (bundled hr powers hv hx h)
  have la : j ∈ labels S r u := mem_product.mpr ⟨(mem_product.mp mem.1).2,mem.2⟩
  refine mem_biUnion.mpr ⟨j,la,mem_image.mpr ⟨v.1.2,?_,rfl⟩⟩
  obtain ⟨hy,hd⟩ := mem_product.mp (mem_product.mp h).1
  refine mem_filter.mpr ⟨mem_reachable.mpr ⟨v.1.1⁻¹,(mem_ball_inv hy),?_⟩,pool_mem.mp hd⟩
  have eq : j.2.1 * ((X⁻¹*V)*(g^v.2)⁻¹) = v.1.1 := by
    change (v.1.1*g^v.2*(X⁻¹*V)⁻¹)*((X⁻¹*V)*(g^v.2)⁻¹) = v.1.1
    group
  funext i
  change v.1.1.val.symm ((j.2.1*((X⁻¹*V)*(g^v.2)⁻¹)).val (v.1.2 i)) = v.1.2 i
  rw [eq]
  exact v.1.1.val.symm_apply_apply _

lemma count_tickets (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J) :
    ((tickets S r F u).card:ℝ) ≤ (n:ℝ)^2 * (((ball S (4*r)).card:ℝ) * n^u) * J := by
  let b (j : Label n u) := (trainingLists S r F j).image fun D => ((D,j.1),j.2)
  have k (j : Label n u) : ((b j).card:ℝ) ≤ J :=
    (Nat.cast_le.mpr card_image_le).trans (hJ _)
  refine (Nat.cast_le.mpr (show (tickets S r F u).card ≤
    ∑ j ∈ labels S r u, (b j).card from card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  apply (sum_le_sum (s:=labels S r u) (fun j _ => k j)).trans
  simp only [labels,sum_const,card_product,card_range,pool_card,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  exact le_rfl

lemma price_tickets (hr : 0 ≤ r) (powers : ShortPowers S r g (n^2))
    (hv : V ∈ ball S r) (hp : 0 ≤ H)
    (hJ : ∀ D : Block n u, ((listImages S r D F).card:ℝ) ≤ J)
    (h : (((ball S (4*r)).card:ℝ) * (n:ℝ)^u * J)^m * H ≤
        (ball S r).card * (((ball S r).card:ℝ) * (F.card:ℝ)^u)^m * s) :
    ((((ball S r ×ˢ pool (draws (ball S r) F u) m).image (encode g V)).card:ℝ) * H ≤
      (ball S r ×ˢ pool (draws (ball S r) F u) m).card * s) := by
  have sub : (ball S r ×ˢ pool (draws (ball S r) F u) m).image (encode g V) ⊆
      pool (tickets S r F u) m := by
    intro z hz
    obtain ⟨⟨X,v⟩,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hv'⟩ := mem_product.mp ha
    exact pool_mem.mpr fun i => actual_ticket hr powers hv hx (pool_mem.mp hv' i)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hp).trans ?_
  simp only [pool_card,draws,card_product,card_range,Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (count_tickets hJ) m) hp).trans ?_
  have a := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n:ℝ)^2)^m)
  simp only [mul_pow] at a ⊢
  linarith only [a]

lemma log_tickets (hn : 1 ≤ n) (hf : 0 < (F.card:ℝ)) (hp : 0 < J)
    (h : (m:ℝ)*(volume S (4*r) - volume S r + log J + u*(log n - log F.card)) +
        40*(η*q)*log n ≤ θ*volume S r) :
    (((ball S (4*r)).card:ℝ) * (n:ℝ)^u * J)^m * exp ((1-θ)*volume S r) ≤
      (ball S r).card * (((ball S r).card:ℝ) * (F.card:ℝ)^u)^m * (n:ℝ)^(-40*(η*q)) := by
  have a : 0 < ((ball S (4*r)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  have b : 0 < ((ball S r).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  rw [← log_le_log_iff (by positivity) (by positivity)]
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) hp.ne',log_mul a.ne' (by positivity),log_pow,log_exp,
    log_mul (by positivity) (by positivity),log_mul b.ne' (by positivity),log_pow,
    log_mul b.ne' (by positivity),log_pow,log_rpow (by positivity)]
  unfold volume at *
  linarith only [h]

end Babai.Alt.Decoder
