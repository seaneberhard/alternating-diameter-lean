import Improved.HitSample
import Improved.SmallLists

/-!
# Bounding the probability of a surviving alternative
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


lemma vote_pos (ha : 0 ≤ a) (F : Rows n) (x y : Fin n) (σ : A n) :
    1 ≤ vote a F x y σ :=
  le_add_of_nonneg_right (mul_nonneg ha (bit_pos _))

lemma survive {μ : Babai.Law (ball S r)} (h : Draw μ) (hm : 0 ≤ r) (ha1 : 1 ≤ a) (xy : x ≠ y)
    (T : Finset (Fin n)) (j m : ℕ) :
    a^j * (μ.iid m).prob (fun v => j ≤ hits (limited S (10*r) T (n/a)) x v ∧
      y ∈ imagesAt S (8*r) (collect T v) x) ≤ (4:ℝ)^m := by
  have ha := zero_lt_one.trans_le ha1
  let f := vote a (shortRows S r T a) x y
  have l : ∀ g, 1 ≤ f g := vote_pos ha.le _ _ _
  have p : 0 ≤ μ.mean f := μ.lower _ _ fun g _ => zero_le_one.trans (l g)
  have c : μ.mean f ≤ 4 := vote_mean h xy ha (short_cap ha)
  have lim := pow_le_pow_left₀ p c m
  have d : (μ.iid m).mean (fun v => ∏ i, f (v i)) ≤ (4:ℝ)^m := by
    rw [μ.iid_product (fun _ g => f g),prod_const,card_univ,Fintype.card_fin]
    exact lim
  apply le_trans _ d
  apply (μ.iid m).markov (fun _ _ =>
    prod_nonneg fun _ _ => zero_le_one.trans (l _))
  intro v hv e
  apply (pow_le_pow_right₀ ha1 e.1).trans
  rw [hit_product]
  refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · split <;> positivity
  split
  · rename_i hi
    unfold f vote
    rw [bit_yes (listed hv hm e.2 i hi)]
    linarith
  exact l _

end Diameter250.Initial.Duo
