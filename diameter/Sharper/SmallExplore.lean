import SmallPins

/-! Expose one missing entry at a time. An edge to a new vertex uses two
prescriptions. An edge fixing the current vertex uses one prescription. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.SmallPins
open Classical Babai.Alt.Nest Babai.Alt.Paths

variable {n K l j : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {q : ℝ}
  {P : Exposed n} {C : Triple n → Prop} {i : Fin 3} {v y x : Fin n}
  {D : Finset (Fin n)} {g : A n}

def tripleSet (g : A n) (w : Triple n) : Finset (A n) :=
  univ.image fun i => back (w i) g

def reach (g : A n) (x : Fin n) (w : Triple n) : Finset (Fin n) :=
  orb (gen (tripleSet g w)) x

theorem next_mem {w : Triple n} (h : v ∈ reach g x w) (a : Turn g i v y w) :
    y ∈ reach g x w := by
  have b : back (w i) g ∈ gen (tripleSet g w) :=
    Subgroup.subset_closure (mem_image_of_mem (fun i => back (w i) g) (mem_univ i))
  exact (show (back (w i) g).val v = y from a) ▸ stays b h

theorem weight_nonneg (n d : ℕ) : 0 ≤ weight n d := by unfold weight; positivity

theorem weight_step (n d : ℕ) :
    weight n (d+1) = weight n d * (2/(n:ℝ)) := by
  rw [weight,weight,pow_succ,mul_assoc]

theorem weight_pair (t : Size n q) (d : ℕ) :
    (n:ℝ) * weight n (d+1+1) = weight n d * (4/(n:ℝ)) := by
  have np := t.large.pos
  rw [weight_step,weight_step]
  field_simp
  ring

theorem old_one (t : Size n q) (law : TestLaw μ Subtype.val (start n))
    (cap : D.card ≤ start n) (pin : Pinned P C) (sub : covered P D)
    (hv : v ∈ D) (free : v ∉ P i) (hy : y ∈ D) (ne : y ≠ v) :
    (μ.iid 3).prob (fun w => C w ∧ Turn g i v y w) ≤
      weight n (total P) * (4/(n:ℝ)) := by
  have c := sub.add_pin i hv
  by_cases old : y ∈ P i
  · have a : Pinned (add P i v) (fun w => C w ∧ Turn g i v y w) := by
      refine pin.insert_pin (fun w hw => hw.1) ?_
      intro w w' hw hw'
      apply g.val.injective
      rw [back_at.mp hw.2, back_at.mp hw'.2]
      exact pin _ _ hw.1 hw'.1 i y old
    apply (a.bound t law (fun j => (card_le_card (c j)).trans cap)).trans
    rw [total_add free,weight_step]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (weight_nonneg _ _)
  let F := fun (z : Fin n) (w : Triple n) =>
    (C w ∧ Turn g i v y w) ∧ (w i).val v = z
  have a (z : Fin n) : (μ.iid 3).prob (F z) ≤ weight n (total P+1+1) := by
    have b : Pinned (add (add P i v) i y) (F z) :=
      pin.edge (g:=g) (z:=z) (fun _ h => h.1.1) (fun _ h => h.2) (fun _ h => h.1.2)
    have h := b.bound t law (fun j => (card_le_card (c.add_pin i hy j)).trans cap)
    rwa [total_add (show y ∉ add P i v i by simp [ne,old]), total_add free] at h
  apply ((μ.iid 3).union_bound (P:=fun w => C w ∧ Turn g i v y w) univ F
    (fun w _ hw => ⟨_,mem_univ _,hw,rfl⟩) (fun z _ => a z)).trans
  rw [card_univ,Fintype.card_fin,weight_pair t]

def rate (K : ℕ) : ℝ := 4*K+6

def density (g : A n) := (fixed g).card / (n:ℝ)

def cost (g : A n) (K d j l : ℕ) :=
  weight n d * (density g)^(4-j) * rate K ^ l

theorem rho_bounds (t : Size n q) (lo : q^804 ≤ ((fixed g).card:ℝ)) :
    0 ≤ density g ∧ density g ≤ 1 ∧ 1/(n:ℝ) ≤ density g ^ 4 := by
  have np := t.large.pos
  have qp := t.pos
  refine ⟨by unfold density; positivity, ?_, ?_⟩
  · unfold density
    rw [div_le_iff₀ np,one_mul]
    exact_mod_cast (show (fixed g).card ≤ n by have := fixed_count g; omega)
  · unfold density
    rw [div_pow, le_div_iff₀ (by positivity)]
    have q1 : 1 ≤ q := by linarith only [t.big]
    have a : (n:ℝ)^3 ≤ (q^804)^4 := by
      rw [← t.total, ← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ q1 (by decide)
    apply le_trans _ (a.trans (pow_le_pow_left₀ (by positivity) lo 4))
    apply le_of_eq
    field_simp

theorem cost_nn (g : A n) (K d j l : ℕ) : 0 ≤ cost g K d j l := by
  unfold cost weight density rate
  positivity

theorem price (t : Size n q) (lo : q^804 ≤ ((fixed g).card:ℝ))
    (b : ℕ) (hb : b ≤ K) (hj : j < 4) (d l : ℕ) :
    (fixed g).card * cost g K (d+1) (j+1) l +
      ((b:ℝ) * (weight n d * (4/(n:ℝ))) +
        (n:ℝ)*n * cost g K (d+1+1) j l) ≤ cost g K d j (l+1) := by
  have np := t.large.pos
  obtain ⟨hn,h1,h4⟩ := rho_bounds t lo
  have s : (fixed g).card * cost g K (d+1) (j+1) l = 2 * cost g K d j l := by
    unfold cost
    rw [weight_step,show 4-j=4-(j+1)+1 by omega,pow_succ]
    unfold density
    ring
  have f : (n:ℝ)*n * cost g K (d+1+1) j l = 4 * cost g K d j l := by
    unfold cost
    rw [weight_step,weight_step]
    field_simp
    ring
  have e : (b:ℝ) * (weight n d * (4/(n:ℝ))) ≤ 4*K * cost g K d j l := by
    have low : 1/(n:ℝ) ≤ density g ^ (4-j) * rate K ^ l :=
      (h4.trans (pow_le_pow_of_le_one hn h1 (Nat.sub_le _ _))).trans
        (le_mul_of_one_le_right (pow_nonneg hn _) (one_le_pow₀ (by unfold rate; linarith only [Nat.cast_nonneg (α:=ℝ) K])))
    have h := mul_le_mul (Nat.cast_le.mpr hb) low (by positivity) (Nat.cast_nonneg K)
    unfold cost
    have m := mul_le_mul_of_nonneg_left h (weight_nonneg n d)
    simp only [div_eq_mul_inv] at m ⊢
    linarith only [m]
  have c : cost g K d j (l+1) = cost g K d j l * (4*K+6) := by
    unfold cost rate
    rw [pow_succ]
    ring
  linarith only [s,f,e,c]

end Diameter250.Faster.Independent.SmallPins
end
