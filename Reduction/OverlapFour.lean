import Reduction.OverlapPins
import Reduction.OverlapMerge

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q h k d : ℕ} {T : Type} {D : Finset T} {B C : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U L R τ β : ℝ} {u : Tuples n q → ℝ}

variable {F : Finset (Fin n)} {s w ε : ℝ}

private lemma lower_one (r : Forecast B F s (B.card:ℝ) w)
    (P : Tuples n p) (hn : 1 ≤ n) (lf : 4*p ≤ F.card)
    (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2) (v : A n) :
    (1/4:ℝ)*((F.card:ℝ)/(4*n))^p ≤
      μ.mean (fun V => (Law.uniform r.ready).prob (r.ok V P v)) := by
  let law := Law.uniform r.ready
  let t (d : r.Aux) := μ.prob (pin (v⁻¹ • P) (r.good d))
  let a := (1/2:ℝ)*((F.card:ℝ)/(4*n))^p
  have lower (d : r.Aux) (_ : d ∈ r.pool) (hd : F.card ≤ 2*(r.good d).card) : a ≤ t d := by
    have g := pin_lower hn (v⁻¹ • P) (r.good d) (by omega) hm he
    refine le_trans ?_ g
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    have eq : (F.card:ℝ) ≤ 2*(r.good d).card := by exact_mod_cast hd
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right eq (Nat.cast_nonneg (α:=ℝ) n)])
  have avg := law.markov (f:=t) (fun _ _ => μ.prob_nonneg _) lower
  refine le_trans ?_
    ((mul_le_mul_of_nonneg_left r.often (by positivity)).trans (avg.trans_eq ?_))
  · unfold a; exact le_of_eq (by ring)
  exact law.swap μ (fun d V => bit (pin (v⁻¹ • P) (r.good d) V))


def Pack (B : Finset (A n)) (f m p : ℕ) (s w : ℝ) : Prop :=
  ∀ P : Tuples n p, Nonempty (Batch B P
    ((1/4:ℝ)^m*((f:ℝ)/(4*n))^p) (2^m*chargePins n f p)
    (2^m*(chargePins n f p)^2) (s^m) (w^p))

private theorem combine {m f i j : ℕ} (hb : B.Nonempty)
    (a : Pack B f m i s w) (b : Pack B f m j s w) :
    Pack B f (m+m) (i+j) s w := by
  intro P
  obtain ⟨a'⟩ := a (cut i j P).1
  obtain ⟨b'⟩ := b (cut i j P).2
  have H := merge (P:=P) hb a' b'
  simp only [pow_add,chargePins,mul_pow] at H ⊢
  refine ⟨?_⟩
  convert H using 1 <;> ring

private theorem combine_all {m f l : ℕ} (hb : B.Nonempty)
    (a : ∀ i ≤ l, Pack B f m i s w) (p : ℕ) (hp : p ≤ 2*l) :
    Pack B f (m+m) p s w := by
  have use := combine hb (a (p/2) (by omega)) (a (p-p/2) (by omega))
  rwa [show p/2+(p-p/2)=p by omega] at use

theorem four (hk : k+2 ≤ n) (large : 2*k ≤ n) (hb : B.Nonempty)
    (hk1 : 1 ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (lf : 4*k ≤ F.card)
    (r : Forecast B F s (B.card:ℝ) w) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (len : p ≤ 4*(k/2)) : Pack B F.card 4 p s w := by
  have first (i : ℕ) (hi : i ≤ k/2) : Pack B F.card 1 i s w := by
    intro Q
    simp only [pow_one]
    refine ⟨⟨_,_,μ,fun V v => pin Q (movedSet V F) v,r.Aux,r.Symbol,r.pool,r.ready,
      (fun V => r.ok V Q),r.code,?_,?_,pin_twice hk large (by omega) hm F hf Q,
      ?_,fun _ hV => r.reports Q hV,?_⟩⟩
    · exact lower_one r Q (by omega) (by omega) (marginal hm hk (show i ≤ k by omega)) (half_precision hk hk1)
    · intro v
      have eq : (fun V => pin Q (movedSet V F) v) = pin (v⁻¹ • Q) F :=
        funext fun V => propext (moved_pin V v F Q)
      rw [eq]
      exact pin_upper (by omega) (by omega) _ _ (marginal hm hk (by omega))
        (by linarith [half_precision hk hk1])
    · intro V _ v d hd ok
      exact (moved_pin V v F Q).mpr fun j => r.sub d hd (ok j)
    · unfold chargePins
      exact ⟨by positivity,by positivity,by positivity,hs,by positivity⟩
  exact combine_all hb (combine_all hb first) p (by omega)

end Babai.Alt.Overlap
end
