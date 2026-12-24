import Improved.Saving

/-!
# The sparse test

The controlling quantity is the sum norm. The auxiliary experiment can
therefore expose the prefix exactly. It pays for at most n^p reports.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

variable {B C : Finset (A n)} {μ : Law B} {hB : B.Nonempty}
  {a b c H l s prob : ℝ} {event : A n → A n → Prop}

variable {M τ β ε : ℝ} {d : ℕ} {ν : Law C}

lemma abs_quadratic {v : A n}
    (a : QuadraticBound ν (shifted (fun y => |u y|) v) b) :
    QuadraticBound ν (shifted u v) b := by
  intro t
  have h := a (fun y => |t y|)
  have e : energy (fun y => |t y|) = energy t := by simp [energy]
  rw [e] at h
  refine le_trans ?_ h
  apply ν.mono
  intro x _
  rw [←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [pairing,shifted,abs_mul] using
    (abs_sum_le_sum_abs (fun y => shifted u v x y * t y) univ)

theorem sparse_bound (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p)
    (cap : d+q ≤ k) (pk : p ≤ k)
    (hm : μ.Mixes (Tuples n k) ε) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (F : Finset (Fin n)) (off : Avoids P u) (norm : energy u ≤ 1)
    (mass : ∑ y, |u y| ≤ M) (tail : ν.Tail (Tuples n q) τ β) (hb : 0 ≤ β) (ht : 0 ≤ τ) (hM : 0 < M) :
    ∃ r : A n → ℝ, (∀ v, 0 ≤ r v ∧ QuadraticBound ν (shifted u v) (r v)) ∧
      μ.mean (fun v => bit (pin P F v) * r v) ≤ spikeLoss n F.card p d M τ β := by
  let w := fun y => |u y|
  let e (v : A n) := ∑ z, ν.heavyRow τ (v⁻¹ • z)*w z^2
  refine ⟨fun v => 2*(M*(τ*M) + e v),fun v => ⟨?_,abs_quadratic (ν.retain_bound w ht hM.le
    (fun _ => abs_nonneg _) mass v)⟩,?_⟩
  · have r : 0 ≤ e v := sum_nonneg fun _ _ => mul_nonneg
      (sum_nonneg fun _ _ => ν.heavy_nn _ _ _) (sq_nonneg _)
    positivity
  have dis : Avoids P w := fun y hy => off y (fun h => hy (by simp [w,h]))
  have nw : energy w ≤ 1 := by simpa only [w,energy,sq_abs] using norm
  have cost := lost_average hk large le cap hm he he' F dis nw tail hb
  have prob := pin_upper (by omega) (by omega) P F (marginal hm hk pk) he'
  have alg (v : A n) :
      bit (pin P F v) * (2*(M*(τ*M)+e v)) =
        2*(bit (pin P F v)*(M*(τ*M)) + bit (pin P F v)*e v) := by ring
  rw [μ.congr (fun v _ => alg v),μ.scale,μ.mean_add,μ.times]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right prob (by positivity)) cost) (by norm_num)

def ticket (P : Tuples n p) (V : A n) : Finset (Fin n) := univ.image (V • P)

lemma ticket_size (P : Tuples n p) (V : A n) : (ticket P V).card = p := by
  rw [ticket,card_image_of_injective _ (V • P).injective,card_univ,Fintype.card_fin]

def singleProb (n p : ℕ) := (1/2:ℝ) * ((n:ℝ)^p)⁻¹

lemma exact_record (P : Tuples n p) (hm : μ.Mixes (Tuples n p) ε) (he : ε ≤ 1/2)
    (large : 2*p ≤ n) (hn : 1 ≤ n) (hh : 0 ≤ H)
    (bill : (n:ℝ)^p * H ≤ B.card * s) :
    Predicts μ P (fun V => pin P (ticket P V)) (singleProb n p) (2*chargePins n p p) s 1 H := by
  let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  let D : Finset Unit := {()}
  let ok (V v : A n) (_ : Unit) := V • P = v⁻¹ • P
  let rep (V : A n) (t : A n × Unit) := t.1⁻¹ • (V • P)
  refine ⟨Unit,Tuples n p,D,singleton_nonempty _,ok,rep,?_,?_,?_,?_⟩
  · intro v _
    have low := (abs_le.mp (mix_point hm P (v⁻¹ • P))).1
    rw [slots_card] at low
    have pos := slots_pos (show p ≤ n by omega)
    have m := inv_anti₀ pos (slots_le n p)
    have g : singleProb n p ≤ μ.prob (fun V => V • P = v⁻¹ • P) := by
      unfold singleProb
      linarith! only [low,m,mul_le_mul_of_nonneg_right he (inv_nonneg.mpr pos.le)]
    refine g.trans_eq (μ.congr ?_)
    intro V _
    symm
    exact (Law.uniform (singleton_nonempty ())).const _
  · intro V _
    have z := pin_upper hn large P (ticket P V) hm (by linarith)
    rw [ticket_size] at z;exact z
  · intro V _ v _ t _ ht
    unfold pin inside
    rw [←show V • P = v⁻¹ • P from ht]
    exact fun i => mem_image_of_mem _ (mem_univ _)
  intro V _
  refine ⟨fun z _ z' _ _ h => Prod.ext h (Subsingleton.elim _ _),?_,?_⟩
  · have sz : (((B ×ˢ D).image (rep V)).card:ℝ) ≤ (n:ℝ)^p := by
      have g := card_le_univ ((B ×ˢ D).image (rep V))
      exact ((Nat.cast_le.mpr g).trans_eq (slots_card _ _)).trans (slots_le _ _)
    rw [card_product,show D.card = 1 from card_singleton _,mul_one]
    exact (mul_le_mul_of_nonneg_right sz hh).trans bill
  intro y _ v
  have sub : (Report.keep (B ×ˢ D) (rep V) y (ok V v)).image (observing P v) ⊆ {y} := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x,t⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨d,e⟩ := mem_filter.mp h
    have z := (mem_filter.mp d).2
    rw [mem_singleton,Babai.observing,mul_inv_rev,mul_smul]
    exact (congrArg (fun u : Tuples n p => x⁻¹ • u) (show V • P = v⁻¹ • P from e).symm).trans z
  exact_mod_cast (card_le_card sub).trans_eq (card_singleton _)

end Diameter250.Split
