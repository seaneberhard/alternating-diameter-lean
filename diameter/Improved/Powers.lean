import Improved.Recovery
import Improved.PriceLogs
import Improved.Window

/-!
# A short family of powers at exponent 3

Select the scale first, then use the trial adapted to that scale. All the powers charged
to the family have exponent at most n^3, including the preliminary power.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n k j t m q : ℕ} {w u : A n} {x : Fin n}

variable {S : Finset (A n)} {r : ℝ}
variable {B U : Finset (A n)} {μ : Babai.Law B} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

theorem compress {N : ℕ} (up : N ≤ n^3) (f : Palette w N m) (hB : ShortPowers S r w N)
    (hr : 0 ≤ r) (hsep : Tight S (14*r))
    (hh : 1000000*(heavy w 1000000 (lightCap n m t)).card ≤ n)
    (hs : n ≤ 100000000*(goodLetters w t).card)
    (h : Draw μ m t q) (hμ : B ⊆ ball S r) :
    Priced S w r := by
  obtain ⟨j,hj,hj',he⟩ := f.witness
  let U := commuters S (6*r) w
  let F := conjugates S r (w^j)
  have hU : U ⊆ ball S (6*r) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ d ∈ U, d*w = w*d := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (3*r) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [show 3*r = r+2*r by ring]
    exact conjugate_length hr hr (hB _ hj hj') hv
  have hf : ∀ u ∈ F, (fixed u).card = m := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact (fixed_conjugate v _).trans he
  have hmul := h.compact f hμ (hsep.mono (by linarith)) hr hU hc hF hf hh hs
  have pr : Prepared S r w N := ⟨h.trial.room,hr,hsep,f.balanced,up,hB⟩
  calc
    _ ≤ U.card * (U.card * (rootFactor n * F.card)) :=
      Nat.mul_le_mul_left U.card (pr.conjugates_bound hj hj')
    _ = rootFactor n * (U.card * (U.card * F.card)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hmul
    _ = _ := by ring

lemma masked {b : ℕ} (g : Reduced u b) (f : Palette (u^b) (n^3/b) m) (hn : Room n) (en : Cover.Enough n)
    (hr : 0 ≤ r) (hB : ShortPowers S r (u^b) (n^3/b)) (h : Level S r (start n))
    (sep : Tight S (14*r)) : Priced S (u^b) r := by
  obtain ⟨a,ha,ha',he⟩ := f.witness
  have mm := (sep.looser hn.one.le _ (ball_mono (by linarith : r ≤ 14*r) (hB a ha ha'))
    (f.nontriv a ha ha')).le
  rw [he] at mm
  obtain ⟨t,q,sc,hs,hh⟩ := choices g f hn en mm
  obtain ⟨μ,hm⟩ := draw h sc
  exact compress (Nat.div_le_self _ _) f hB hr sep hh hs hm (Subset.refl _)

lemma room_sq {b : ℕ} (g : Reduced u b) : n^2 ≤ n^3/b := by
  rw [Nat.le_div_iff_mul_le g.pos]
  exact (Nat.mul_le_mul_left _ g.top).trans_eq (pow_succ n 2).symm

theorem short_family (room : Room n) (hr : 0 ≤ r) (h : Level S r (start n)) :
    ∃ (u : A n) (b m : ℕ), Reduced u b ∧ Palette (u^b) (n^3/b) m ∧
        ShortPowers S ((n:ℝ)^3*r) (u^b) (n^3/b) := by
  have hn : 0 < n := by have := room.size;omega
  obtain ⟨M,hM,hm,ht⟩ := order_parameter (K:=3) hn
    (by push_cast; linarith only [room.long]) (by norm_num)
  have cap : n^3 < 2^M := lt_of_le_of_lt (Nat.pow_le_pow_right hn (by decide)) ht
  obtain ⟨u,hu,ho⟩ := h.high_order hM hm
  obtain ⟨b,g⟩ := balance room u
  have le (a : ℕ) (ha : a ≤ n^3/b) : b*a ≤ n^3 := by
    rw [mul_comm];exact (Nat.le_div_iff_mul_le g.pos).mp ha
  have init : n ≤ n^3/b := (le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0)).trans (room_sq g)
  obtain ⟨m,f⟩ := palette_exists g.balance init hn (fun a ha ha' he =>
    (cap.trans_le (ho (b*a) (Nat.mul_pos g.pos ha) (by rwa [pow_mul]))).not_ge (le a ha'))
  refine ⟨u,b,m,g,f,?_⟩
  intro a _ ha
  rw [← pow_mul]
  exact ball_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast le a ha) hr) (mem_ball_pow hr hu)

theorem narrow {R : ℝ} (room : Room n) (en : Cover.Enough n)
    (hr : 0 ≤ R) (h : Level S R (start n)) (_tight : Tight S ((n:ℝ)*R)) :
    ∃ w m, Screen S ((n:ℝ)^(2+1:ℕ)*R) 2 w m := by
  have hn : 0 < n := by have := room.size;omega
  have init : R ≤ (n:ℝ)^3*R := le_mul_of_one_le_left hr (one_le_pow₀ (Nat.one_le_cast.mpr hn))
  obtain ⟨u,b,m,g,f,pow⟩ := short_family room hr h
  let w := u^b
  have pay (r : ℝ) (hs : (n:ℝ)^3*R ≤ r) (sep : Tight S (14*r)) :
      Prepared S r w (n^3/b) ∧ Priced S w r :=
    ⟨⟨room,hr.trans (init.trans hs),sep,f.balanced,Nat.div_le_self _ _,pow.mono hs⟩,
      masked g f room en (hr.trans (init.trans hs)) (pow.mono hs) (h.radius (init.trans hs)) sep⟩
  have inc (r : ℝ) (hs : (n:ℝ)^3*R ≤ r) (sep : Tight S (36*r))
      {k : ℕ} (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) (lev : Level S r k) :
      volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r) := by
    have r0 := hr.trans (init.trans hs)
    obtain ⟨pr,hp⟩ := pay r hs (sep.mono (by linarith))
    obtain ⟨a,ha,ha',he⟩ := f.witness
    exact pr.increase hp ha ha' (by rw [he]; exact f.root_le) hk small lev
  refine ⟨w,m,?_,inc⟩
  intro r hs sep k hk small lev
  have r0 := hr.trans (init.trans hs)
  refine ⟨fun a ha ha' => pow.mono hs a ha (ha'.trans (room_sq g)),f.root_le,?_⟩
  intro t T d hd hd'
  obtain ⟨pr,hp⟩ := pay (2*r) (hs.trans (by linarith)) (sep.mono (by linarith))
  exact pr.images hp hd (hd'.trans f.enough) hk (inc r hs sep hk small lev) T
end Diameter250.Code

namespace Diameter250
open Filter

theorem powers_2 : ∀ᶠ n : ℕ in atTop, Powers n 2 := by
  filter_upwards [eventually_room,eventually_log (exp (10^8))] with n hn en
  intro S R hr lev
  exact Code.narrow hn en hr lev

end Diameter250
