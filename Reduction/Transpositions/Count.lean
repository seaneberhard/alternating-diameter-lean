import Reduction.Transpositions.Seed

/-!
# Additive volume shortfall, with no lower logarithmic threshold on the level
-/

open Real Finset Vtlean.NonVN
open scoped Classical
noncomputable section
namespace Babai.Alt.Seed
open Boot

variable {n k d t i j u m K : ℕ} {S : Finset (A n)} {P Q : Finset (Fin n)}
  {r s R ε a b c : ℝ} {x y z w : Fin n} {B : Finset (A n)}
  {μ : Law B} {g v : A n} {F T U O D : Finset (Fin n)}
  {Y Z : Finset (A n)} {p q : ℕ}

structure Shortfall (S : Finset (A n)) (r : ℝ) (k : ℕ) (E : ℝ) : Prop extends Large n where
  min : 200 ≤ k
  top : k ≤ start n
  rad : 1 ≤ r
  law : Level S r k
  lowvol : volume S (8*r) < k*Real.log (n:ℝ)+E
  ks : (k:ℝ) ≤ E
  ls : Real.log (n:ℝ) ≤ E

variable {E : ℝ}
namespace Shortfall
variable (e : Shortfall S r k E)
include e

lemma parent : Stage n (max k (first n)) :=
  ⟨e.toLarge,le_max_right _ _,max_le e.top (first_stage e.toLarge).top⟩

lemma wide : 1000000*k ≤ n :=
  (Nat.mul_le_mul_left 1000000 (le_max_left k _)).trans e.parent.wide

lemma rpos : 0 < r := zero_lt_one.trans_le e.rad

lemma log_card : k*log (n:ℝ)-k ≤ volume S r := by
  have a := e.min
  have b := e.wide
  exact (log_desc (by omega : 0 < k) (by omega : 2*k ≤ n)).trans
    (Real.log_le_log (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega)))
      (Nat.cast_le.mpr e.law.card))

lemma c_rank (g : A n) (hc : T.card = k) :
    log ((commuters S (6*r) g).card:ℝ) ≤ log (rank T (commuters S (6*r) g):ℝ) + 2*E := by
  have a := e.min
  have b := e.wide
  have h := log_product (Finset.card_pos.mpr (commuters_ne _ _ _))
    (Nat.descFactorial_pos.mpr (by omega)) (cent_rank e.rpos.le e.law (by omega) hc g)
  have h' := e.lowvol
  unfold volume at h'
  linarith only [h,h',e.ks,log_desc (by omega : 0 < k) (by omega : 2*k ≤ n)]

lemma log_fixed (hg : g ∈ ball S r) :
    k * log ((fixed g).card:ℝ) ≤ log ((commuters S (6*r) g).card:ℝ) + 3*E ∨
    (fixed g).card < 2*k := by
  rcases lt_or_ge (fixed g).card (2*k) with sm|big
  · exact .inr sm
  left
  have a := e.min
  have h := log_product (Finset.card_pos.mpr ⟨_,one_ball _ _⟩)
    (Nat.descFactorial_pos.mpr (by omega)) (cent_mul e.rpos.le hg (by omega) e.law)
  have h' := e.lowvol
  have h₀ := e.log_card
  unfold volume at h' h₀
  linarith only [h,h',h₀,e.ks,log_desc (by omega : 0 < k) big]

lemma upper (long : ∀ x ∈ D, q ≤ period g x) (many : n < 4*D.card)
    (lim : q ≤ 200) (pos : 0 < q) {a : ℕ} (cnt : a ≤ (fixed g).card) (le : a ≤ k)
    (fp : 0 < (fixed g).card) :
    log ((commuters S (6*r) g).card:ℝ) ≤
      a*log ((fixed g).card:ℝ) + ((k:ℝ)-a)/q * log (n:ℝ) + 3*E := by
  obtain ⟨U,sub,uc⟩ := exists_subset_card_eq cnt
  let i := (k-a)/q+1
  have wide : q*k < D.card := by
    have w := e.wide
    have c := Nat.mul_le_mul_right k lim
    omega
  have cap : k ≤ U.card+q*i := by
    unfold i
    rw [uc,Nat.mul_succ]
    have b := Nat.mod_add_div (k-a) q
    have u := Nat.mod_lt (k-a) pos
    omega
  let Y := commuters S (6*r) g
  have h (v) (hv : v ∈ Y) := (mem_commuters.mp hv).2
  obtain ⟨T,tc,tr⟩ := build_windows h long wide (uc.le.trans le) cap
  have f : rank U Y ≤ (fixed g).card^a := by
    rw [←uc]
    refine rank_bound ?_
    intro v hv x hx
    have c := congrArg (fun w : A n => w.val x) (h v hv)
    change v.val (g.val x) = g.val (v.val x) at c
    exact mem_fixed.mpr (c.symm.trans (congrArg v.val (mem_fixed.mp (sub hx))))
  have z := tr.trans (Nat.mul_le_mul_right _ f)
  have z' : log (rank T Y:ℝ) ≤ log (((fixed g).card:ℝ)^a * (n:ℝ)^i) :=
    Real.log_le_log (Nat.cast_pos.mpr (rank_pos _ (commuters_ne _ _ _))) (by exact_mod_cast z)
  have n₀ := e.toLarge.pos
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at z'
  have ce : (i:ℝ) ≤ ((k:ℝ)-a)/q+1 := by
    unfold i
    rw [Nat.cast_add,Nat.cast_one]
    gcongr
    rw [le_div_iff₀ (by positivity),←Nat.cast_sub le]
    exact_mod_cast Nat.div_mul_le_self (k-a) q
  linarith only [e.c_rank g tc,z',mul_le_mul_of_nonneg_right ce e.toLarge.plus.le,e.ls]

lemma log_common (ne : Y.Nonempty) (sub : Y ⊆ ball S (3*r))
    (eq : ∀ g ∈ Y, ∀ v ∈ Y, ∀ x ∈ T, g.val x = v.val x) (lo : 0 < T.card)
    (hi : T.card ≤ k) :
    log (Y.card:ℝ) + T.card * log (n:ℝ) - T.card ≤ volume S (8*r) := by
  have hr := e.rpos
  have wide := e.wide
  have u := common_mul hr.le (by positivity) e.law lo hi sub ne eq
  have w := u.trans (card_le_card (ball_mono (by linarith : r+3*r ≤ 8*r)))
  have h := log_product (Finset.card_pos.mpr ne) (Nat.descFactorial_pos.mpr (by omega))
    (show Y.card*n.descFactorial T.card ≤ (ball S (8*r)).card*1 by rwa [mul_one])
  rw [Nat.cast_one,log_one,add_zero] at h
  unfold volume
  linarith only [h,log_desc lo (by omega : 2*T.card ≤ n)]


lemma pairs (hg : g ∈ ball S r)
    (many : n < 4*(moved g).card) (pow : g^2 = 1) (block : 2*i ≤ k) (pos : 0 < i) :
    ∃ v : ℕ, (Boot.conjugates S r g).card ≤ v * (8*n)^i ∧
      log (v:ℝ) + 2*i * log (n:ℝ) - 2*i ≤ volume S (8*r) ∧ 0 < v := by
  let Z := Boot.conjugates S r g
  have nz : Z.Nonempty := (show (ball S r).Nonempty from ⟨_,one_ball _ _⟩).image _
  obtain ⟨T,t,V,hV,ne,eq,sz⟩ := select_records e.parent nz (fun _ => Boot.conjugate_many many)
    Nat.prime_two (fun _ => Boot.conjugate_pow pow) (by decide) (block.trans (le_max_left _ _))
  have h := log_common e ne (hV.trans (Boot.conjugate_sub e.rpos.le hg)) eq
    (by rw [t];omega) (t.le.trans block)
  rw [t,Nat.cast_mul,Nat.cast_ofNat] at h
  refine ⟨V.card,?_,h,Finset.card_pos.mpr ne⟩
  rw [show 2-1 = 1 by decide,pow_one] at sz
  exact sz

lemma pair_count (hg : g ∈ ball S r)
    (many : n < 4*(moved g).card) (pow : g^2 = 1) (block : 2*i ≤ k) (pos : 0 < i) :
    log ((Boot.conjugates S r g).card:ℝ)+i*log (n:ℝ) ≤ volume S (8*r)+5*k := by
  obtain ⟨v,sz,h,pos⟩ := e.pairs hg many pow block pos
  have nz : (Boot.conjugates S r g).Nonempty := (show (ball S r).Nonempty from ⟨_,one_ball _ _⟩).image _
  have w := log_product (Finset.card_pos.mpr nz) (by decide : 0 < 1)
    (show (Boot.conjugates S r g).card*1 ≤ v * (8*n)^i by rwa [mul_one])
  have b := e.toLarge.pos
  rw [Nat.cast_one,log_one,add_zero,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,log_pow,
    log_mul (by norm_num) (by positivity)] at w
  have u : log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    push_cast
    linarith only [log_two_le]
  have d : (i:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  linarith only [d,h,w,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) i)]

lemma lower (hg : g ∈ ball S r)
    (many : n < 4*(moved g).card) (pow : g^2 = 1) :
    (k:ℝ)/2 * log (n:ℝ) ≤ log ((commuters S (6*r) g).card:ℝ) + 8*E := by
  have big := e.min
  have h := e.pair_count hg many pow (Nat.mul_div_le k 2) (by omega)
  have c : volume S r ≤ log ((commuters S (6*r) g).card:ℝ) + log ((Boot.conjugates S r g).card:ℝ) :=
    log_multiply (Finset.card_pos.mpr ⟨_,one_ball _ _⟩) (conjugate_mul e.rpos.le g)
  have a : (k:ℝ)/2 ≤ ((k/2:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show k ≤ (k/2+1)*2 by omega)
  linarith only [h,c,e.log_card,e.lowvol,e.ks,e.ls,mul_le_mul_of_nonneg_right a e.toLarge.plus.le]

end Shortfall

end Babai.Alt.Seed
