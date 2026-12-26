import Thirteen.Hub
import Thirteen.Cross
import Thirteen.Forest
import Thirteen.Pairs

/-! Choose one fourth conjugate for the two short path estimates and
both fixed point estimates. Retain the pair radius in the conclusion. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.XIII
open Classical Babai.Alt.Nest
variable {n : ℕ} {S B U : Finset (A n)} {g : A n} {r s q : ℝ}
    {F : Finset (Fin n)} {x y : Fin n} {E : Finset (Fin n × Fin n)} {μ : Babai.Law U}

private lemma data_gen (hr : 0 ≤ r) (hg : g ∈ ball B r) : g ∈ gen B := by
  have words (l : List (A n)) (hl : ∀ a ∈ l, a ∈ B ∨ a⁻¹ ∈ B) : l.prod ∈ gen B := by
    induction l with
    | nil => exact (gen B).one_mem
    | cons a l ih =>
      rw [List.prod_cons]
      refine (gen B).mul_mem ?_ (ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)))
      rcases hl a (by simp) with h|h
      · exact Subgroup.subset_closure h
      · exact (gen B).inv_mem_iff.mp (Subgroup.subset_closure h)
  obtain ⟨l,hl,_,rfl⟩ := (mem_ball_iff hr).mp hg
  exact words l hl

private lemma data_dense (t : Size n q) (hub : Hub B E x y q) :
    DenseSet (orb (gen B) x) q := by
  have sub : E ⊆ orb (gen B) (x,y) := by
    intro e he
    obtain ⟨u,hu,d⟩ := hub.2 e he
    exact mem_orb.mpr ⟨⟨u,data_gen (zero_le_one.trans (pathLength_one t.large)) hu⟩,d⟩
  have edge : DenseEdge (gen B) x y q := hub.1.trans_le (Nat.cast_le.mpr (card_le_card sub))
  exact edge.first t

private lemma data_double (t : Size n q) (p : PairReach B x q) : double (gen B) x := by
  intro a ha b hb ne c hc d hd cd
  obtain ⟨u,hu,h,c'⟩ := p a ha b hb ne c hc d hd cd
  have hp := zero_lt_one.trans_le (pathLength_one t.large)
  refine mem_orb.mpr ⟨⟨u,data_gen (by positivity : 0 ≤ 10^15*pathLength n) hu⟩,?_⟩
  change (u.val a,u.val b) = (c,d)
  rw [h,c']

private lemma wide_second_choice13 (t : Size n q)
    (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (ne : x ≠ y) (hub : Hub B E x y q) (dense : DenseSet (orb (gen B) x) q)
    (hf : q^411 ≤ (F.card:ℝ)) (lo : q^804 ≤ ((fixed g).card:ℝ))
    (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ v ∈ U, PairReach (insert (back v g) B) x q ∧
      q^214 ≤ ((intersect F (fixed g) v).card:ℝ) ∧
      q^802 ≤ ((orb (gen B) x ∩ fixed (back v g)).card:ℝ) := by
  have a := t.large.room (le_refl _)
  have b := t.large.start_low
  have u := t.exact_kernel law a (by omega)
  have c := crossing13 t (test_law law a) hi hub
  have l := near13 (g:=g) t (test_law law a) dense
  have bad := (μ.prob_or (fun v => ¬ShortCross B E (back v g))
    (fun v => ¬Near B (back v g) x)).trans (add_le_add c l)
  have d := u.enough t (subset_univ _) (subset_univ _) hf lo (by decide : 14 ≤ 214) (by decide)
  have k := u.enough t (subset_univ _) (subset_univ _) (dense.huge t)
    lo (by decide : 14 ≤ 802) (by decide)
  obtain ⟨v,hv,p,z,h⟩ := μ.avoid_three bad d k (by norm_num)
  obtain ⟨pc,pl⟩ := not_or.mp p
  refine ⟨v,hv,pairs13 t ne hub (not_not.mp pc) (not_not.mp pl),not_not.mp z,?_⟩
  rw [show orb (gen B) x ∩ fixed (back v g) = intersect (orb (gen B) x) (fixed g) v by
    ext;rw [mem_inter,back_fixed,mem_intersect]]
  exact not_not.mp h

theorem wide_data13 (t : Size n q) (hr : 0 ≤ r) (hs : 0 ≤ s) (level : Level S r (start n))
    (hg : g ∈ ball S s) (lo : q^804 ≤ ((fixed g).card:ℝ)) (hi : ((fixed g).card:ℝ) ≤ q^990) :
    ∃ B F h x, WideBase S (s+4*r) q B F h x ∧ PairReach B x q := by
  obtain ⟨B,hb,F,h,x,y,f,a,bh,c,ne,E,hub⟩ := wide_first_orbit13 t hr hs level hg lo hi
  obtain ⟨_,μ,law⟩ := level
  rw [← c] at lo hi
  have d := data_dense t hub
  obtain ⟨v,hv,p,m,i⟩ := wide_second_choice13 t law ne hub d a lo hi
  let A' := insert (back v h) B
  have sub : gen B ≤ gen A' := Subgroup.closure_mono (fun _ hx => mem_insert_of_mem hx)
  have more := orbit_mono sub x
  refine ⟨A',intersect F (fixed h) v,back v h,x,⟨?_,?_,m,d.mono more,
    data_double t p,mem_insert_self _ _,
    i.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter more (Subset.refl _)))),?_⟩,p⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|b
    · rw [show s+4*r = s+2*r+2*r by ring]
      exact back_length hr (by positivity) hv (hb bh)
    exact ball_mono (by linarith) (hb b)
  · intro z hz t ht
    rcases mem_insert.mp hz with rfl|b
    · exact mem_fixed.mp (back_fixed.mpr (mem_intersect.mp ht).2)
    exact f z b t (mem_intersect.mp ht).1
  rwa [back_card]

end Diameter250.XIII
