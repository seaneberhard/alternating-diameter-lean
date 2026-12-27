import OrbitStep

/-! Choose the final conjugate with simultaneous control of the enlarged orbit. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.OrbitFinish
open Classical Babai.Alt.Nest Babai.Alt.Paths Diameter250.XIII

variable {n a b c d e j : ℕ} {q : ℝ} {B U : Finset (A n)} {μ : Babai.Law U}
    {F : Finset (Fin n)} {g : A n} {x y : Fin n} {E : Finset (Fin n × Fin n)}

private lemma generated {r : ℝ} (hr : 0 ≤ r) (hg : g ∈ ball B r) :
    g ∈ gen B := by
  obtain ⟨l,hl,_,rfl⟩ := (mem_ball_iff hr).mp hg
  apply (gen B).list_prod_mem
  intro v hv
  rcases hl v hv with h|h
  · exact Subgroup.subset_closure h
  exact (gen B).inv_mem_iff.mp (Subgroup.subset_closure h)

private lemma retrace {H : Subgroup (A n)} {z : Fin n}
    (hg : g ∈ H) (hz : g.val z ∈ orb H x) : z ∈ orb H x := by
  have h := stays (H.inv_mem hg) hz
  change g.val.symm (g.val z) ∈ orb H x at h
  rwa [Equiv.symm_apply_apply] at h

lemma big_inside (t : Size n q) (hub : Hub B E x y q) (cross : ShortCross B E g) :
    bigPart B ⊆ orb (gen (insert g B)) x := by
  intro z hz
  have many : 10^8 < (orb (gen B) z).card := (mem_filter.mp hz).2
  obtain ⟨w,hw,ne⟩ := Finset.exists_mem_ne (lt_trans (by decide : 1 < 10^8) many) z
  have bw : w ∈ bigPart B := mem_filter.mpr ⟨mem_univ _,by rw [orb_shift hw]; exact many⟩
  obtain ⟨u,hu,h⟩ := cross z hz w bw ne.symm
  obtain ⟨v,hv,eq⟩ := hub.2 _ h
  have sub : gen B ≤ gen (insert g B) :=
    Subgroup.closure_mono (fun _ ha => mem_insert_of_mem ha)
  have mg : g ∈ gen (insert g B) := Subgroup.subset_closure (mem_insert_self _ _)
  apply retrace (sub (generated (by norm_num : (0:ℝ) ≤ 10^9) hu))
  apply retrace mg
  have move : v.val x = g.val (u.val z) := congrArg Prod.fst eq
  rw [← move]
  exact stays (sub (generated (zero_le_one.trans (pathLength_one t.large)) hv)) (orb_self _ _)

lemma outside (t : Size n q) (hub : Hub B E x y q) (cross : ShortCross B E g) :
    (orb (gen (insert g B)) x)ᶜ ⊆ intersect (bigPart B)ᶜ (bigPart B)ᶜ g := by
  intro z hz
  have h := mem_compl.mp hz
  have sub := big_inside t hub cross
  have mg : g ∈ gen (insert g B) := Subgroup.subset_closure (mem_insert_self _ _)
  exact mem_intersect.mpr ⟨mem_compl.mpr (fun m => h (sub m)),
    mem_compl.mpr (fun m => h (retrace mg (sub m)))⟩

theorem finish (t : Size n q)
    (law : μ.Mixes (Tuples n (start n)) (precision n (start n)))
    (ne : x ≠ y) (hub : Hub B E x y q) (dense : DenseSet (orb (gen B) x) q)
    (hf : q^c ≤ (F.card:ℝ)) (lo : q^a ≤ ((fixed g).card:ℝ))
    (hi : ((fixed g).card:ℝ) * q^b ≤ (n:ℝ)) (hc : ((bigPart B)ᶜ.card:ℝ) * q^d ≤ (n:ℝ))
    (ha : 804 ≤ a) (hb : 10 ≤ b) (he : 14 ≤ e) (he' : e+1001 ≤ c+a)
    (hj : j+1 ≤ d+min d b) :
    ∃ v ∈ U, PairReach (insert (back v g) B) x q ∧
      q^e ≤ ((intersect F (fixed g) v).card:ℝ) ∧
      q^(a-2) ≤ ((orb (gen B) x ∩ fixed (back v g)).card:ℝ) ∧
      ((orb (gen (insert (back v g) B)) x)ᶜ.card:ℝ) * q^j ≤ (n:ℝ) := by
  have room := t.large.room (le_refl _)
  have start_bound := t.large.start_low
  have u := t.exact_kernel law room (by omega)
  have cap : ((fixed g).card:ℝ) ≤ q^990 := by
    apply le_of_mul_le_mul_right _ (pow_pos t.pos 10)
    rw [← pow_add,show (990:ℕ)+10=1000 by decide,t.total]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t.one hb) (Nat.cast_nonneg _)).trans hi
  have p := crossing13 t (test_law law room) cap hub
  have l := near13 (g:=g) t (test_law law room) dense
  have path := (μ.prob_or (fun v => ¬ShortCross B E (back v g))
    (fun v => ¬Near B (back v g) x)).trans (add_le_add p l)
  have reserve := u.enough t (subset_univ _) (subset_univ _) hf lo he he'
  have active := u.enough t (subset_univ _) (subset_univ _) (dense.huge t)
    lo (by omega : 14 ≤ a-2) (by omega)
  have loss := OrbitStep.loss_power t u hi hc hj
  have sizes := (μ.prob_or (fun v => ¬q^(a-2) ≤ ((intersect (orb (gen B) x) (fixed g) v).card:ℝ))
    (fun v => ¬ ((intersect (bigPart B)ᶜ (bigPart B)ᶜ (back v g)).card:ℝ) * q^j ≤ (n:ℝ))).trans
      (add_le_add active loss)
  obtain ⟨v,hv,good,f,s⟩ := μ.avoid_three path reserve sizes (by norm_num)
  obtain ⟨pc,pl⟩ := not_or.mp good
  obtain ⟨i,h⟩ := not_or.mp s
  have cross := not_not.mp pc
  refine ⟨v,hv,pairs13 t ne hub cross (not_not.mp pl),not_not.mp f,?_,?_⟩
  · rw [show orb (gen B) x ∩ fixed (back v g) = intersect (orb (gen B) x) (fixed g) v by
      ext; rw [mem_inter,back_fixed,mem_intersect]]
    exact not_not.mp i
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (outside t hub cross)))
    (pow_nonneg t.pos.le j)).trans (not_not.mp h)


end Diameter250.Faster.Independent.OrbitFinish
