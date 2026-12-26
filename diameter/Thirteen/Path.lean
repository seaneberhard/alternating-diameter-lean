import Thirteen.Short

/-!
# Short paths to the large orbits

Count applications of c, allowing a move inside a B-orbit before each.
In a shortest such path the distance decreases at every step, so the
successive B-orbits are distinct.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.XIII
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ} {B : Finset (A n)} {c : A n} {x y z : Fin n}

/-- A directed path through distinct small orbits, avoiding earlier orbits F. -/
inductive BadPath (B : Finset (A n)) (c : A n) : ℕ → Finset (Fin n) → Fin n → Prop where
  | nil {F x} : x ∉ F → x ∉ bigPart B → BadPath B c 0 F x
  | cons {F x i m} : x ∉ F → x ∉ bigPart B → i ∈ orb (gen B) x →
      BadPath B c m (F ∪ orb (gen B) x) (c.val i) → BadPath B c (m+1) F x

private def ToBig (B : Finset (A n)) (c : A n) : ℕ → Fin n → Prop
  | 0, x => x ∈ bigPart B
  | d+1, x => ∃ i ∈ orb (gen B) x, ToBig B c d (c.val i)

private lemma toBig_shift {d : ℕ} (h : y ∈ orb (gen B) x) :
    ToBig B c d y ↔ ToBig B c d x := by
  cases d with
  | zero => simp only [ToBig, bigPart, mem_filter, mem_univ, orb_shift h]
  | succ d => simp only [ToBig, orb_shift h]

/-- In a finite orbit forward applications of c suffice. -/
private lemma toBig_exists (hz : z ∈ bigPart B) (hx : x ∈ orb (gen (insert c B)) z) :
    ∃ d, ToBig B c d x := by
  let D := univ.filter fun y => ∃ d, ToBig B c d y
  have mem (y : Fin n) : y ∈ D ↔ ∃ d, ToBig B c d y := by simp [D]
  have backStep (g : A n) (hg : g ∈ insert c B) (y : Fin n) (h : g.val y ∈ D) : y ∈ D := by
    obtain ⟨d,hd⟩ := (mem _).mp h
    apply (mem _).mpr
    rcases mem_insert.mp hg with rfl | hb
    · exact ⟨d+1,y,orb_self _ _,hd⟩
    have hi : g.val y ∈ orb (gen B) y :=
      mem_orb.mpr ⟨⟨g,Subgroup.subset_closure hb⟩,rfl⟩
    exact ⟨d,(toBig_shift (c:=c) (d:=d) hi).mp hd⟩
  have invStep (g : A n) (hg : g ∈ insert c B) (y : Fin n) (hy : y ∈ D) :
      g.val.symm y ∈ D := by
    apply backStep g hg
    rwa [Equiv.apply_symm_apply]
  have step (g : A n) (hg : g ∈ insert c B) (y : Fin n) (hy : y ∈ D) : g.val y ∈ D := by
    have e : D = D.image g.val := by
      refine eq_of_subset_of_card_le ?_ card_image_le
      intro a ha
      exact mem_image.mpr ⟨_,invStep g hg a ha,g.val.apply_symm_apply a⟩
    rw [e]
    exact mem_image_of_mem g.val hy
  have stable (g : A n) (hg : g ∈ gen (insert c B)) : g.val z ∈ D := by
    exact Subgroup.closure_induction_left (s:=↑(insert c B)) (p:=fun a _ => a.val z ∈ D)
      (show z ∈ D from (mem _).mpr ⟨0,hz⟩)
      (fun a ha b _ h => step a ha (b.val z) h)
      (fun a ha b _ h => invStep a ha (b.val z) h) hg
  obtain ⟨g,rfl⟩ := mem_orb.mp hx
  exact (mem _).mp (stable g.val g.property)

private lemma small_orbit_word (hx : x ∉ bigPart B) (hy : y ∈ orb (gen B) x) :
    ∃ u ∈ ball (insert c B) (10^8), u.val x = y := by
  have cap : (orb (gen B) x).card ≤ 10^8 :=
    le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨g,rfl⟩ := mem_orb.mp hy
  let m : ℕ := 10^8
  have hit : g • x ∈ reachable (mark B) x m := by
    by_contra miss
    have sub : reachable (mark B) x m ⊆ orb (gen B) x := by
      intro v hv
      obtain ⟨w,_,rfl⟩ := mem_reachable.mp hv
      exact in_orb w x
    exact (missing_grows (mark_top B) miss m le_rfl).not_ge ((card_le_card sub).trans cap)
  obtain ⟨w,hw,he⟩ := mem_reachable.mp hit
  have letters' : ∀ a ∈ mark B, (gen B).subtype a ∈ ball (insert c B) 1 :=
    fun _ h => subset_ball le_rfl (mem_insert_of_mem (mem_filter.mp h).2)
  have word := Vtlean.NonVN.transport (gen B).subtype zero_le_one (Nat.cast_nonneg m) letters' hw
  refine ⟨w.val,?_,he⟩
  simp only [one_mul,m,Nat.cast_pow,Nat.cast_ofNat] at word
  exact word

private lemma toBig_word {d : ℕ} (h : ToBig B c d x) :
    ∃ u ∈ ball (insert c B) ((d:ℝ)*10^9), u.val x ∈ bigPart B := by
  induction d generalizing x with
  | zero => exact ⟨1,one_ball _ _,h⟩
  | succ d ih =>
    by_cases hx : x ∈ bigPart B
    · exact ⟨1,one_ball _ _,hx⟩
    rw [ToBig] at h
    obtain ⟨i,hi,rest⟩ := h
    obtain ⟨w,hw,he⟩ := small_orbit_word (c:=c) hx hi
    obtain ⟨v,hv,hb⟩ := ih rest
    have hc : c ∈ ball (insert c B) 1 := subset_ball le_rfl (mem_insert_self _ _)
    refine ⟨v*(c*w),ball_mono ?_ (mem_ball_mul (by positivity) (by positivity) hv
      (mem_ball_mul zero_le_one (by positivity) hc hw)),?_⟩
    · rw [Nat.cast_succ]
      linarith
    · change v.val (c.val (w.val x)) ∈ bigPart B
      rwa [he]

private lemma shortest_prefix {d m : ℕ} {F : Finset (Fin n)}
    (h : ToBig B c d x) (least : ∀ j < d, ¬ToBig B c j x) (len : m < d)
    (old : ∀ y ∈ F, ∀ j ≤ d, ¬ToBig B c j y) : BadPath B c m F x := by
  induction m generalizing F x d with
  | zero =>
    exact .nil (fun hx => old x hx d le_rfl h) (least 0 len)
  | succ m ih =>
    cases d with
    | zero => omega
    | succ d =>
      have fresh : x ∉ F := fun hx => old x hx (d+1) le_rfl h
      have small : x ∉ bigPart B := least 0 (Nat.succ_pos _)
      rw [ToBig] at h
      obtain ⟨i,hi,rest⟩ := h
      refine .cons fresh small hi (ih rest ?_ (by omega) ?_)
      · intro j hj test
        exact least (j+1) (by omega) ⟨i,hi,test⟩
      · intro y hy j hj test
        rcases mem_union.mp hy with past | current
        · exact old y past j (by omega) test
        exact least j (by omega) ((toBig_shift (c:=c) (d:=j) current).mp test)

theorem badPath_of_not_near (hz : z ∈ bigPart B) (bad : ¬Near B c z) :
    ∃ x, BadPath B c 1000 ∅ x := by
  unfold Near at bad
  obtain ⟨x,hx⟩ := not_forall.mp bad
  obtain ⟨inOrb,far⟩ := Classical.not_imp.mp hx
  have ex := toBig_exists hz inOrb
  have hit := Nat.find_spec ex
  have len : 1000 < Nat.find ex := by
    by_contra! h
    obtain ⟨u,hu,e⟩ := toBig_word hit
    have r : (Nat.find ex : ℝ) ≤ 1000 := by exact_mod_cast h
    exact far ⟨u,ball_mono (by linarith only [r]) hu,e⟩
  exact ⟨x,shortest_prefix hit (fun _ h => Nat.find_min ex h) len
    (fun _ h => (notMem_empty _ h).elim)⟩

end Diameter250.XIII
