import Thirteen.Short

/-! Short ordered-pair transport from a dense set of endpoints. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.XIII
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ} {q : ℝ} {B : Finset (A n)} {E : Finset (Fin n × Fin n)}
    {x y a b : Fin n} {c : A n}

namespace PairPaths

private lemma generated {s : ℝ} {u : A n} (hs : 0 ≤ s) (hu : u ∈ ball B s) :
    u ∈ gen B := by
  have marks (w : List (A n)) (hw : ∀ v ∈ w, v ∈ B ∨ v⁻¹ ∈ B) : w.prod ∈ gen B := by
    induction w with
    | nil => exact (gen B).one_mem
    | cons v w ih =>
      rw [List.prod_cons]
      refine (gen B).mul_mem ?_ (ih (fun z hz => hw z (List.mem_cons_of_mem _ hz)))
      rcases hw v (by simp) with h|h
      · exact Subgroup.subset_closure h
      exact (gen B).inv_mem_iff.mp (Subgroup.subset_closure h)
  obtain ⟨w,hw,_,rfl⟩ := (mem_ball_iff hs).mp hu
  exact marks w hw

private lemma enlarge {s : ℝ} {u : A n} (hu : u ∈ ball B s) :
    u ∈ ball (insert c B) s :=
  ball_mono_set (subset_insert _ _) hu

private lemma projection (t : Size n q) (hub : Hub B E x y q) :
    ∃ D : Finset (Fin n), 10^8 * Dᶜ.card < D.card ∧
      x ∈ bigPart B ∧ D ⊆ bigPart B ∧ ∀ z ∈ D, ∃ u ∈ ball B (pathLength n), u.val x = z := by
  let D := E.image Prod.fst
  have move (z : Fin n) (hz : z ∈ D) : ∃ u ∈ ball B (pathLength n), u.val x = z := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,h⟩ := hub.2 e he
    exact ⟨u,hu,congrArg Prod.fst h⟩
  have sub : E ⊆ D ×ˢ (univ : Finset (Fin n)) :=
    fun e he => mem_product.mpr ⟨mem_image_of_mem _ he,mem_univ _⟩
  have size : DenseSet D q := by
    have h := card_le_card sub
    rw [card_product,card_univ,Fintype.card_fin] at h
    have m := lt_of_lt_of_le hub.1 (Nat.cast_le (α:=ℝ) |>.mpr h)
    rw [Nat.cast_mul,sq,←mul_assoc] at m
    exact lt_of_mul_lt_mul_right m t.large.pos.le
  have six : (10:ℝ)^16 ≤ q^6 := by
    have h := t.step (by decide : 1 < 6)
    rw [pow_one] at h
    linarith only [h,t.big]
  have large : (10:ℝ)^16 ≤ n := six.trans (t.below (by decide))
  have many : 10^8 < D.card := by
    have h : (10:ℝ)^8 < D.card := by linarith only [size.half t,large]
    exact_mod_cast h
  have gap : 10^8 * Dᶜ.card < D.card := by
    have h := size.lost.trans (mul_le_mul_of_nonneg_right
      (inv_anti₀ (by norm_num) six) t.large.pos.le)
    have h' : (10:ℝ)^8 * Dᶜ.card < D.card := by
      linarith only [h,size.half t,t.large.pos]
    exact_mod_cast h'
  have inside : D ⊆ orb (gen B) x := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := move z hz
    exact stays (generated (zero_le_one.trans (pathLength_one t.large)) hu) (orb_self _ _)
  have big := many.trans_le (card_le_card inside)
  refine ⟨D,gap,mem_filter.mpr ⟨mem_univ _,big⟩,?_,move⟩
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,by rw [orb_shift (inside hz)]; exact big⟩

private lemma onLarge (t : Size n q) (hub : Hub B E x y q) (cross : ShortCross B E c)
    (ha : a ∈ bigPart B) (hb : b ∈ bigPart B) (ne : a ≠ b) :
    ∃ u ∈ ball (insert c B) (10^10*pathLength n), u.val a = x ∧ u.val b = y := by
  obtain ⟨w,hw,e⟩ := cross a ha b hb ne
  obtain ⟨v,hv,ev⟩ := hub.2 _ e
  have hc : c ∈ ball (insert c B) 1 := subset_ball le_rfl (mem_insert_self _ _)
  have hp := pathLength_one t.large
  have h := mem_ball_mul (zero_le_one.trans hp) (by norm_num : (0:ℝ) ≤ 1 + 10^9)
    (enlarge (c:=c) (mem_ball_inv hv))
    (mem_ball_mul zero_le_one (by norm_num) hc (enlarge hw))
  refine ⟨v⁻¹ * (c*w),ball_mono (by linarith only [hp]) h,?_,?_⟩
  · change v.val.symm (c.val (w.val a)) = x
    exact v.val.symm_apply_eq.mpr (congrArg Prod.fst ev).symm
  change v.val.symm (c.val (w.val b)) = y
  exact v.val.symm_apply_eq.mpr (congrArg Prod.snd ev).symm

private lemma toPoint (t : Size n q) (hub : Hub B E x y q) (cross : ShortCross B E c)
    (near : Near B c x) (a : Fin n) (ha : a ∈ orb (gen (insert c B)) x) :
    ∃ u ∈ ball (insert c B) (10^13*pathLength n), u.val a = x := by
  obtain ⟨w,hw,big⟩ := near a ha
  have many : 10^8 < (orb (gen B) (w.val a)).card := (mem_filter.mp big).2
  obtain ⟨z,hz,ne⟩ := Finset.exists_mem_ne
    (lt_trans (by decide : 1 < 10^8) many) (w.val a)
  have bz : z ∈ bigPart B :=
    mem_filter.mpr ⟨mem_univ _,by rw [orb_shift hz]; exact many⟩
  obtain ⟨v,hv,e,_⟩ := onLarge t hub cross big bz ne.symm
  have hp := zero_lt_one.trans_le (pathLength_one t.large)
  have h := mem_ball_mul (by positivity) (by norm_num) hv hw
  exact ⟨v*w,ball_mono (by linarith only [pathLength_one t.large]) h,e⟩

/- If every choice spoils the first image, record the intermediate second
image and the final first image. These determine the original choice. -/
private lemma second (t : Size n q) (hub : Hub B E x y q) (cross : ShortCross B E c)
    (near : Near B c x) (hb : b ∈ orb (gen (insert c B)) x) :
    ∃ w ∈ ball (insert c B) (10^14*pathLength n), w.val x ∈ bigPart B ∧ w.val b ∈ bigPart B := by
  obtain ⟨D,gap,bx,bd,move⟩ := projection t hub
  by_cases big : b ∈ bigPart B
  · exact ⟨1,one_ball _ _,bx,big⟩
  have small : (orb (gen B) b).card ≤ 10^8 :=
    le_of_not_gt (fun h => big (mem_filter.mpr ⟨mem_univ _,h⟩))
  choose! u hu eu using move
  choose! v hv ev using toPoint t hub cross near
  let p (z : Fin n) := (u z).val b
  have hp := zero_lt_one.trans_le (pathLength_one t.large)
  have belongs (z : Fin n) (hz : z ∈ D) : p z ∈ orb (gen B) b :=
    stays (generated hp.le (hu z hz)) (orb_self _ _)
  have enlarged (z : Fin n) (hz : z ∈ D) : p z ∈ orb (gen (insert c B)) x :=
    stays (generated hp.le (enlarge (c:=c) (hu z hz))) hb
  have good : ∃ z ∈ D, (v (p z)).val z ∈ D := by
    by_contra! bad
    let f (z : Fin n) := (p z,(v (p z)).val z)
    have inj : Function.Injective f := by
      intro z w e
      have first : p z = p w := congrArg Prod.fst e
      have last : (v (p z)).val z = (v (p w)).val w := congrArg Prod.snd e
      rw [first] at last
      exact (v (p w)).val.injective last
    have h : D.card ≤ ((orb (gen B) b) ×ˢ Dᶜ).card :=
      card_le_card_of_injOn f (fun z hz =>
        mem_product.mpr ⟨belongs z hz,mem_compl.mpr (bad z hz)⟩) inj.injOn
    rw [card_product] at h
    exact gap.not_ge (h.trans (Nat.mul_le_mul_right _ small))
  obtain ⟨z,hz,ez⟩ := good
  have m := enlarged z hz
  have h := mem_ball_mul (by positivity) hp.le (hv _ m) (enlarge (c:=c) (hu z hz))
  refine ⟨v (p z) * u z,ball_mono (by linarith only [hp]) h,?_,?_⟩
  · change (v (p z)).val ((u z).val x) ∈ bigPart B
    rw [eu z hz]
    exact bd ez
  change (v (p z)).val (p z) ∈ bigPart B
  rw [ev _ m]
  exact bx

lemma toHub (t : Size n q) (hub : Hub B E x y q) (cross : ShortCross B E c)
    (near : Near B c x) (ha : a ∈ orb (gen (insert c B)) x)
    (hb : b ∈ orb (gen (insert c B)) x) (ne : a ≠ b) :
    ∃ u ∈ ball (insert c B) (2*10^14*pathLength n), u.val a = x ∧ u.val b = y := by
  have hp := zero_lt_one.trans_le (pathLength_one t.large)
  obtain ⟨u,hu,eu⟩ := toPoint t hub cross near a ha
  obtain ⟨v,hv,av,bv⟩ := second t hub cross near (stays (generated (by positivity) hu) hb)
  have av' : v.val (u.val a) ∈ bigPart B := by rwa [eu]
  obtain ⟨w,hw,aw,bw⟩ := onLarge t hub cross av' bv
    (v.val.injective.ne (u.val.injective.ne ne))
  have h := mem_ball_mul (by positivity) (by positivity) hw
    (mem_ball_mul (by positivity) (by positivity) hv hu)
  exact ⟨w * (v*u),ball_mono (by linarith only [hp]) h,aw,bw⟩

end PairPaths

theorem pairs13 (t : Size n q) (ne : x ≠ y) (hub : Hub B E x y q)
    (cross : ShortCross B E c) (near : Near B c x) : PairReach (insert c B) x q := by
  clear ne
  intro a ha b hb ab d hd e he de
  obtain ⟨u,hu,hua,hub'⟩ := PairPaths.toHub t hub cross near ha hb ab
  obtain ⟨v,hv,hvd,hve⟩ := PairPaths.toHub t hub cross near hd he de
  have hp := zero_lt_one.trans_le (pathLength_one t.large)
  have h := mem_ball_mul (by positivity) (by positivity) (mem_ball_inv hv) hu
  refine ⟨v⁻¹*u,ball_mono (by linarith only [hp]) h,?_,?_⟩
  · change v.val.symm (u.val a) = d
    exact v.val.symm_apply_eq.mpr (hua.trans hvd.symm)
  change v.val.symm (u.val b) = e
  exact v.val.symm_apply_eq.mpr (hub'.trans hve.symm)

end Diameter250.XIII
