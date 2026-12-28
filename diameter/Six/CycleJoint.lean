import Six.CycleAtoms

/-!
# The joint moment for wrong readings

Paper.tex, lines 145–165. Each choice of h initial letters and j shifts
for every letter contributes one event. Counting ordered choices gives
a lower bound of H^(hj) on the number of such events when the test passes.
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleSample Six.CycleConcentration Six.CyclePositions Six.CycleAtoms
  Six.CycleSecond Six.CycleWrong
namespace Six.CycleJoint

variable {n h j T N H b : ℕ} {w c d σ : A n} {B : Finset (A n)} {μ : Babai.Law B}
  {x : Fin n}

abbrev Choices (w : A n) (x : Fin n) (T h j : ℕ) :=
  (Fin h → ↥(Babai.Alt.segment w x T)) × (Fin h → Fin j → Fin T)

def counted (w c d σ : A n) (N : ℕ) (x : Fin n)
    (p : Choices w x T h j) (V : A n) : Prop :=
  Selected w c d σ N (fun i => (p.1 i).val) p.2 V

lemma many (V : A n) (pass : Rows w c d N T h b x σ V) (gap : H+4*j+4 ≤ b) :
    ∃ G : (Fin h → Fin j → Fin H) ↪ Choices w x T h j, ∀ y, counted w c d σ N x (G y) V := by
  classical
  obtain ⟨F,sub,card,good,sep⟩ := pass
  let e := (Fintype.equivFinOfCardEq (α:=↥F) (by simpa : Fintype.card ↥F = h)).symm
  let f (i) := (e i).val
  have hf (i) := (e i).property
  let a (i) := (V.val (d.val (f i)),V.val (c.val (σ.val (f i))))
  have rel (i) : a i ∈ relation w N := mem_filter.mpr
    ⟨mem_univ _,(good _ (hf i)).2.2.1⟩
  have ok (i) :
      ∃ G : (Fin j → Fin H) ↪ (Fin j → Fin T), ∀ y, legal w (a i) (V*c) (V*c*σ) N (G y) := by
    obtain ⟨ne,ha,⟨he,_⟩,hb⟩ := good _ (hf i)
    have equal : period w (a i).1 = period w (a i).2 := he
    have high : T < period w (a i).2 := by rw [← equal]; exact ha
    exact CyclePositions.rows (V*c) (V*c*σ) ha high (V.val.injective.ne ne) (gap.trans hb)
  have ds (i l) (ne : i ≠ l) (s r) :
      ¬w.val.SameCycle (pick (a i) s) (pick (a l) r) := by
    have h : f i ≠ f l := fun eq => ne (e.injective (Subtype.ext eq))
    obtain ⟨h₁,h₂,h₃⟩ := sep _ (hf i) _ (hf l) h
    cases s <;> cases r
    · exact h₂
    · exact fun h' => (sep _ (hf l) _ (hf i) h.symm).2.2 h'.symm
    · exact h₃
    exact h₁
  choose g hg using ok
  let G (y : Fin h → Fin j → Fin H) : Choices w x T h j :=
    (fun i => ⟨_,sub (hf i)⟩,fun i => g i (y i))
  have inj : Function.Injective G := by
    intro y z h
    funext i
    exact (g i).injective (congrFun (congrArg Prod.snd h) i)
  exact ⟨⟨G,inj⟩,fun y => selected_of_legal V f (fun i => g i (y i)) a
    (fun _ => rfl) rel ds (fun i => hg i (y i))⟩

theorem moment (law : Opening μ) (w c d σ : A n) (N : ℕ) (x : Fin n)
    (hx : T ≤ period w x) (gap : H+4*j+4 ≤ b) (hk : 2*(h*(j+1)) ≤ start n) :
    (H:ℝ)^(h*j) * μ.prob (Rows w c d N T h b x σ) ≤
      (T:ℝ)^(h*(j+1)) * (((relation w N).card:ℝ)^(h*(j+1)) *
        ((1+(n:ℝ)⁻¹)*(n.descFactorial (2*(h*(j+1))):ℝ)⁻¹)) := by
  classical
  let D := (univ : Finset (Choices w x T h j))
  let P := counted (T:=T) (h:=h) (j:=j) w c d σ N x
  have card : D.card = T^(h*(j+1)) := by
    simp only [D,Choices,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_fin,segment_card hx,←pow_mul,←pow_add]
    rw [show h + j*h = h*(j+1) by ring]
  have bound (p : Choices w x T h j) (_ : p ∈ D) :=
    selected_bound law w c d σ N (fun i => (p.1 i).val) p.2 hk
  refine (μ.markov (f := fun V => ((D.filter fun p => P p V).card:ℝ))
    (fun _ _ => Nat.cast_nonneg _) ?_).trans ?_
  · intro V _ hV
    obtain ⟨G,hG⟩ := many V hV gap
    let X := D.filter fun p => P p V
    let g : (Fin h → Fin j → Fin H) → ↥X := fun y => ⟨_,mem_filter.mpr ⟨mem_univ _,hG y⟩⟩
    have hi : Function.Injective g := fun _ _ e => G.injective (congrArg Subtype.val e)
    have a := Fintype.card_le_of_injective g hi
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,←pow_mul,mul_comm j h] at a
    exact_mod_cast a
  rw [μ.mean_count D P]
  refine (sum_le_sum bound).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card,Nat.cast_pow]

end Six.CycleJoint
end
