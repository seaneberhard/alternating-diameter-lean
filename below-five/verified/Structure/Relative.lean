import Structure.Movement
import Ten.DetectWords

/-!
# Short conjugators inside arbitrary subgroups

The prefix and suffix argument is the one in Ten.OrbitEnergy and
Ten.DetectWords. Its source is Adam Thomas's short conjugate lemma.
Here there is no transitivity or generation hypothesis on the alphabet.
-/
open Real Finset Equiv Ten.LocalBreak
open scoped Classical
noncomputable section
namespace ShortNormal

variable {G : Type*} [Group G] {W : Set G} {u v g : G} {i j k h : ℕ}

def Path (W : Set G) (k : ℕ) (g : G) : Prop :=
    ∃ w : List G, (∀ a ∈ w, a ∈ W) ∧ w.length ≤ k ∧ w.prod = g

theorem Path.zero : Path W 0 1 := ⟨[],by simp,le_rfl,rfl⟩

theorem Path.atom (hw : g ∈ W) : Path W 1 g := ⟨[g],by simpa using hw,le_rfl,by simp⟩

theorem Path.mono (p : Path W i g) (h : i ≤ j) : Path W j g := by
  obtain ⟨w,f,l,e⟩ := p
  exact ⟨w,f,l.trans h,e⟩

theorem Path.append (a : Path W i u) (b : Path W j v) : Path W (i+j) (u*v) := by
  obtain ⟨w,p,l₁,rfl⟩ := a
  obtain ⟨t,q,l₂,rfl⟩ := b
  exact ⟨w++t,fun x hx => (List.mem_append.mp hx).elim (p x) (q x),
    by rw [List.length_append]; omega,List.prod_append⟩

theorem Path.reverse (p : Path W i g) (symm : ∀ w ∈ W, w⁻¹ ∈ W) : Path W i g⁻¹ := by
  obtain ⟨w,f,l,rfl⟩ := p
  refine ⟨w.reverse.map Inv.inv,?_,by simpa using l,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact symm _ (f a (List.mem_reverse.mp ha))
  · rw [List.prod_inv_reverse,List.map_reverse]

theorem Path.cut (p : Path W k g) (a : ℕ) :
    ∃ u v, Path W a u ∧ Path W (k-a) v ∧ u*v = g := by
  obtain ⟨w,f,l,rfl⟩ := p
  exact ⟨_,_,⟨w.take a,fun x hx => f x (List.mem_of_mem_take hx),
    by rw [List.length_take]; omega,rfl⟩,⟨w.drop a,fun x hx => f x (List.mem_of_mem_drop hx),
    by rw [List.length_drop]; omega,rfl⟩,by rw [← List.prod_append,List.take_append_drop]⟩

theorem Path.cost {D : Ten.Law.Gauge G} {R : ℝ} (p : Path W k g)
    (move : ∀ w ∈ W, D.dist w ≤ R) (pr : 0 ≤ R) : D.dist g ≤ k*R := by
  obtain ⟨w,f,l,rfl⟩ := p
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) pr)
  clear l
  induction w with
  | nil => simp [D.unit]
  | cons a w ih =>
    rw [List.prod_cons,List.length_cons]
    push_cast
    have t := ih (fun b hb => f b (List.mem_cons_of_mem _ hb))
    linarith only [D.triangle a w.prod,t,move a (f a (by simp))]

theorem Path.mem (p : Path W k g) : g ∈ Subgroup.closure W := by
  obtain ⟨w,f,_,rfl⟩ := p
  exact Subgroup.list_prod_mem _ (fun x hx => Subgroup.subset_closure (f x hx))

theorem layer_word (mem : u ∈ layer W {v} h) :
    ∃ z, Path W h z ∧ u = z*v*z⁻¹ := by
  induction h generalizing u with
  | zero =>
    have e : u = v := mem
    exact ⟨1,Path.zero,by simp [e]⟩
  | succ h ih =>
    rw [layer] at mem
    rcases mem with m|⟨w,hw,a,ha,rfl⟩
    · obtain ⟨z,p,e⟩ := ih m
      exact ⟨z,p.mono (by omega),e⟩
    · obtain ⟨z,p,rfl⟩ := ih ha
      exact ⟨w*z,((Path.atom hw).append p).mono (by omega),by simp [mul_assoc]⟩

section
variable {n : ℕ} {S : Set (A n)} {x y : A n}

def Break (S : Set (A n)) (x y : A n) :=
  ∃ g ∈ Subgroup.closure S, x * signal y g ≠ signal y g * x

theorem findBreak (closed : Subgroup.closure (orbit S {y}) = stage S {y} h)
    (br : Break S x y) : ∃ g, Path S h g ∧ x * signal y g ≠ signal y g * x := by
  by_contra! all
  obtain ⟨g,hg,ne⟩ := br
  have mem : signal y g ∈ Subgroup.closure (orbit S {y}) :=
    Subgroup.subset_closure ⟨g,hg,y,rfl,rfl⟩
  rw [closed] at mem
  apply ne
  symm
  apply Ten.LocalBreak.extend _ _ mem
  intro u hu
  obtain ⟨z,p,e⟩ := layer_word hu
  rw [e]
  exact (all z p).symm

theorem shortestBreak (initial : ∃ g, Path S h g ∧ x * signal y g ≠ signal y g * x) :
    ∃ d ≤ h, ∃ a b : ℕ → A n,
      (∃ g, Path S d g ∧ x * signal y g ≠ signal y g * x) ∧
      (∀ i j, i < j → j < d →
        signal x (a i)⁻¹ * signal y (b j) = signal y (b j) * signal x (a i)⁻¹) ∧
      ∀ i < d, Path S d (a i) ∧ Path S d (b i) ∧
        signal x (a i)⁻¹*signal y (b i) ≠ signal y (b i)*signal x (a i)⁻¹ := by
  have e : ∃ k, ∃ g, Path S k g ∧ x * signal y g ≠ signal y g * x := ⟨h,initial⟩
  let d := Nat.find e
  obtain ⟨g,p,f⟩ := Nat.find_spec e
  choose a b q using p.cut
  refine ⟨d,Nat.find_min' e initial,a,b,⟨g,p,f⟩,?_,?_⟩
  · intro i j ij jd
    apply (exchange _ _ _ _).mpr
    by_contra ne
    exact Nat.find_min e (show i+(d-j)<d by omega)
      ⟨_,(q i).1.append (q j).2.1,ne⟩
  · intro i hi
    refine ⟨(q i).1.mono hi.le,(q i).2.1.mono (Nat.sub_le _ _),?_⟩
    apply mt (exchange _ _ _ _).mp
    rwa [(q i).2.2]

theorem whenNoBreak (no : ¬Break S x y) :
    ∀ a ∈ Subgroup.closure (orbit S {x}), ∀ b ∈ Subgroup.closure (orbit S {y}), a*b = b*a := by
  intro a ha b hb
  apply Ten.LocalBreak.extend _ a ha
  rintro _ ⟨u,hu,z,hz,rfl⟩
  have e : z = x := hz
  subst z
  symm
  apply Ten.LocalBreak.extend _ b hb
  rintro _ ⟨v,hv,z,hz,rfl⟩
  have e : z = y := hz
  subst z
  symm
  have c := (exchange u⁻¹ v x y).mpr (by
    by_contra bad
    exact no ⟨_,Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hv,bad⟩)
  rw [inv_inv] at c
  exact c

end

#print axioms shortestBreak
#print axioms whenNoBreak
end ShortNormal
end

