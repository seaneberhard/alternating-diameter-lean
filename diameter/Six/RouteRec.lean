import Six.RouteLate

/-! Layer data for the partial route induction, paper.tex 2393–2443.
All support statements are pointwise on samples, even at weight zero. -/
noncomputable section
namespace Six.RouteRec
open Real Finset Babai.Alt RouteLate RouteSplit RouteWeights WithLp
open scoped RealInnerProductSpace

variable {n m k i D b c : ℕ} {I J : Type} [Fintype I] [Fintype J]
abbrev Law (I : Type) [Fintype I] := RouteLaw.Law I

/-- Letter domains, pointwise stabilizers, failure prices and replacement pools.
Only indices used by a given tree need the estimates below. -/
structure Layers (n : ℕ) where
  U : ℕ → Finset (Fin n)
  F : ℕ → Set (Fin n)
  g : ℕ → Fin n → ℝ
  pin : ℕ → ℕ → Fin n
  pool : ℕ → Finset (Fin n)

def cap (n : ℕ) := 4 / (n:ℝ)
def spill (n D a : ℕ) (g : ℝ) :=
  kappa n ^ D * (2*g + 10*((a:ℝ)-1) * (eta n)^2)
def Small (n a : ℕ) := (a:ℝ)*eta n*(log (n:ℝ))^4 ≤ 1
def overhead (n a : ℕ) := if (a:ℝ)*eta n*(log (n:ℝ))^4 ≤ 1 then (0:ℝ)
  else tariff n * (a:ℝ)^2

variable (L : Layers n)

structure SplitData (i b c : ℕ) : Prop where
  posb : 0 < b
  posc : 0 < c
  nest : L.F i ⊆ L.F (i+1)
  pins : ∀ j : Fin b, L.pin i j ∈ L.F (i+1)
  low : ∀ y, 0 ≤ L.g (i+1) y
  avg : cap n * ∑ y, L.g (i+1) y ≤ 4 * (eta n)^2
  good : ∀ y ∈ L.U i, L.g i y ≤ eta n
  miss : cap n * ((L.U (i+1))ᶜ.card:ℝ) ≤ 4 * eta n
  pool : L.pool i ⊆ L.U (i+1)
  enough : 2*c ≤ (L.pool i).card
  tiny : cap n * ((L.pool i).card:ℝ) ≤ 2 * (eta n)^2

abbrev Tuple (n m : ℕ) := Fin m ↪ Fin n
def Inside (i : ℕ) (x : Tuple n m) := ∀ j, x j ∈ L.U i

def head (x : Tuple n (b+c)) : Tuple n b :=
  (Fin.castAddEmb c).trans x

def tail (x : Tuple n (b+c)) : Tuple n c :=
  (Fin.natAddEmb b).trans x

theorem apart (x : Tuple n (b+c)) (j : Fin c) (l : Fin b) :
    tail x j ≠ head x l := by
  apply x.injective.ne
  intro he
  have := congrArg Fin.val he
  change b + j.val = l.val at this
  omega

def op (k : ℕ) (g : A n) : TraceFinal.Space (A n) k ≃ₗᵢ[ℝ] TraceFinal.Space (A n) k :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin k =>
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g))

theorem op_glue (u w v : A n) (z : TraceFinal.Space (A n) k) :
    op k (w⁻¹*v*u) z = (op k w).symm (op k v (op k u z)) := by
  apply (op k w).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change TraceFinal.copies (A n) k w (TraceFinal.copies (A n) k _ z) =
    TraceFinal.copies (A n) k v (TraceFinal.copies (A n) k u z)
  let ρ := TraceFinal.copies (A n) k
  change (ρ w * ρ (w⁻¹*v*u)) z = (ρ v * ρ u) z
  rw [← map_mul, ← map_mul, show w * (w⁻¹*v*u) = v*u by group]

variable (z : OnAlt.Vector n k)

def cost (p : Law I) (u : I → A n) :=
  rms p.mass (fun i => op k (u i) (toLp 2 z) - toLp 2 z)

def err (x : Tuple n m) (y : Fin m → Fin n) (p : Law I) (u : I → A n) :=
  p.mean (fun i => (mistakes ((u i).val ∘ x) y : ℝ))

structure Route (i D : ℕ) (x : Tuple n m) (y : Fin m → Fin n)
    (P R : ℝ) (p : Law I) (u : I → A n) : Prop where
  fixed : ∀ a, ∀ f ∈ L.F i, (u a).val f = f
  errs : err x y p u ≤ P
  disp : cost z p u ≤ R
  extra : ∀ a, (∀ j, a ≠ x j) →
    p.Diffuse (fun l => (u l).val a) (cap n) (spill n D m (L.g i a))

structure Side (i D : ℕ) (x : Tuple n (b+c)) (P R : ℝ)
    (p : Law I) (u : I → A n) (y : I → Tuple n c) : Prop where
  fixed : ∀ a, ∀ f ∈ L.F i, (u a).val f = f
  errs : err (head x) (fun j => L.pin i j) p u ≤ P
  disp : cost z p u ≤ √(kappa n) * R
  extra : ∀ a, (∀ j, a ≠ head x j) →
    p.Diffuse (fun l => (u l).val a) (kappa n * cap n) (kappa n * spill n D b (L.g i a))
  good : ∀ l, Inside L (i+1) (y l)
  safe : ∀ l v, v ∉ L.pool i → (∀ j, v ≠ (u l).val (tail x j)) → ∀ j, v ≠ y l j
  patch : p.mean (fun l => (mistakes ((u l).val ∘ tail x) (y l) : ℝ)) ≤ overhead n (b+c)/2

variable {L z} {P Q R U : ℝ} {p : Law I} {u : I → A n} {x : Tuple n (b+c)}

theorem side (hl : 6 ≤ log (n:ℝ)) (hk : 1 ≤ kappa n) (hd : kappa n ^ D ≤ 2)
    (a : SplitData L i b c) (hx : Inside L i x)
    (r : Route L z i D (head x) (fun j => L.pin i j) P R p u)
    (zero : Small n (b+c) → P = 0) :
    ∃ (p' : Law I) (y : I → Tuple n c), Side L z i D x P R p' u y := by
  let t : I → Tuple n c := fun l => (tail x).trans (u l).val.toEmbedding
  have hk0 := zero_le_one.trans hk
  have ht : ∀ j, p.Diffuse (fun l => t l j) (cap n)
      (kappa n ^ D * (2*eta n + 10*((b:ℝ)-1)*(eta n)^2)) := by
    intro j f hf hu
    have hg := a.good (tail x j) (hx _)
    refine (r.extra _ (apart x j) f hf hu).trans ?_
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hg (by norm_num)) le_rfl) (pow_nonneg hk0 _)
  obtain ⟨p',y,hp,hy,_,safe,sm,big,paid⟩ := RouteNode.prepare_side p t (L.U (i+1))
    (L.pool i) (Nat.one_le_cast.mpr a.posb) hl (show 0 ≤ eta n by unfold eta; positivity)
    hd a.pool (by simpa using a.enough) a.miss ht
  simp only [Fintype.card_fin] at sm big paid
  refine ⟨p',y,r.fixed,?_,?_,?_,hy,safe,?_⟩
  · by_cases h : Small n (b+c)
    · apply le_trans (b := kappa n * err (head x) (fun j => L.pin i j) p u)
      · unfold err RouteLaw.Law.mean
        rw [mul_sum]
        refine sum_le_sum (fun l _ => ?_)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hp l) (Nat.cast_nonneg _)
      · exact (mul_le_mul_of_nonneg_left r.errs hk0).trans (by rw [zero h,mul_zero])
    · unfold Small at h
      rw [Nat.cast_add] at h
      rw [big (lt_of_not_ge h)]
      exact r.errs
  · exact conditioning hk0 ((sqrt_nonneg _).trans r.disp) hp r.disp
  · exact fun v hv => (r.extra _ hv).condition hk0 hp
  · unfold overhead
    rw [Nat.cast_add]
    split
    · rename_i h
      rw [zero_div]
      apply sum_nonpos
      intro l _
      rcases (p'.nn l).eq_or_lt with he|he
      · rw [← he,zero_mul]
      have hh : (u l).val ∘ tail x = (y l : Fin c → Fin n) :=
        congrArg DFunLike.coe (sm h l he)
      dsimp only
      rw [hh]
      simp [mistakes]
    · exact paid

/-- Transport the mistake count across the canonical disjoint union of the two blocks. -/
def pair (x : Tuple n (b+c)) := x ∘ (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c))

theorem split_err (x y : Tuple n (b+c)) (v : A n) :
    mistakes (v.val ∘ x) y = mistakes (v.val ∘ pair x) (pair y) := by
  unfold mistakes
  rw [card_filter, card_filter]
  exact (Equiv.sum_comp (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c))
    (fun j => if v.val (x j) ≠ y j then (1:ℕ) else 0)).symm

variable {x' y' : I → Tuple n c} {y : Tuple n (b+c)} {w : I → A n}
    {q : I → Law J} {v : I → J → A n} {T M : ℝ}

theorem Side.pull (r : Side L z i D x P R p u x') (p' : Law J) (f : J → I)
    (hm : ∀ a, p'.mean (a ∘ f) = p.mean a) :
    Side L z i D x P R p' (u ∘ f) (x' ∘ f) := by
  refine ⟨fun j => r.fixed (f j), ?_, ?_, ?_, fun j => r.good (f j),
    fun j => r.safe (f j), ?_⟩
  · exact (hm (fun j => (mistakes ((u j).val ∘ head x)
      (fun l => L.pin i l) : ℝ))).trans_le r.errs
  · exact (congrArg Real.sqrt (hm (fun j => TraceFinal.D z (u j)^2))).trans_le r.disp
  · intro a ha t hl hu
    exact (hm (fun j => t ((u j).val a))).trans_le (r.extra a ha t hl hu)
  · exact (hm (fun j => (mistakes ((u j).val ∘ tail x) (x' j) : ℝ))).trans_le r.patch

theorem first (p : Law I) (q : I → Law J) (a : I → ℝ) :
    (p.joint q).mean (a ∘ Prod.fst) = p.mean a := by
  rw [RouteLaw.Law.tower]
  simp

theorem second (p : Law I) (p' : Law J) (a : J → ℝ) :
    (p.joint (fun _ => p')).mean (a ∘ Prod.snd) = p'.mean a := by
  rw [RouteLaw.Law.tower]
  simp

theorem middle_cost (p : Law I) (mid : ∀ l, cost z (q l) (v l) ≤ M) :
    cost z (p.joint q) (fun ij => v ij.1 ij.2) ≤ M := by
  obtain ⟨l⟩ : Nonempty I := by
    by_contra! he
    simpa using p.total
  change √((p.joint q).mean fun ij => TraceFinal.D z (v ij.1 ij.2)^2) ≤ M
  rw [RouteLaw.Law.tower]
  apply sqrt_le_iff.mpr
  refine ⟨(sqrt_nonneg _).trans (mid l), ?_⟩
  exact (p.mono (g := fun _ => M^2) fun j => (sqrt_le_iff.mp (mid j)).2).trans_eq
    (p.const _)

def assemble (u w : I → A n) (v : I → J → A n) (ij : I × J) :=
  (w ij.1)⁻¹ * v ij.1 ij.2 * u ij.1

def Pos (k : ℕ) (p : Law I) (u : I → A n) :=
  Positive p.mass (fun l => op k (u l))

/-- Shared properties of the two different joins. -/
theorem glue_route (hk : 1 ≤ kappa n) (a : SplitData L i b c)
    (l : Side L z i D x P R p u x') (r : Side L z i D y Q U p w y')
    (mid : ∀ j, Route L z (i+1) D (x' j) (y' j) T M (q j) (v j))
    {B C : ℝ} (he : err x y (p.joint q) (assemble u w v) ≤ B)
    (hd : cost z (p.joint q) (assemble u w v) ≤ C) :
    Route L z i (D+1) x y B C (p.joint q) (assemble u w v) := by
  refine ⟨?_,he,hd,?_⟩
  · rintro ⟨j,t⟩ f hf
    change (w j).val.symm ((v j t).val ((u j).val f)) = f
    rw [l.fixed j f hf, (mid j).fixed t f (a.nest hf), Equiv.symm_apply_eq, r.fixed j f hf]
  · intro d h
    have left := l.extra d (fun j => h _)
    unfold spill at left ⊢
    rw [← mul_assoc] at left
    rw [pow_succ',Nat.cast_add]
    exact RouteNode.split_extra p q (fun j => (u j).val) (fun j => (w j).val)
      (fun j t => (v j t).val) (tail x) (fun j => x' j) d (fun j => h _)
      (L.pool i) (L.g (i+1)) hk (one_le_pow₀ hk) (Nat.one_le_cast.mpr a.posc)
      (by unfold cap; positivity) (sq_nonneg _) a.low a.avg a.tiny l.safe left
      (fun j => (mid j).extra)

theorem join (hk : 1 ≤ kappa n) (a : SplitData L i b c)
    (l : Side L z i D x P R p u x') (r : Side L z i D y Q U p w y')
    (mid : ∀ j, Route L z (i+1) D (x' j) (y' j) T M (q j) (v j)) :
    Route L z i (D+1) x y (P+Q+T+overhead n (b+c)) (√(kappa n)*(R+U)+M)
      (p.joint q) (assemble u w v) := by
  refine glue_route hk a l r mid ?_ ?_
  · unfold err
    simp_rw [split_err x y]
    exact RouteNode.split_expected p q (pair x) (pair y) (fun j => L.pin i j)
      (fun j => (u j).val) (fun j => (w j).val) (fun j t => (v j t).val)
      (fun j => x' j) (fun j => y' j)
      (fun j t f => (mid j).fixed t _ (a.pins f)) l.errs r.errs l.patch r.patch
      (fun j => (mid j).errs)
  · have hl : cost z (p.joint q) (u ∘ Prod.fst) ≤ √(kappa n)*R :=
      (congrArg Real.sqrt (first p q (fun j => TraceFinal.D z (u j)^2))).trans_le l.disp
    have hr : cost z (p.joint q) (w ∘ Prod.fst) ≤ √(kappa n)*U :=
      (congrArg Real.sqrt (first p q (fun j => TraceFinal.D z (w j)^2))).trans_le r.disp
    unfold cost assemble
    rw [mul_add]
    simp_rw [op_glue]
    exact distinct_endpoints (p.joint q).mass (fun j => op k (u j.1))
      (fun j => op k (w j.1)) (fun j => op k (v j.1 j.2)) (toLp 2 z)
      (p.joint q).nn hl hr (middle_cost p (fun j => (mid j).disp))

theorem repeat_join (hk : 1 ≤ kappa n) (a : SplitData L i b c)
    (l : Side L z i D x P R p u x')
    (mid : ∀ j, Route L z (i+1) D (x' j) (x' j) T M (q j) (v j))
    (pos : ∀ j, Pos k (q j) (v j)) :
    Route L z i (D+1) x x (P+T+overhead n (b+c)) (√(2*kappa n)*R+M)
      (p.joint q) (assemble u u v) ∧ Pos k (p.joint q) (assemble u u v) := by
  refine ⟨glue_route hk a l l mid ?_ ?_,?_⟩
  · unfold err
    simp_rw [split_err x x]
    exact RouteNode.return_expected p q (pair x) (fun j => L.pin i j)
      (fun j => (u j).val) (fun j t => (v j t).val)
      (fun j => x' j)
      (fun j t f => (mid j).fixed t _ (a.pins f)) l.errs l.patch (fun j => (mid j).errs)
  · have hk0 : 0 < kappa n := zero_lt_one.trans_le hk
    have hr := nonneg_of_mul_nonneg_right
      ((sqrt_nonneg _).trans l.disp) (Real.sqrt_pos.mpr hk0)
    unfold cost assemble
    simp_rw [op_glue]
    exact same_endpoint p.mass (fun j => (q j).mass) (fun j => op k (u j))
      (fun j t => op k (v j t)) (toLp 2 z) hk0.le hr p.nn (fun j => (q j).nn)
      (fun j => (q j).total) pos l.disp (middle_cost p (fun j => (mid j).disp))
  · intro t
    unfold assemble
    simp_rw [op_glue]
    exact positive_split p.mass (fun j => (q j).mass) (fun j => op k (u j))
      (fun j t => op k (v j t)) p.nn pos t

end Six.RouteRec
