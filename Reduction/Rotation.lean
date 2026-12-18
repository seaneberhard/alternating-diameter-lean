import Reduction.LargeDegrees

noncomputable section -- Babai.BuildPins
/-! Counting only new fixed coordinates in one relabelling. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

def relabelPins (v : A n) (P : Listing n a) (x : Fin n) :=
  (insert x (univ.image P)).image v.val.symm

lemma shared (b : T ⊆ univ.image P₀) (l : Pins w₀ T) (x : Fin n) :
    T ⊆ relabelPins w₀ P₀ x := by
  intro i hi
  exact mem_image.mpr ⟨i,mem_insert_of_mem (b hi),Pair.pin_inverse l _ hi⟩

lemma pin_cost (b : T ⊆ univ.image P₀) (l : Pins w₀ T) (x : Fin n)
    (m : T ⊆ Y) (q : T.card+2 = k) (tj : a+2 ≤ k+j) :
    (Y ∪ relabelPins w₀ P₀ x).card ≤ Y.card+j+1 := by
  have o := card_le_card (subset_inter m (shared b l x))
  have a₀ : (univ.image P₀).card ≤ a := card_image_le.trans (by simp)
  have a₁ : (relabelPins w₀ P₀ x).card ≤ (univ.image P₀).card+1 :=
    card_image_le.trans (card_insert_le _ _)
  have := card_union_add_card_inter Y (relabelPins w₀ P₀ x)
  omega

lemma pin_conj (u : Pins g₀ (Y ∪ relabelPins w₀ P₀ x)) :
    Pins (w₀*g₀*w₀⁻¹) (insert x (univ.image P₀)) := by
  intro i hi
  change w₀.val (g₀.val (w₀.val.symm i)) = i
  rw [u _ (mem_union_right _ (mem_image_of_mem _ hi)),Equiv.apply_symm_apply]

lemma operation_move (hr : 0 ≤ r) (c : Carries S r H D)
    (s : Preserved S R Y W) (m : w₀ ∈ ball S r) (f : g₀ ∈ ball S r)
    (t : Tracks S R (Y ∪ relabelPins w₀ P₀ x) g₀) {shrink : Bool}
    (d : w₀.val z ∈ operation shrink H P₀ x (W.image w₀.val)) :
    w₀.val (g₀.val z) ∈ operation shrink D P₀ x (W.image w₀.val) := by
  let α := w₀*g₀*w₀⁻¹
  have u (i : Fin n) : α.val (w₀.val i) = w₀.val (g₀.val i) := by
    change w₀.val (g₀.val (w₀.val.symm (w₀.val i))) = _
    rw [Equiv.symm_apply_apply]
  have b : α ∈ ball S (3*r) :=
    ball_mono (by linarith only : r+2*r ≤ 3*r) (conjugate_length hr hr f m)
  have v : ∀ i ∈ W.image w₀.val, α.val i ∈ W.image w₀.val := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    rw [u]
    exact mem_image_of_mem _ (t.keeps W (stable_more s subset_union_left) _ hy)
  have a := pin_conj t.pins
  rw [←u]
  exact apply_op c b (a _ (mem_insert_self _ _)) (move_pin (subset_insert _ _) a) v d

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildApply
/-! Close an operation and bound the result from above by the larger graph. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

structure State (S : Finset (A n)) (R : ℝ) (T Y W : Finset (Fin n)) : Prop where
  shared : T ⊆ Y
  avoids : Disjoint W T
  stable : Preserved S R Y W

def Operates (S : Finset (A n)) (R : ℝ) (j : ℕ) (p : ℝ) (T : Finset (Fin n)) :=
  ∀ {Y W}, State S R T Y W → ∀ shrink : Bool, ∃ Z U,
    State S R T Z U ∧ Z.card ≤ Y.card+j+1 ∧
    |(U.card:ℝ)-targetSize shrink n (W.card*p)| ≤ 2*slackSize shrink n (W.card*p)

variable [NeZero n]

lemma State.next (h : Window S R r k j ν) (d : Draw S r k T μ)
    (l : Layers S r j p G H D) (tj : a+2 ≤ k+j)
    (b : Fit H p P₀ x) (b' : Fit D p P₀ x) (a₀ : T ⊆ univ.image P₀) :
    Operates S R j p T := by
  intro Y W s shrink
  obtain ⟨v,hv,lo,hi⟩ := choose_op h d l b b' a₀ s.avoids shrink
  obtain ⟨m,pin⟩ := d.valid v hv
  let Z := Y ∪ relabelPins v P₀ x
  let F (J : Rel n (a+2)) := operation shrink J P₀ x (W.image v.val)
  obtain ⟨U,sub,pr,tr⟩ := close h Z ((F H).image v.val.symm)
  have up : ∀ i ∈ U, v.val i ∈ F D := by
    intro i hi
    obtain ⟨y,hy,g,hg,t,rfl⟩ := tr _ hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact operation_move (zero_le_one.trans h.toArena.rad) l.b s.stable m hg t
      (by rw [Equiv.apply_symm_apply];exact hz)
  have dis : Disjoint U T := by
    refine disjoint_left.mpr (fun i hi it => ?_)
    exact disjoint_left.mp (op_avoids l.outer x a₀ _ shrink) (up i hi) ((pin _ it).symm ▸ it)
  refine ⟨Z,U,⟨s.shared.trans subset_union_left,dis,pr⟩,pin_cost a₀ pin x s.shared d.count tj,?_⟩
  have u : (U.card:ℝ) ≤ (F D).card :=
    Nat.cast_le.mpr (card_le_card_of_injOn _ up v.val.injective.injOn)
  have e : ((F H).card:ℝ) ≤ U.card := by
    apply Nat.cast_le.mpr
    rw [←card_image_of_injective (F H) v.val.symm.injective]
    exact card_le_card sub
  exact abs_le.mpr ⟨by linarith only [lo.trans e],by linarith only [u.trans hi]⟩

lemma operates (h : Window S R r k j ν) (kt : k < a+2) (tj : a+2 ≤ k+j)
    (l : Layers S r j p G H D) :
    ∃ T : Finset (Fin n), T.card+2 = k ∧ Operates S R j p T := by
  obtain ⟨P,x,T,b,c,i,count⟩ := anchors h kt l
  obtain ⟨B,μ,d⟩ := draw h count
  exact ⟨T,count,State.next h d l tj b c i⟩

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildRatio
/-! From a relative error to logarithmic error with explicit constants. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

lemma log_ratio (a : 0 < u) (b : 0 < v) (e : u ≤ (1+ε)*v) :
    log u-log v ≤ ε := by
  rw [←log_div a.ne' b.ne']
  exact (log_le_sub_one_of_pos (div_pos a b)).trans
    (by linarith only [(div_le_iff₀ b).mpr e])

lemma relative_log (a : 0 < v) (b : 0 ≤ ε) (c : ε ≤ 1/2) (e : |u-v| ≤ ε*v) :
    0 < u ∧ |log u - log v| ≤ 2*ε := by
  have d : v ≤ 2*u := by
    linarith only [(abs_le.mp e).1,mul_le_mul_of_nonneg_right c a.le]
  have f : 0 < u := by linarith only [d,a]
  refine ⟨f,abs_le.mpr ⟨?_,?_⟩⟩
  · have y : v ≤ (1+2*ε)*u := by
      linarith only [(abs_le.mp e).1,mul_le_mul_of_nonneg_left d b]
    linarith only [log_ratio a f y]
  exact (log_ratio f a (ε:=ε) (by linarith only [(abs_le.mp e).2])).trans (by linarith only [b])

lemma root_ratio (a : 0 < v) : √v = exp (-(log v)/2)*v := by
  rw [sqrt_eq_rpow,rpow_def_of_pos a]
  conv_rhs => rhs;rw [←exp_log a]
  rw [←exp_add]
  congr 1
  ring

def dropoff (m : ℝ) := exp ((1-m)/2)

lemma dropoff_pos (m : ℝ) : 0 < dropoff m := exp_pos _

lemma dropoff_bound (b : 1000 ≤ m) : dropoff m ≤ 1/10^6 := by
  rw [←log_le_log_iff (dropoff_pos _) (by norm_num),dropoff,log_exp,
    log_div (by norm_num) (by norm_num),log_one,log_pow,Nat.cast_ofNat]
  linarith only [b,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

lemma ratio_bound (h : Window S R r k j ν) (e : 1000 ≤ m) :
    50*(tiny n 40 + dropoff m) ≤ 1/2 := by
  linarith only [h.tiny_small (by decide : 1 < 40),h.tiny_one 1,dropoff_bound e]

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildError
/-! Logarithmic costs of a sparse union and an intersection in the dense range. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

lemma expand_cost (h : Window S R r k j ν) (a : 0 < v)
    (b : 1000 ≤ m) (c : log v ≤ 1-m)
    (d : |u-targetSize false n v| ≤ 2*slackSize false n v) :
    0 < u ∧ |log u-(log v+log (n:ℝ))| ≤ 100*(tiny n 40+dropoff m) := by
  have y : v ≤ dropoff m := (le_of_eq (exp_log a).symm).trans
    (exp_le_exp.mpr (by linarith only [b,c]))
  have e : 2*(2*tiny n 40+16*v) ≤ 50*(tiny n 40+dropoff m) := by
    linarith only [tiny_pos n 40,y,dropoff_pos m]
  have p := mul_pos a h.toLarge.pos
  have f : |u-v*n| ≤ 50*(tiny n 40+dropoff m)*(v*n) := by
    exact d.trans (by simp only [slackSize,Bool.false_eq_true,ite_false,←mul_assoc 2
      (2*tiny n 40+16*v)];exact mul_le_mul_of_nonneg_right e p.le)
  rw [←log_mul a.ne' h.toLarge.pos.ne',show (100:ℝ)=2*50 by norm_num,mul_assoc]
  exact relative_log p (by have := tiny_pos n 40;have := dropoff_pos m;positivity)
    (ratio_bound h b) f

lemma shrink_cost (h : Window S R r k j ν) (a : 0 < v)
    (b : 1000 ≤ m) (c : m-1 ≤ log v)
    (d : |u-targetSize true n v| ≤ 2*slackSize true n v) :
    0 < u ∧ |log u-log v| ≤ 100*(tiny n 40+dropoff m) := by
  have y : exp (-(log v)/2) ≤ dropoff m := exp_le_exp.mpr (by linarith only [c])
  have e : 2*(4*exp (-(log v)/2)+5*tiny n 40) ≤ 50*(tiny n 40+dropoff m) := by
    linarith only [tiny_pos n 40,y,dropoff_pos m]
  have f : |u-v| ≤ 50*(tiny n 40+dropoff m)*v := by
    apply d.trans
    simp only [slackSize,ite_true,root_ratio a]
    linarith only [mul_le_mul_of_nonneg_right e a.le]
  rw [show (100:ℝ)=2*50 by norm_num,mul_assoc]
  exact relative_log a (by have := tiny_pos n 40;have := dropoff_pos m;positivity)
    (ratio_bound h b) f

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildOrbit
/-! Residues on a circle and the cost of a near collision. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable {θ M : ℝ} {i l h₀ t₀ : ℕ}

def turns (L θ : ℝ) (i : ℕ) : ℤ := ⌊((i:ℝ)*θ)/L⌋
def place (L θ : ℝ) (i : ℕ) := (i:ℝ)*θ - turns L θ i * L
def loops (L θ M : ℝ) (i : ℕ) :=
  0 < i ∧ ∃ q : ℤ, |(i:ℝ)*θ - q*L| ≤ M

lemma place_zero (L θ : ℝ) : place L θ 0 = 0 := by simp [place,turns]

lemma place_range (e : 0 < L) (θ : ℝ) (i : ℕ) :
    0 ≤ place L θ i ∧ place L θ i < L := by
  have a := (le_div_iff₀ e).mp (Int.floor_le ((i:ℝ)*θ/L))
  have b := (div_lt_iff₀ e).mp (Int.lt_floor_add_one ((i:ℝ)*θ/L))
  unfold place turns
  exact ⟨sub_nonneg.mpr a,by linarith only [b]⟩

lemma place_diff (il : i < l) (b : |place L θ l-place L θ i| ≤ M) :
    loops L θ M (l-i) := by
  refine ⟨by omega,turns L θ l-turns L θ i,?_⟩
  rw [Nat.cast_sub il.le,Int.cast_sub,show ((l:ℝ)-i)*θ-((turns L θ l:ℝ)-turns L θ i)*L =
    place L θ l-place L θ i by unfold place;ring]
  exact b

lemma bin_diff (m : 0 < M) (a : 0 ≤ u) (b : 0 ≤ v)
    (f : ⌊u/M⌋₊ = ⌊v/M⌋₊) : |u-v| ≤ M := by
  have a₀ := (le_div_iff₀ m).mp (Nat.floor_le (div_nonneg a m.le))
  have a₁ := (div_lt_iff₀ m).mp (Nat.lt_floor_add_one (u/M))
  have b₀ := (le_div_iff₀ m).mp (Nat.floor_le (div_nonneg b m.le))
  have b₁ := (div_lt_iff₀ m).mp (Nat.lt_floor_add_one (v/M))
  rw [f] at a₀ a₁
  exact abs_sub_le_iff.mpr ⟨by linarith only [a₁,b₀],by linarith only [a₀,b₁]⟩

lemma loop_found (e : 0 < L) (m : 0 < M) (θ : ℝ) :
    ∃ i ≤ ⌈L/M⌉₊, loops L θ M i := by
  let N := ⌈L/M⌉₊
  let f (i : ℕ) := ⌊place L θ i/M⌋₊
  have z : Set.MapsTo f ↑(range (N+1)) ↑(range N) := by
    intro i _
    obtain ⟨a,b⟩ := place_range e θ i
    exact mem_range.mpr ((Nat.floor_lt (div_nonneg a m.le)).mpr
      ((div_lt_div_of_pos_right b m).trans_le (Nat.le_ceil _)))
  obtain ⟨i,hi,l,hl,q,d⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range N).card < (range (N+1)).card) z
  have u := bin_diff m (place_range e θ i).1 (place_range e θ l).1 d
  have a : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
  have b : l ≤ N := Nat.le_of_lt_succ (mem_range.mp hl)
  change ∃ i ≤ N, _
  rcases lt_or_gt_of_ne q with c|c
  · rw [abs_sub_comm] at u
    exact ⟨l-i,by omega,place_diff c u⟩
  exact ⟨i-l,by omega,place_diff c u⟩

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildLoop
/-! The first return separates earlier points from one another and from both ends. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable {θ M : ℝ} {i l h₀ t₀ : ℕ}

structure Spin (L θ M : ℝ) (l : ℕ) : Prop where
  wide : 1000 ≤ M
  low : 2*M < θ
  high : θ+2*M < L
  count : l+1 ≤ ⌈L/M⌉₊
  stop : loops L θ M (l+1)
  early : ∀ i ≤ l, ¬loops L θ M i

lemma spin (e : 1000 ≤ M) (a : 2*M < θ) (b : θ+2*M < L) :
    ∃ l, Spin L θ M l := by
  obtain ⟨i,hi,u⟩ := loop_found (by linarith : 0<L) (by linarith : 0<M) θ
  have q : ∃ i, loops L θ M i := ⟨i,u⟩
  have v := Nat.find_spec q
  have p := v.1
  have y : Nat.find q - 1 + 1 = Nat.find q := by omega
  exact ⟨Nat.find q-1,e,a,b,y.le.trans ((Nat.find_min' q u).trans hi),y.symm ▸ v,
    fun j hj => Nat.find_min q (by omega)⟩

namespace Spin
variable (o : Spin L θ M l)
include o

lemma pos : 0 < L := by linarith only [o.wide,o.low,o.high]

lemma between (e : 0 < i) (c : i ≤ l) :
    M < place L θ i ∧ M < L-place L θ i := by
  obtain ⟨a,b⟩ := place_range o.pos θ i
  constructor
  · by_contra! d
    exact o.early i c ⟨e,turns L θ i,by change |place L θ i| ≤ M;rwa [abs_of_nonneg a]⟩
  by_contra! d
  apply o.early i c
  refine ⟨e,turns L θ i+1,?_⟩
  rw [Int.cast_add,Int.cast_one,show (i:ℝ)*θ-((turns L θ i:ℝ)+1)*L =
    place L θ i-L by unfold place;ring,abs_of_neg (sub_neg.mpr b)]
  linarith only [d]

lemma apart {a b : ℕ} (c : a ≤ l) (d : b ≤ l) (q : a ≠ b) :
    M < |place L θ a-place L θ b| := by
  by_contra! s
  rcases lt_or_gt_of_ne q with e|e
  · rw [abs_sub_comm] at s
    exact o.early (b-a) (by omega) (place_diff e s)
  exact o.early (a-b) (by omega) (place_diff e s)

lemma step (i : ℕ) : place L θ (i+1) = place L θ i + θ ∨
    place L θ (i+1) = place L θ i + θ - L := by
  let w : ℤ := turns L θ (i+1)-turns L θ i
  have z : place L θ (i+1) = place L θ i + θ - w*L := by
    unfold place w
    rw [Int.cast_sub,Nat.cast_succ]
    ring
  obtain ⟨a,b⟩ := place_range o.pos θ i
  obtain ⟨c,d⟩ := place_range o.pos θ (i+1)
  have u : (-1:ℝ) < w := lt_of_mul_lt_mul_right (by
    linarith only [z,a,d,o.low,o.wide] : -1*L < (w:ℝ)*L) o.pos.le
  have v : (w:ℝ) < 2 := lt_of_mul_lt_mul_right (by
    linarith only [z,b,c,o.high,o.wide] : (w:ℝ)*L < 2*L) o.pos.le
  have u' : -1 < w := by exact_mod_cast u
  have v' : w < 2 := by exact_mod_cast v
  rcases (by omega : w = 0 ∨ w = 1) with h|h
  · left;simpa only [h,Int.cast_zero,zero_mul,sub_zero] using z
  right;simpa only [h,Int.cast_one,one_mul] using z

end Spin

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildStop
/-! The last residue and the total cost of extra fixed labels. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable {θ M : ℝ} {i l h₀ t₀ : ℕ}

namespace Spin
variable (o : Spin L θ M l)
include o

lemma final_angle : |place L θ l + θ - L| ≤ M := by
  obtain ⟨q,v⟩ := o.stop.2
  let w : ℤ := q-turns L θ l
  have z : |place L θ l + θ - w*L| ≤ M := by
    rw [show place L θ l + θ - w*L = ((l+1:ℕ):ℝ)*θ-q*L by
      unfold place w
      rw [Int.cast_sub,Nat.cast_succ]
      ring]
    exact v
  obtain ⟨a,b⟩ := place_range o.pos θ l
  have u : (0:ℝ) < w := lt_of_mul_lt_mul_right (by
    linarith only [(abs_le.mp z).2,a,o.low,o.wide] : 0*L < (w:ℝ)*L) o.pos.le
  have e : (w:ℝ) < 2 := lt_of_mul_lt_mul_right (by
    linarith only [(abs_le.mp z).1,b,o.high,o.wide] : (w:ℝ)*L < 2*L) o.pos.le
  have u' : 0 < w := by exact_mod_cast u
  have e' : w < 2 := by exact_mod_cast e
  simpa only [show w=1 by omega,Int.cast_one,one_mul] using z

lemma expense : (l:ℝ)*M ≤ L := by
  have p : 0 < M := by linarith only [o.wide]
  have c : ((l+1:ℕ):ℝ) ≤ ⌈L/M⌉₊ := Nat.cast_le.mpr o.count
  rw [Nat.cast_succ] at c
  have d := Nat.ceil_lt_add_one (div_nonneg o.pos.le p.le)
  exact (le_div_iff₀ p).mp (by linarith only [c,d])

lemma length : (l:ℝ) ≤ L := by
  linarith only [o.expense,Nat.cast_nonneg (α:=ℝ) l,
    mul_le_mul_of_nonneg_left o.wide (Nat.cast_nonneg (α:=ℝ) l)]

end Spin

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildPacking
/-! Discrete exponential packing on a separated subset of a half line. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable {θ M : ℝ} {i l h₀ t₀ : ℕ}

lemma dropoff_anti (e : u ≤ v) : dropoff v ≤ dropoff u :=
  exp_le_exp.mpr (by linarith only [e])

lemma dropoff_shift (e : 1000 ≤ M) (m : ℝ) : 2*dropoff (m+M) ≤ dropoff m := by
  have x := (exp_le_exp.mpr (by linarith only : -M/2 ≤ (1-M)/2)).trans (dropoff_bound e)
  have y := mul_le_mul_of_nonneg_left x (dropoff_pos m).le
  unfold dropoff at *
  rw [show (1-(m+M))/2 = (1-m)/2 + -M/2 by ring,exp_add]
  linarith only [y,exp_pos ((1-m)/2)]

lemma pack_sum (e : 1000 ≤ M) (U : Finset ℕ) (f : ℕ → ℝ)
    (low : ∀ i ∈ U, m ≤ f i) (sep : ∀ i ∈ U, ∀ l ∈ U, i ≠ l → M < |f i-f l|) :
    ∑ i ∈ U, dropoff (f i) ≤ 2*dropoff m := by
  induction U using Finset.strongInductionOn generalizing m with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨i,hi,b⟩ := exists_min_image U f h
      have lo : ∀ j ∈ U.erase i, m+M ≤ f j := by
        intro j hj
        obtain ⟨ne,d⟩ := mem_erase.mp hj
        have q := sep j d i hi ne
        rw [abs_of_nonneg (sub_nonneg.mpr (b j d))] at q
        linarith only [low i hi,q]
      have u := ih _ (erase_ssubset hi) lo (fun j hj l hl =>
        sep j (mem_of_mem_erase hj) l (mem_of_mem_erase hl))
      rw [←sum_erase_add _ _ hi]
      linarith only [u,dropoff_shift e m,dropoff_anti (low i hi)]
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact mul_nonneg (by norm_num) (dropoff_pos _).le

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildBudget
/-! Sum the charges for both ends of the interval, plus the errors from conditioning. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable {θ M : ℝ} {i l h₀ t₀ : ℕ}

def toll (n : ℕ) (L θ : ℝ) (i : ℕ) :=
  100*(tiny n 40 + dropoff (place L θ i) + dropoff (L-place L θ i))
def spent (n : ℕ) (L θ : ℝ) (i : ℕ) := ∑ u ∈ Icc 1 i, toll n L θ u

lemma spent_zero (n : ℕ) (L θ : ℝ) : spent n L θ 0 = 0 := by simp [spent]
lemma spent_step (n : ℕ) (L θ : ℝ) (i : ℕ) :
    spent n L θ (i+1) = spent n L θ i + toll n L θ (i+1) :=
  sum_Icc_succ_top (by omega) _

lemma Spin.sum_both (o : Spin L θ M l) (c : i ≤ l) :
    spent n L θ i ≤ 100*((i:ℝ)*tiny n 40 + 4*dropoff M) := by
  have a := pack_sum (m:=M) o.wide (Icc 1 i) (place L θ)
    (fun u hu => (o.between (mem_Icc.mp hu).1 ((mem_Icc.mp hu).2.trans c)).1.le)
    (fun u hu v hv => o.apart ((mem_Icc.mp hu).2.trans c) ((mem_Icc.mp hv).2.trans c))
  have b := pack_sum (m:=M) o.wide (Icc 1 i) (fun u => L-place L θ u)
    (fun u hu => (o.between (mem_Icc.mp hu).1 ((mem_Icc.mp hu).2.trans c)).2.le)
    (by
      intro u hu v hv d
      rw [sub_sub_sub_cancel_left]
      exact o.apart ((mem_Icc.mp hv).2.trans c) ((mem_Icc.mp hu).2.trans c) d.symm)
  unfold spent toll
  rw [←Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel]
  linarith only [a,b]

lemma Spin.allowance (h : Window S R r k j ν) (o : Spin (log (n:ℝ)) θ M l)
    (c : i ≤ l) : spent n (log (n:ℝ)) θ i ≤ 1 := by
  have a := mul_le_mul_of_nonneg_right
    (((Nat.cast_le.mpr c).trans o.length).trans h.log_le_scale) (tiny_pos n 40).le
  have b : scale n * tiny n 40 = tiny n 39 := by simpa using scale_tiny n 1 39
  rw [b] at a
  linarith only [o.sum_both (n:=n) c, a, dropoff_bound o.wide,
    h.tiny_small (by decide : 1 < 39),h.tiny_one 1]

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildPath
/-! A sequence of preserved sets starting with one pinned point. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable {θ M : ℝ} {i l h₀ t₀ : ℕ}

structure Path (S : Finset (A n)) (R θ : ℝ) (j i : ℕ) (T Y W : Finset (Fin n)) : Prop
    extends State S R T Y W where
  paid : Y.card ≤ T.card+1+i*(j+1)
  positive : 0 < (W.card:ℝ)
  near : |log (W.card:ℝ)-place (log (n:ℝ)) θ i| ≤ spent n (log (n:ℝ)) θ i

lemma begin_path (h : Window S R r k j ν) (b : T.card+2 = k) (θ : ℝ) :
    ∃ Y W, Path S R θ j 0 T Y W := by
  obtain ⟨x,hx⟩ : ∃ x, x ∉ T := by
    by_contra! a
    have q := card_le_card (show univ ⊆ T from fun i _ => a i)
    rw [card_univ,Fintype.card_fin] at q
    have := h.toArena.room
    omega
  refine ⟨insert x T,{x},⟨subset_insert _ _,disjoint_singleton_left.mpr hx,?_⟩,?_,?_,?_⟩
  · intro w _ pin i hi
    rw [mem_singleton.mp hi,pin _ (mem_insert_self _ _)]
    exact mem_singleton_self _
  · simpa only [zero_mul,add_zero] using card_insert_le x T
  · simp
  simp [place_zero,spent_zero]

lemma Path.log_size (a₀ : Path S R (log (p*n)) j i T Y W) (q : 0 < p)
    (e : 0 < (n:ℝ)) : |log (W.card*p) -
      (place (log (n:ℝ)) (log (p*n)) i + log (p*n) - log (n:ℝ))| ≤
    spent n (log (n:ℝ)) (log (p*n)) i := by
  rw [log_mul a₀.positive.ne' q.ne',
    show log (W.card:ℝ) + log p - (place (log (n:ℝ)) (log (p*n)) i +
      log (p*n) - log (n:ℝ)) = log (W.card:ℝ)-place (log (n:ℝ)) (log (p*n)) i by
        rw [log_mul q.ne' e.ne'];ring]
  exact a₀.near

lemma Path.extend (a₀ : Path S R θ j i T Y W) (b : State S R T Z U)
    (c : Z.card ≤ Y.card+j+1) (d : 0 < (U.card:ℝ))
    (e : |log (U.card:ℝ)-v| ≤ toll n (log (n:ℝ)) θ (i+1))
    (f : |v-place (log (n:ℝ)) θ (i+1)| ≤ spent n (log (n:ℝ)) θ i) :
    Path S R θ j (i+1) T Z U := by
  refine ⟨b,?_,d,?_⟩
  · rw [Nat.succ_mul]
    have := a₀.paid
    omega
  rw [spent_step,add_comm (spent n (log (n:ℝ)) θ i)]
  exact (abs_sub_le _ v _).trans (add_le_add e f)

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildStep
/-! An operation following each step of the rotation before the first return. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable {θ M : ℝ} {i l h₀ t₀ : ℕ}

lemma Path.advance (h : Window S R r k j ν) (q : 0 < p)
    (o : Spin (log (n:ℝ)) (log (p*n)) (width j) l) (c : i+1 ≤ l)
    (b : Operates S R j p T) (a₀ : Path S R (log (p*n)) j i T Y W) :
    ∃ Z U, Path S R (log (p*n)) j (i+1) T Z U := by
  have a := a₀.log_size q h.toLarge.pos
  have d := o.allowance h (by omega : i ≤ l)
  have y := mul_pos a₀.positive q
  obtain ⟨e,f⟩ := o.between (by omega : 0 < i+1) c
  rcases o.step i with u|u
  · obtain ⟨Z,U,st,pay,w⟩ := b a₀.toState false
    obtain ⟨up,g⟩ := expand_cost h y ((width_low _).trans f.le)
      (by linarith only [(abs_le.mp a).2,d,u]) w
    refine ⟨Z,U,a₀.extend st pay up (g.trans ?_) ?_⟩
    · unfold toll
      linarith only [dropoff_pos (place (log (n:ℝ)) (log (p*n)) (i+1))]
    rw [u,show log (W.card*p)+log (n:ℝ) -
        (place (log (n:ℝ)) (log (p*n)) i + log (p*n)) =
      log (W.card*p) - (place (log (n:ℝ)) (log (p*n)) i + log (p*n)-log (n:ℝ)) by ring]
    exact a
  obtain ⟨Z,U,st,pay,w⟩ := b a₀.toState true
  obtain ⟨up,g⟩ := shrink_cost h y ((width_low _).trans e.le)
    (by linarith only [(abs_le.mp a).1,d,u]) w
  refine ⟨Z,U,a₀.extend st pay up (g.trans ?_) ?_⟩
  · unfold toll
    linarith only [dropoff_pos (log (n:ℝ) - place (log (n:ℝ)) (log (p*n)) (i+1))]
  rwa [u]

lemma along (h : Window S R r k j ν) (q : 0 < p)
    (o : Spin (log (n:ℝ)) (log (p*n)) (width j) l) (c : i ≤ l)
    (count : T.card+2 = k) (b : Operates S R j p T) :
    ∃ Y W, Path S R (log (p*n)) j i T Y W := by
  induction i with
  | zero => exact begin_path h count _
  | succ i ih =>
    obtain ⟨Y,W,a₀⟩ := ih (by omega)
    exact a₀.advance h q o c b

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildEnd
/-! Certify the number of fixed labels and both terminal size inequalities. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

variable {θ M : ℝ} {i l h₀ t₀ : ℕ}

lemma Path.pins_paid (h : Window S R r k j ν)
    (o : Spin (log (n:ℝ)) θ (width j) l)
    (count : T.card+2 = k) (a₀ : Path S R θ j l T Y W) :
    (Y.card:ℝ) ≤ 10^36*log (n:ℝ) := by
  have y : (Y.card:ℝ) ≤ k + (l:ℝ)*((j:ℝ)+1) := by
    exact_mod_cast (show Y.card ≤ k + l*(j+1) from by have := a₀.paid;omega)
  have u := o.expense
  unfold width at u
  linarith only [first_bound h.toLarge h.top, h.toLarge.L, y, u, Nat.cast_nonneg (α:=ℝ) l]

lemma Path.restore (h : Window S R r k j ν) (q : 0 < p)
    (o : Spin (log (n:ℝ)) (log (p*n)) (width j) l)
    (count : T.card+2 = k) (a₀ : Path S R (log (p*n)) j l T Y W) :
    Reciprocal S R j p Y W := by
  have z := (a₀.log_size q h.toLarge.pos).trans (o.allowance h le_rfl)
  have y := o.final_angle
  have e := o.wide
  have up : log (W.card*p) ≤ width j + 1 := by
    linarith only [(abs_le.mp z).2,(abs_le.mp y).2]
  have lo : -width j - 1 ≤ log (W.card*p) := by
    linarith only [(abs_le.mp z).1,(abs_le.mp y).1]
  have v := mul_pos a₀.positive q
  refine ⟨a₀.stable,a₀.pins_paid h o count,?_,?_,?_⟩
  · have f := o.low
    rw [log_mul q.ne' h.toLarge.pos.ne'] at f
    rw [log_mul a₀.positive.ne' q.ne'] at up
    have t : 10*(W.card:ℝ) ≤ n := by
      rw [←log_le_log_iff (mul_pos (by norm_num) a₀.positive) h.toLarge.pos,
        log_mul (by norm_num) a₀.positive.ne']
      linarith only [up,e,f,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    exact_mod_cast t
  · rw [←log_le_log_iff (exp_pos _) v,log_exp]
    linarith only [lo,e]
  rw [←log_le_log_iff v (exp_pos _),log_exp]
  linarith only [up,e]

end Babai.Alt.Slot.Build
end

noncomputable section -- Babai.BuildFinish
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot.Build
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

open Boot
variable {ν : Law (ball S r)} {f g : Listing n t → ℝ} {d p q u v c m s : ℝ}
  {G H D E : Rel n (a+2)} {P₀ : Listing n a} {w : Fin n}
  {U V Y Z : Finset (Fin n)} {σ τ : Sym n}

variable {B₀ C₀ D₀ : Rel n (a+3)} {O I J : Finset (Fin n)}
   {w₀ g₀ α β : A n} {P₁ : Listing n (a+1)}

lemma large_degree [NeZero n] (h : Window S R r k j ν)
    (kt : k < a+2) (tj : a+2 ≤ k+j) (l : Layers S r j p G H D)
    (d : exp (2*width j) < p*n) :
    ∃ T W, Reciprocal S R j p T W := by
  obtain ⟨T,c,b⟩ := operates h kt tj l
  have y : 2*width j < log (p*n) := by
    rw [←exp_lt_exp,exp_log (mul_pos l.pos h.toLarge.pos)]
    exact d
  have e : log (p*n)+2*width j < log (n:ℝ) := by
    have v := log_le_log l.pos l.rare
    rw [log_exp] at v
    rw [log_mul l.pos.ne' h.toLarge.pos.ne']
    linarith only [v,width_low j]
  obtain ⟨m,o⟩ := spin (width_low j) y e
  obtain ⟨Y,W,s₀⟩ := along h l.pos o le_rfl c b
  exact ⟨Y,W,s₀.restore h l.pos o c⟩

theorem set_step : SetStep := by
  intro n k j a inst S r R ν h kt tj ht p G H D l
  rcases le_or_gt (p*n) (exp (2*width j)) with e|e
  · exact small_degree h ht l e
  exact large_degree (a:=a+1) h kt tj l e

theorem sparse_exit : SparseExit := sparse_of_steps set_step Pair.pair_step

theorem log_law : LogLaw := log_law_of_sparse sparse_exit

end Babai.Alt.Slot.Build
end
