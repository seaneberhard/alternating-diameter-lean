import Reduction.Covariance

noncomputable section -- Babai.Forecast
/-! A record and its decoder, independent of the prefix and its length.
The decoder only has to be correct on the certified subset. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {s w H : ℝ} {T R : Type} {D : Finset T} {P : Tuples n p}

/-- The auxiliary array and output symbols may depend on B and F. -/
structure Forecast (B : Finset (A n)) (F : Finset (Fin n)) (s H w : ℝ) where
  Aux : Type
  Symbol : Type
  pool : Finset Aux
  ready : pool.Nonempty
  good : Aux → Finset (Fin n)
  code : A n → A n × Aux → Symbol
  choices : A n → Symbol → Fin n → Finset (Fin n)
  sub : ∀ d ∈ pool, good d ⊆ F
  often : 1/2 ≤ (Law.uniform ready).prob (fun d => F.card ≤ 2*(good d).card)
  recover : ∀ V ∈ B, Report.Recovers (B ×ˢ pool) (code V)
  price : ∀ V ∈ B, ((B ×ˢ pool).image (code V)).card * H ≤ (B ×ˢ pool).card * s
  width : ∀ V ∈ B, ∀ r ∈ (B ×ˢ pool).image (code V), ∀ i, ((choices V r i).card:ℝ) ≤ w
  correct : ∀ V ∈ B, ∀ x ∈ B, ∀ d ∈ pool, ∀ i ∈ good d,
    (x⁻¹).val (V.val i) ∈ choices V (code V (x,d)) i

def movedSet (V : A n) (F : Finset (Fin n)) := F.map V.val.toEmbedding

lemma moved_card (V : A n) (F : Finset (Fin n)) : (movedSet V F).card = F.card := card_map _

lemma moved_pin (V v : A n) (F : Finset (Fin n)) (P : Tuples n p) :
    pin P (movedSet V F) v ↔ pin (v⁻¹ • P) F V := by
  unfold pin inside movedSet
  exact forall_congr' fun _ => mem_map_equiv

lemma observed (P : Tuples n p) (V v x : A n) (j : Fin p) :
    observing P v x j = (x⁻¹).val (V.val ((V⁻¹ • (v⁻¹ • P)) j)) := by
  rw [observing,mul_inv_rev]
  change (x⁻¹).val ((v⁻¹).val (P j)) =
    (x⁻¹).val (V.val (V.val.symm ((v⁻¹).val (P j))))
  rw [Equiv.apply_symm_apply]

lemma tuple_choices (J : Finset (Tuples n p)) (opt : Fin p → Finset (Fin n))
    (valid : ∀ z ∈ J, ∀ i, z i ∈ opt i) (width : ∀ i, ((opt i).card:ℝ) ≤ w) :
    (J.card:ℝ) ≤ w^p := by
  have e : J.card ≤ (Fintype.piFinset opt).card :=
    card_le_card_of_injOn showTuple
      (fun _ h => Fintype.mem_piFinset.mpr (valid _ h)) showTuple_inj.injOn
  rw [Fintype.card_piFinset] at e
  refine (Nat.cast_le.mpr e).trans ?_
  rw [Nat.cast_prod]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (opt i).card)
      (fun i _ => width i)

namespace Forecast
variable (r : Forecast B F s H w)

def ok (V : A n) (P : Tuples n p) (v : A n) (d : r.Aux) := pin (v⁻¹ • P) (r.good d) V

lemma reports (P : Tuples n p) {V : A n} (hv : V ∈ B) :
    Report.Lists (B ×ˢ r.pool) (r.code V) s H (r.ok V P) (observing P) (w^p) := by
  refine ⟨r.recover _ hv,r.price _ hv,?_⟩
  intro a ha v
  let z := V⁻¹ • (v⁻¹ • P)
  refine tuple_choices _ (fun j => r.choices V a (z j)) ?_ (fun _ => r.width V hv a ha _)
  intro y hy j
  let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨hc,hg⟩ := mem_filter.mp h
  obtain ⟨mem,e⟩ := mem_filter.mp hc
  obtain ⟨hw,hd⟩ := mem_product.mp mem
  rw [observed P V,← e]
  exact r.correct V hv x hw d hd (z j) (hg j)

end Forecast
end Babai.Alt
end

noncomputable section -- Babai.Ticket
/-! The observable word is Y g^b T⁻¹ with T = X⁻¹ V. The training list
already incorporates the random shift, so the other recorded list is
T g^(-b) D. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

abbrev Ticket (n u : ℕ) := (Block n u × ℕ) × A n × Block n u
abbrev Packet (n u m : ℕ) := Fin m → Ticket n u

def make (g T : A n) (v : Trial n u) : Ticket n u :=
  ((v.1.2,v.2),v.1.1*g^v.2*T⁻¹,fun i => (T*(g^v.2)⁻¹).val (v.1.2 i))

def encode (g V : A n) (a : A n × Panel n u m) : Packet n u m :=
  fun i => make g (a.1⁻¹*V) (a.2 i)

lemma make_inj (g T : A n) : Function.Injective (make (u:=u) g T) := by
  rintro ⟨⟨Y,D⟩,b⟩ ⟨⟨Y',D'⟩,b'⟩ he
  simp only [make,Prod.mk.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,e,_⟩ := he
  rw [mul_right_cancel (mul_right_cancel e)]

lemma recovers (g V : A n) (U : Finset (A n × Panel n u m)) :
    Report.Recovers U (encode g V) := by
  rintro ⟨X,v⟩ _ ⟨X',v'⟩ _ e h
  change X = X' at h
  subst X'
  exact Prod.ext rfl (funext fun i => make_inj g (X⁻¹*V) (congrFun e i))

def reads (g : A n) (l : Look n u) (a : Ticket n u) (x y : Fin n) :=
  (g^a.1.2).val x ∈ l a.1.1 (fun i => a.2.1.val (a.2.2 i)) (a.2.1.val y)

lemma reads_make (g T : A n) (l : Look n u) (v : Trial n u) (x z : Fin n) :
    reads g l (make g T v) x (T.val z) ↔ allows g l v x z := by
  have e : (fun i => (v.1.1*g^v.2*T⁻¹).val ((T*(g^v.2)⁻¹).val (v.1.2 i))) = outcome v.1 := by
    funext i
    change ((v.1.1*g^v.2*T⁻¹)*(T*(g^v.2)⁻¹)).val (v.1.2 i) = v.1.1.val (v.1.2 i)
    rw [← mul_assoc,inv_mul_cancel_right,mul_inv_cancel_right]
  have a : (v.1.1*g^v.2*T⁻¹).val (T.val z) = v.1.1.val ((g^v.2).val z) := by
    change (v.1.1*g^v.2*T⁻¹*T).val z = (v.1.1*g^v.2).val z
    rw [inv_mul_cancel_right]
  simp only [reads,make,e,a,allows]

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.Truncate
/-! Truncation is based on the record alone. An independent certificate
guarantees its correctness on the indicated subset. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

def raw (g : A n) (l : Look n u) (a : Packet n u m) (x : Fin n) :=
  univ.filter fun y => ∀ i, reads g l (a i) x y

def truncate (g : A n) (l : Look n u) (W : ℝ) (a : Packet n u m) (x : Fin n) :=
  if ((raw g l a x).card:ℝ) ≤ W^8 then raw g l a x else ∅

lemma truncated_width (g : A n) (l : Look n u) (W : ℝ) (a : Packet n u m) (x : Fin n) :
    ((truncate g l W a x).card:ℝ) ≤ W^8 := by
  unfold truncate
  split
  · assumption
  rw [card_empty,Nat.cast_zero]
  positivity

lemma translated (g V X : A n) (l : Look n u) (v : Panel n u m) (x : Fin n) :
    raw g l (encode g V (X,v)) x = movedSet (X⁻¹*V) (options g l v x) := by
  let T := X⁻¹ * V
  ext y
  rw [movedSet,mem_map_equiv,raw,options,mem_filter,mem_filter]
  refine and_congr (by simp) ?_
  change (∀ i, reads g l (make g T (v i)) x y) ↔ agrees g l v x (T.val.symm y)
  exact forall_congr' fun i => by
    simpa only [Equiv.apply_symm_apply] using reads_make g T l (v i) x (T.val.symm y)

lemma correct (g V X : A n) (l : Look n u) (v : Panel n u m)
    (hx : x ∈ certified g F l W v) :
    (X⁻¹).val (V.val x) ∈ truncate g l W (encode g V (X,v)) x := by
  obtain ⟨_,ht,hs⟩ := mem_filter.mp hx
  rw [truncate,translated,moved_card,ite_eq_left hs,movedSet]
  exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.PacketCount
/-! Number of possible records, compared to all uniformly sampled inputs.
The additional choices of training lists and exponents cancel exactly. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

abbrev alphabet (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (u : ℕ) :=
  (pool F u ×ˢ range (n^2)) ×ˢ ball S (4*r) ×ˢ pool (univ : Finset (Fin n)) u

lemma bundled (hr : 0 ≤ r) (powers : ShortPowers S r g (n^2))
    (hv : V ∈ ball S r) (hx : X ∈ ball S r) {v : Trial n u}
    (h : v ∈ draws (ball S r) F u) :
    make g (X⁻¹*V) v ∈ alphabet S r F u := by
  obtain ⟨h,he⟩ := mem_product.mp h
  obtain ⟨hy,hd⟩ := mem_product.mp h
  have hp : g^v.2 ∈ ball S r := by
    rcases (Nat.zero_le v.2).eq_or_lt with e|p
    · rw [← e,pow_zero];exact one_ball _ _
    exact powers _ p (mem_range.mp he).le
  refine mem_product.mpr ⟨mem_product.mpr ⟨hd,he⟩,mem_product.mpr
    ⟨?_,pool_mem.mpr (fun _ => mem_univ _)⟩⟩
  have a := mem_ball_mul hr hr hy hp
  have b := mem_ball_inv (mem_ball_mul hr hr (mem_ball_inv hx) hv)
  exact ball_mono (by linarith : r+r+(r+r) ≤ 4*r)
    (mem_ball_mul (by positivity) (by positivity) a b)

lemma price (hr : 0 ≤ r) (powers : ShortPowers S r g (n^2))
    (hv : V ∈ ball S r) (hp : 0 ≤ H) (F : Finset (Fin n))
    (h : (((ball S (4*r)).card:ℝ) * (n:ℝ)^u)^m * H ≤
        (ball S r).card * ((ball S r).card:ℝ)^m * s) :
    ((((ball S r ×ˢ pool (draws (ball S r) F u) m).image (encode g V)).card:ℝ) * H ≤
      (ball S r ×ˢ pool (draws (ball S r) F u) m).card * s) := by
  have sub : (ball S r ×ˢ pool (draws (ball S r) F u) m).image (encode g V) ⊆
      pool (alphabet S r F u) m := by
    intro z hz
    obtain ⟨⟨X,v⟩,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hv'⟩ := mem_product.mp ha
    exact pool_mem.mpr fun i => bundled hr powers hv hx (pool_mem.mp hv' i)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hp).trans ?_
  simp only [pool_card,draws,alphabet,card_product,card_univ,Fintype.card_fin,card_range,
    Nat.cast_mul,Nat.cast_pow]
  have a := mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (((F.card:ℝ)^u)*(n:ℝ)^2)^m)
  simp only [mul_pow] at a ⊢
  linarith only [a]

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.MakeForecast
/-! Assemble the record and decoder under explicit probabilistic and
cardinality budgets. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

lemma log_price (hn : 1 ≤ n)
    (h : (m:ℝ)*(volume S (4*r) - volume S r + u*log n) + 40*(η*q)*log n ≤ θ*volume S r) :
    (((ball S (4*r)).card:ℝ) * (n:ℝ)^u)^m * exp ((1-θ)*volume S r) ≤
      (ball S r).card * ((ball S r).card:ℝ)^m * (n:ℝ)^(-40*(η*q)) := by
  have a : 0 < ((ball S (4*r)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  have b : 0 < ((ball S r).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  rw [← log_le_log_iff (by positivity) (by positivity)]
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_rpow (by positivity)]
  unfold volume at *
  linarith only [h]

theorem make_forecast (hb : (ball S r).Nonempty) (p : Peak g d) (hr : 0 ≤ r)
    (powers : ShortPowers S r g (n^2))
    (hw : 4 ≤ W) (room : 1 + log (n:ℝ) ≤ W)
    (hu : 1 ≤ u) (hm : 0 < m) (hp : 0 < J)
    (hJ : ∀ D : Block n u, ((listImages S (2*r) D (colour g d)).card:ℝ) ≤ J)
    (cost : log J ≤ (u:ℝ) * log W * t)
    (rep : (n:ℝ)*(2/W)^m ≤ 1) (miss : (m:ℝ)*t ≤ 1/8)
    (pay : (m:ℝ)*(volume S (4*r) - volume S r + u*log n) + 40*(η*q)*log n ≤ θ*volume S r) :
    Nonempty (Forecast (ball S r) (colour g d) ((n:ℝ)^(-40*(η*q)))
      (exp ((1-θ)*volume S r)) (W^8)) := by
  obtain ⟨l,h⟩ := learn hb p.positive hr hu (by linarith : 1 < W) hp hJ cost
  exact ⟨⟨Panel n u m, Packet n u m, _, pool_ready (can_draw hb p.positive u) m,
    certified g (colour g d) l W, encode g, fun _ => truncate g l W,
    fun _ _ => filter_subset _ _, h.often hm hw (p.few room) rep miss,
    fun V _ => recovers g V _, fun _ hv => price hr powers hv (exp_pos _).le _
      (log_price (p.pos.trans_le p.top) pay),
    fun _ _ a _ => truncated_width _ _ _ a,
    fun _ _ _ _ _ _ _ hx => correct _ _ _ _ _ hx⟩⟩

end Decoder
end Babai.Alt
end

noncomputable section -- Babai.Headroom
/-! A single numerical condition funds training, the record alphabet, and
the tail estimates. In this module E denotes the available slack θ log|B|. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt
namespace Decoder
open Classical
variable {n u m d K k q : ℕ} {F : Finset (Fin n)} {B S : Finset (A n)}
  {r W J t ω θ η γ C c H E L Δ s : ℝ} {g X V Y : A n} {x z : Fin n}

structure Funds (m k : ℕ) (ω E Δ L : ℝ) : Prop where
  len : 1 ≤ m
  pos : 1 ≤ k
  rate : 0 < ω
  small : ω ≤ 1
  scale : 1 ≤ L
  growth : 0 ≤ Δ
  slack : 1000*(m:ℝ)^2*(k*L+Δ) ≤ ω*E

def trainLen (m : ℕ) (E L : ℝ) := ⌊E/(4*m*L)⌋₊ + 1

namespace Funds
variable (h : Funds m k ω E Δ L)
include h

lemma reserve : 1000*((m:ℝ)*L+(m:ℝ)*Δ+k*L) ≤ 3*(ω*E) := by
  have hm := Nat.one_le_cast (α:=ℝ) |>.mpr h.len
  have hk := Nat.one_le_cast (α:=ℝ) |>.mpr h.pos
  have hl := zero_le_one.trans h.scale
  have a := le_self_pow₀ (n:=2) hm (by decide)
  have b := one_le_pow₀ (n:=2) hm
  have x := mul_le_mul a (le_mul_of_one_le_left hl hk) hl (sq_nonneg _)
  have y := mul_le_mul_of_nonneg_right a h.growth
  have z := le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hk) hl) b
  linarith only [x,y,z,h.slack,mul_nonneg (sq_nonneg (m:ℝ)) h.growth,
    mul_nonneg (sq_nonneg (m:ℝ)) (mul_nonneg (zero_le_one.trans hk) hl)]

lemma ample : 1000*((m:ℝ)*L+(m:ℝ)*Δ+k*L) ≤ 3*E := by
  have a : 0 ≤ E := nonneg_of_mul_nonneg_right
    (le_trans (mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h.scale)) h.growth)) h.slack) h.rate
  exact h.reserve.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left a h.small) (by norm_num))

lemma tail : Δ ≤ E ∧ (k:ℝ)*L ≤ E := by
  have hl := zero_le_one.trans h.scale
  have hm := Nat.one_le_cast (α:=ℝ) |>.mpr h.len
  have a := le_mul_of_one_le_left h.growth hm
  constructor <;> linarith only [a,h.ample,h.growth,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hl]

lemma length :
    E ≤ 4*m*L*(trainLen m E L) ∧ 4*m*L*(trainLen m E L) ≤ E + 4*m*L := by
  have hl := h.scale
  have hm := h.len
  have hp : 0 < 4*m*L := by positivity
  have he := h.growth.trans h.tail.1
  unfold trainLen
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · rw [mul_comm,← div_le_iff₀ hp]
    exact (Nat.lt_floor_add_one _).le
  have a := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg he hp.le))
  linarith only [a]

lemma affordable (hq : q ≤ k) (he : η ≤ 1) :
    (m:ℝ)*(Δ+trainLen m E L*L)+40*(η*q)*L ≤ E := by
  have hl := zero_le_one.trans h.scale
  have qa : η*q ≤ (k:ℝ) := (mul_le_of_le_one_left (Nat.cast_nonneg q) he).trans
    (Nat.cast_le.mpr hq)
  linarith only [h.ample,h.length.2,mul_le_mul_of_nonneg_right qa hl,h.growth.trans h.tail.1,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h.growth,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hl]

lemma accurate :
    1+2*Δ ≤ trainLen m E L * (ω*L) * (1/(8*(m:ℝ))) := by
  have hl := h.scale
  have hm := h.len
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < 8*(m:ℝ))]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hm)
  have a : 1 ≤ k*L := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr h.pos) hl
  linarith only [h.slack,mul_le_mul_of_nonneg_left h.length.1 h.rate.le,
    mul_le_mul_of_nonneg_left a (sq_nonneg (m:ℝ)),sq_nonneg (m:ℝ),
    mul_nonneg (sq_nonneg (m:ℝ)) h.growth]

end Funds
end Decoder
end Babai.Alt
end

noncomputable section -- Babai.Branch
/-! Fractional moments down the tree of image fibres. Work with all
lists, including repetitions. Refinements of a small fibre stay small. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

def branch (J : Finset (A n)) (i j : Fin n) := J.filter (fun g => g.val i = j)

def fibre (J : Finset (A n)) (y z : Fin h → Fin n) :=
  J.filter (fun g => g.val ∘ y = z)

def potential (H β : ℝ) (J : Finset (A n)) :=
  bit (H ≤ J.card) * ((J.card:ℝ) * (J.card:ℝ)^β)

def total (H β : ℝ) (J : Finset (A n)) (h : ℕ) :=
  ∑ y : Fin h → Fin n, ∑ z : Fin h → Fin n, potential H β (fibre J y z)

lemma branch_sub (J : Finset (A n)) (i j : Fin n) : branch J i j ⊆ J :=
  filter_subset _ _

lemma potential_nn (H β : ℝ) (J : Finset (A n)) : 0 ≤ potential H β J :=
  mul_nonneg (bit_pos _) (by positivity)

lemma next_fibre (J : Finset (A n)) (i j : Fin n) (y z : Fin h → Fin n) :
    fibre J (Fin.cons i y) (Fin.cons j z) = fibre (branch J i j) y z := by
  ext g
  have e : g.val ∘ Fin.cons i y = Fin.cons (g.val i) (g.val ∘ y) := by
    funext a
    cases a using Fin.cases <;> simp
  simp [fibre,branch,e,and_assoc]

lemma sum_cons {X : Type} [Fintype X] (f : (Fin (h+1) → X) → ℝ) :
    ∑ x, f x = ∑ i : X, ∑ y : Fin h → X, f (Fin.cons i y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (h+1) => X)),Fintype.sum_prod_type]
  rfl

lemma total_succ (H β : ℝ) (J : Finset (A n)) (h : ℕ) :
    total H β J (h+1) = ∑ i, ∑ j, total H β (branch J i j) h := by
  unfold total
  rw [sum_cons]
  apply sum_congr rfl
  intro i _
  simp_rw [sum_cons (h:=h),next_fibre]
  rw [sum_comm]

lemma total_zero (H β : ℝ) (J : Finset (A n)) :
    total H β J 0 = potential H β J := by
  have e (y z : Fin 0 → Fin n) : fibre J y z = J :=
    filter_true_of_mem (fun _ _ => funext (fun i => Fin.elim0 i))
  simp only [total,e,Fintype.sum_unique]

def OneStep (B : Finset (A n)) (H β M : ℝ) :=
  ∀ J ⊆ B, H ≤ (J.card:ℝ) →
    ∑ i, ∑ j, potential H β (branch J i j) ≤ M * ((J.card:ℝ) * (J.card:ℝ)^β)

lemma OneStep.step (g : OneStep B H β M) (sub : J ⊆ B) :
    ∑ i, ∑ j, potential H β (branch J i j) ≤ M * potential H β J := by
  by_cases big : H ≤ (J.card:ℝ)
  · unfold potential
    rw [bit_yes big,one_mul]
    exact g _ sub big
  have e (i j : Fin n) : potential H β (branch J i j) = 0 := by
    have q : ¬H ≤ ((branch J i j).card:ℝ) :=
      fun h => big (h.trans (Nat.cast_le.mpr (card_le_card (branch_sub _ _ _))))
    rw [potential,bit_no q,zero_mul]
  simp_rw [e,sum_const_zero]
  rw [potential,bit_no big,zero_mul,mul_zero]

theorem OneStep.iterate (g : OneStep B H β M) (hM : 0 ≤ M) (sub : J ⊆ B) (h : ℕ) :
    total H β J h ≤ M^h * potential H β J := by
  induction h generalizing J with
  | zero => rw [total_zero,pow_zero,one_mul]
  | succ h ih =>
    rw [total_succ,pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.step sub) (pow_nonneg hM _))
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => ih ((branch_sub _ i j).trans sub)

end Tails
end Babai.Alt
end

noncomputable section -- Babai.ListMass
/-! A one-label bound on all lists gives the required fractional moment. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Tails
open Rates Vtlean.NonVN
variable {s w H M τ r t ρ ξ θ σ : ℝ} {i j m : ℕ}
  {J K : Finset (A n)}

def hits (J : Finset (A n)) (D : Fin n → Finset (Fin n)) :=
  ∑ i, ∑ x ∈ J, bit (x.val i ∈ D i)

def AvoidLists (B : Finset (A n)) (H w s : ℝ) :=
  ∀ J ⊆ B, H ≤ (J.card:ℝ) → ∀ D : Fin n → Finset (Fin n),
    (∀ i, ((D i).card:ℝ) ≤ w) → hits J D ≤ (n:ℝ)*J.card*s

lemma branch_cost (i : Fin n) (D : Finset (Fin n)) (J : Finset (A n)) :
    ∑ j ∈ D, ((branch J i j).card:ℝ) = ∑ x ∈ J, bit (x.val i ∈ D) := by
  unfold branch
  simp_rw [← bit_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x.val i ∈ D
  · rw [sum_eq_single_of_mem (x.val i) hx (fun _ _ e => bit_no (Ne.symm e)),
      bit_yes rfl,bit_yes hx]
  rw [bit_no hx]
  exact sum_eq_zero fun _ hj => bit_no (fun e => hx (e.symm ▸ hj))

lemma branch_sum (i : Fin n) (J : Finset (A n)) :
    ∑ j, ((branch J i j).card:ℝ) = J.card := by
  rw [branch_cost]
  simp

def popular (J : Finset (A n)) (τ : ℝ) (i : Fin n) :=
  univ.filter (fun j => (J.card:ℝ)*τ < (branch J i j).card)

lemma width (hj : 0 < (J.card:ℝ)) (ht : 0 < τ) (i : Fin n) :
    ((popular J τ i).card:ℝ) ≤ τ⁻¹ := by
  let D := popular J τ i
  have hit : D.card * ((J.card:ℝ)*τ) ≤ (J.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (s:=D) fun j h => (mem_filter.mp h).2.le).trans ?_
    rw [← branch_sum i J]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  apply (le_of_mul_le_mul_right _ (mul_pos hj ht))
  rw [mul_left_comm τ⁻¹,inv_mul_cancel₀ ht.ne',mul_one]
  exact hit

lemma one_atom (H : ℝ) (ht : 0 ≤ τ) (hb : 0 ≤ β) (i j : Fin n) :
    potential H β (branch J i j) ≤
      ((branch J i j).card:ℝ)*((J.card:ℝ)^β) * (τ^β + bit (j ∈ popular J τ i)) := by
  let b := ((branch J i j).card:ℝ)
  have ub : b ≤ J.card := Nat.cast_le.mpr (card_le_card (branch_sub _ _ _))
  have pos : 0 ≤ b := Nat.cast_nonneg _
  refine (mul_le_of_le_one_left (show 0 ≤ b*b^β by positivity)
    (bit_le (H ≤ (branch J i j).card))).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pos
  by_cases high : (J.card:ℝ)*τ < b
  · have mem : j ∈ popular J τ i := mem_filter.mpr ⟨mem_univ _,high⟩
    rw [bit_yes mem]
    exact (rpow_le_rpow pos ub hb).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
  have low : j ∉ popular J τ i := fun h => high (mem_filter.mp h).2
  rw [bit_no low,add_zero,← mul_rpow (Nat.cast_nonneg _) ht]
  exact rpow_le_rpow pos (not_lt.mp high) hb

lemma row_moment (H : ℝ) (ht : 0 ≤ τ) (hb : 0 ≤ β) (i : Fin n) :
    ∑ j, potential H β (branch J i j) ≤
      ((J.card:ℝ)*τ^β + ∑ x ∈ J, bit (x.val i ∈ popular J τ i)) * (J.card:ℝ)^β := by
  refine (sum_le_sum fun j _ => one_atom (J:=J) H ht hb i j).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← sum_mul]
  rw [branch_sum,← branch_cost,add_mul,mul_right_comm]
  congr 1
  rw [sum_mul]
  symm
  refine Eq.trans ?_ (sum_subset (s₁:=popular J τ i) (subset_univ _) ?_)
  · exact sum_congr rfl fun j hj => by rw [bit_yes hj,mul_one]
  exact fun _ _ hj => by rw [bit_no hj,mul_zero]

theorem AvoidLists.step (h : AvoidLists B H τ⁻¹ s) (hH : 0 < H) (ht : 0 < τ)
    (hb : 0 ≤ β) : OneStep B H β ((n:ℝ)*(τ^β + s)) := by
  intro J hj size
  have q := h J hj size (popular J τ) (width (hH.trans_le size) ht)
  refine (sum_le_sum fun i _ => row_moment (J:=J) H ht.le hb i).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold hits at q
  refine (mul_le_mul_of_nonneg_right (add_le_add_right q _)
    (show 0 ≤ (J.card:ℝ)^β by positivity)).trans_eq ?_
  ring

end Tails
end Babai.Alt
end
