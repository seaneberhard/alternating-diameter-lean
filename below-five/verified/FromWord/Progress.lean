import Formation.Step39

/-!
# Charging promotions by a finite family of affine functions

For each column the table gives a line in the logarithm of the radius.
We maintain all the resulting bounds. The charge for one promotion is
computed with the current line. A line with larger slope might matter
at the new radius, so all crossings include the width of one step.
-/

noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open scoped Classical
namespace Six.WordProgress
open CostSaving CostTrain Training
variable {n : ℕ} {p q t : State} {c d : Price} {ω β : ℝ}

def slope (c : Price) : ℝ := c.a / 10000
def intercept (c : Price) : ℝ := c.b / 10000000000
def edge (c : Price) : ℝ := c.u / 100
def wordPrices : List Price := [
  ⟨⟨90, 1550, 1, 0, 81, 19, 198⟩, 6580, 3948000, 1⟩,
  ⟨⟨91, 1501, 1, 0, 81, 19, 198⟩, 6795, 6100150, 2⟩,
  ⟨⟨92, 1452, 1, 0, 81, 19, 198⟩, 7024, 10682440, 3⟩,
  ⟨⟨93, 1404, 1, 0, 81, 19, 198⟩, 7264, 17884840, 4⟩,
  ⟨⟨94, 1355, 1, 0, 81, 19, 198⟩, 7527, 28407470, 5⟩,
  ⟨⟨95, 1307, 1, 0, 81, 19, 198⟩, 7804, 42260240, 6⟩,
  ⟨⟨96, 1258, 1, 0, 81, 19, 198⟩, 8108, 60503280, 7⟩,
  ⟨⟨97, 1210, 1, 0, 81, 19, 198⟩, 8429, 82976490, 8⟩,
  ⟨⟨98, 1173, 1, 0, 81, 19, 198⟩, 8695, 104259150, 9⟩,
  ⟨⟨99, 1144, 1, 0, 81, 19, 198⟩, 8916, 124151360, 10⟩,
  ⟨⟨100, 1020, 0, 0, 81, 19, 198⟩, 10000, 232562200, 44⟩
  ]

def entry (n : ℕ) (v : Column) := exp (√(log n)) * (n:ℝ)^((v.delta:ℝ)/100 - 0.90)
def Chosen (n : ℕ) (q : State) (v : Column) := v ∈ available ∧ entry n v ≤ q.r

def last : Price := ⟨⟨100, 1020, 0, 0, 81, 19, 198⟩, 10000, 232562200, 44⟩

theorem lastMem : last ∈ wordPrices := by decide
theorem rateBound (hc : c ∈ wordPrices) : 0 ≤ slope c ∧ slope c ≤ 1 := by
  have h : ∀ i ∈ wordPrices, i.a ≤ 10000 := by decide
  have e : (c.a:ℝ) ≤ 10000 := by exact_mod_cast h c hc
  unfold slope
  constructor
  · positivity
  linarith only [e]

theorem entryPrice (hc : c ∈ wordPrices) : slope c * 0.0006 ≤ intercept c := by
  have h : ∀ i ∈ wordPrices, i.a * 600 ≤ i.b := by decide
  have e : (c.a:ℝ)*600 ≤ c.b := by exact_mod_cast h c hc
  unfold slope intercept
  linarith only [e]

theorem priceBound (hc : c ∈ wordPrices) :
    slope c * ((c.v.G:ℝ)/100) ≤ 10.20 ∧ slope c * ((c.v.H:ℝ)/10) ≤ 8.1 := by
  have h : ∀ i ∈ wordPrices, i.a * i.v.G ≤ 10200000 ∧ i.a * i.v.H ≤ 810000 := by
    decide +kernel
  have g : (c.a:ℝ) * c.v.G ≤ 10200000 := by exact_mod_cast (h c hc).1
  have k : (c.a:ℝ) * c.v.H ≤ 810000 := by exact_mod_cast (h c hc).2
  unfold slope
  constructor <;> linarith only [g,k]

theorem changePrice (hc : c ∈ wordPrices) (hd : d ∈ wordPrices) (more : c.a < d.a) :
    (slope d - slope c) * (edge c + 0.00001) ≤ intercept d - intercept c := by
  have h : ∀ i ∈ wordPrices, ∀ j ∈ wordPrices, i.a < j.a →
      j.a * (10000*i.u + 10) + i.b ≤ i.a * (10000*i.u + 10) + j.b := by
    decide +kernel
  have e : (d.a:ℝ) * (10000*c.u + 10) + c.b ≤ (c.a:ℝ) * (10000*c.u + 10) + d.b := by
    exact_mod_cast h c hc d hd more
  unfold slope intercept edge
  linarith only [e]

def Gate (n : ℕ) (ω : ℝ) (q : State) :=
  (n:ℝ)^(2*ω-0.999989) ≤ q.U ∧ √(log n) + 0.00059 * log n ≤ log q.r

def RightEdge (n : ℕ) (q : State) (c : Price) :=
  ∀ d ∈ wordPrices, c.a < d.a → log q.r ≤ √(log n) + edge c * log n

theorem column (hn : Room n) (gate : Gate n ω q) :
    ∃ c ∈ wordPrices, Chosen n q c.v ∧ RightEdge n q c := by
  have pos := hn.pos
  have eq (d : Price) :
      entry n d.v ≤ q.r ↔ √(log n)+((d.v.delta:ℝ)/100-0.90)*log n ≤ log q.r := by
    rw [← log_le_log_iff (by unfold entry;positivity) q.hr,entry,
      log_mul (by positivity) (by positivity),log_exp,log_rpow pos]
  let eligible := wordPrices.toFinset.filter fun i => entry n i.v ≤ q.r
  have has : eligible.Nonempty := by
    have start : ∃ i ∈ wordPrices, i.v.delta = 90 := by decide
    obtain ⟨i,hi,idelta⟩ := start
    refine ⟨i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi,(eq i).mpr ?_⟩⟩
    rw [idelta,show ((90:ℕ):ℝ)/100-0.90=0 by norm_num]
    linarith only [gate.2,log_pos hn.one]
  obtain ⟨i,hi,best⟩ := Finset.exists_max_image eligible Price.a has
  obtain ⟨mem,small⟩ := Finset.mem_filter.mp hi
  have h := List.mem_toFinset.mp mem
  have regular : ∀ l ∈ wordPrices, l.v ∈ available := by decide +kernel
  refine ⟨i,h,⟨regular i h,small⟩,?_⟩
  intro d hd more
  have adj : ∀ j ∈ wordPrices, ∀ l ∈ wordPrices, j.a < l.a →
      ∃ k ∈ wordPrices, j.a < k.a ∧ k.v.delta = j.u + 90 := by decide +kernel
  obtain ⟨k,hk,lk,e⟩ := adj i h d hd more
  apply le_of_not_gt
  intro bad
  apply lk.not_ge
  apply best k
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hk,(eq k).mpr ?_⟩
  rw [e,Nat.cast_add,show ((i.u:ℝ)+((90:ℕ):ℝ))/100-0.90=edge i by unfold edge;push_cast;ring]
  exact bad.le

def Budget (β : ℝ) (n : ℕ) (q : State) :=
  ∀ c ∈ wordPrices, slope c * log q.r + β*log n ≤
    intercept c * log n + 10.20 * log q.U + 8.1 * log q.k

def Paid (β : ℝ) (n : ℕ) (q : State) :=
  M₀*q.r ≤ (n:ℝ)^(0.4643-β:ℝ) ∧
    (q.k ≤ (n:ℝ)^(0.022:ℝ) → M₀*q.r ≤ (n:ℝ)^(0.4474-β:ℝ))

/-- The period bound gives its volume at radius n^(2.735(2ω-1)).
Below that radius we need no growth estimate. Above it we charge
only further increases in log-volume. -/
def Cold (n : ℕ) (ω : ℝ) (q : State) :=
  log q.r ≤ √(log n) + log M₀ + 2.735*(2*ω-1)*log n +
    42 * max 0 (log q.U - (2*ω-1-0.000002)*log n) + 8.1 * log q.k

structure Reach (β : ℝ) (n : ℕ) (ω : ℝ) (p q : State) : Prop where
  one : 1 ≤ q.k
  volume : 1 ≤ q.U
  start : √(log n) ≤ log q.r
  paid : Paid β n q
  phase : Cold n ω q ∧ ¬Gate n ω q ∨ Gate n ω q ∧ Budget β n q

theorem overheads (hn : Room n) :
    0 ≤ log M₀ ∧ 0 ≤ √(log (n:ℝ)) ∧
    √(log (n:ℝ)) + 3*log M₀ ≤ 0.000001*log n :=
  ⟨log_nonneg (by norm_num [M₀]),sqrt_nonneg _,CostSaving.overhead hn.long⟩

theorem pay (hn : Room n)
    (full : log q.r + log M₀ ≤ (0.4643-β)*log n)
    (early : log q.k ≤ 0.022*log n → log q.r + log M₀ ≤ (0.4474-β)*log n) :
    Paid β n q := by
  have hm : 0 < M₀ := by norm_num [M₀]
  have pos := hn.pos
  constructor
  · rw [← log_le_log_iff (mul_pos hm q.hr) (by positivity),log_mul hm.ne' q.hr.ne',log_rpow pos]
    rwa [add_comm]
  intro low
  have bound := log_le_log q.hk low
  rw [log_rpow pos] at bound
  rw [← log_le_log_iff (mul_pos hm q.hr) (by positivity),log_mul hm.ne' q.hr.ne',log_rpow pos,add_comm]
  exact early bound

theorem first (hn : Room n) (ini : Start (log n) p) (lo : 0.5 ≤ ω) (ub : β ≤ 0.17) : Reach β n ω p p := by
  obtain ⟨hm,hs,tiny⟩ := overheads hn
  have l := log_pos hn.one
  have eq : log p.r = √(log n) := by rw [ini.radius,log_exp]
  refine ⟨ini.k,ini.U,eq.ge,pay hn ?_ (fun _ => ?_),.inl ⟨?_,?_⟩⟩
  · linarith only [hm,eq,tiny,l,mul_le_mul_of_nonneg_right ub l.le]
  · linarith only [hm,eq,tiny,l,mul_le_mul_of_nonneg_right ub l.le]
  · unfold Cold
    have pos := mul_nonneg (by linarith only [lo] : 0 ≤ 2*ω-1) l.le
    linarith only [eq,hm,pos,log_nonneg ini.k,
      le_max_left 0 (log p.U - (2*ω-1-0.000002)*log n)]
  intro h
  linarith only [eq,h.2,l]

theorem initialColumn (_hn : Room n) (hq : Reach β n ω p q) :
    Chosen n q initial := by
  refine ⟨List.mem_cons.mpr (.inl rfl),?_⟩
  apply le_trans _ ((le_log_iff_exp_le q.hr).mp hq.start)
  unfold entry
  have ub := _hn.one.le
  exact mul_le_of_le_one_right (by positivity) (rpow_le_one_of_one_le_of_nonpos ub
    (by norm_num [initial]))

theorem logFee {g h : ℝ} (fee : t.r/q.r ≤ (t.U/q.U)^g * (t.k/q.k)^h) :
    log t.r-log q.r ≤ g*(log t.U-log q.U) + h*(log t.k-log q.k) := by
  have bill := log_le_log (div_pos t.hr q.hr) fee
  rw [log_div t.hr.ne' q.hr.ne', log_mul
      (rpow_pos_of_pos (div_pos t.hU q.hU) _).ne'
      (rpow_pos_of_pos (div_pos t.hk q.hk) _).ne',
    log_rpow (div_pos t.hU q.hU), log_rpow (div_pos t.hk q.hk),
    log_div t.hU.ne' q.hU.ne', log_div t.hk.ne' q.hk.ne'] at bill
  exact bill

/-- Before the centralizer argument becomes available, one column is enough.
If the log-volume is too small then its total increase has been small by
the initial credit. If the radius is too small then no fee estimate is needed. -/
theorem nextSlow (hn : Room n) (hq : Reach β n ω p q)
    (credit : (n:ℝ)^(2.735*(2*ω-1)) ≤ q.r → (n:ℝ)^(2*ω-1-0.000002) ≤ q.U)
    (upper : ω ≤ 0.50691) (bank : β*log n ≤ 5*log q.U)
    (cold : Cold n ω q) (gate : ¬Gate n ω q)
    (low : q.U < (n:ℝ)^(0.0241:ℝ)) (lev : q.k ≤ q.U)
    (a : 2 ≤ t.r/q.r) (b : t.r/q.r ≤ M₀) (u : q.U ≤ t.U)
    (k : q.k ≤ t.k)
    (fee : t.r/q.r ≤ (t.U/q.U)^((initial.G:ℝ)/100) * (t.k/q.k)^((initial.H:ℝ)/10)) :
    Reach β n ω p t := by
  obtain ⟨hm,hs,tiny⟩ := overheads hn
  have l := log_pos hn.one
  have np := hn.pos
  have inc : q.r ≤ t.r := by linarith only [(le_div_iff₀ q.hr).mp a,q.hr]
  have small := log_le_log (div_pos t.hr q.hr) b
  rw [log_div t.hr.ne' q.hr.ne'] at small
  have h := log_le_log q.hk (lev.trans low.le)
  rw [log_rpow np] at h
  unfold Cold at cold
  have lim := log_le_log q.hU low.le
  rw [log_rpow hn.pos] at lim
  have bound : log t.r ≤ 0.0006 * log n + 8.1*log q.k + 1.7*log q.U +
      2.735 * max 0 ((2*ω-1)*log n) := by
    by_cases hu : (n:ℝ)^(2*ω-0.999989) ≤ q.U
    · have ub : log q.r ≤ √(log n) + 0.00059 * log n :=
        le_of_not_ge fun he => gate ⟨hu,he⟩
      linarith only [ub,small,hm,tiny,l,log_nonneg hq.one,log_nonneg hq.volume,
        le_max_left 0 ((2*ω-1)*log n)]
    have after := log_le_log q.hU (le_of_not_ge hu)
    rw [log_rpow np] at after
    have pay : max 0 (log q.U - (2*ω-1-0.000002)*log n) ≤ 0.000013 * log n := by
      exact max_le (by linarith only [l]) (by linarith only [after])
    linarith only [cold,l,tiny,hm,small,pay,log_le_log q.hk lev,log_nonneg hq.volume,
      le_max_right 0 ((2*ω-1)*log n)]
  have cap : max 0 ((2*ω-1)*log n) ≤ 0.01382*log n :=
    max_le (by linarith only [l])
      (mul_le_mul_of_nonneg_right (by linarith only [upper]) l.le)
  refine ⟨hq.one.trans k,hq.volume.trans u,hq.start.trans (log_le_log q.hr inc),
    pay hn ?_ ?_,?_⟩
  · linarith only [bound,l,h,lim,tiny,hm,hs,cap,bank]
  · intro he
    linarith only [bound,l,he,log_le_log q.hk k,lim,tiny,hm,hs,cap,bank]
  by_cases ready : Gate n ω t
  · refine .inr ⟨ready,?_⟩
    intro c hc
    have earned := log_le_log (by positivity) ready.1
    rw [log_rpow np] at earned
    have ok : max 0 ((2*ω-1)*log n) ≤ log t.U :=
      max_le (log_nonneg (hq.volume.trans u)) (by linarith only [earned,l])
    have e : log t.r - 8.1*log t.k - 4.435*log t.U ≤ 0.0006*log n :=
      by linarith only [bound,ok,log_le_log q.hk k,log_le_log q.hU u]
    have s := rateBound hc
    have r := mul_le_mul_of_nonneg_left e s.1
    linarith only [r,bank,log_le_log q.hU u,mul_le_mul_of_nonneg_right (entryPrice hc) l.le,
      mul_le_mul_of_nonneg_right s.2 (log_nonneg (hq.one.trans k)),
      mul_le_mul_of_nonneg_right s.2 (log_nonneg (hq.volume.trans u)),log_nonneg (hq.volume.trans u)]
  refine .inl ⟨?_,ready⟩
  have charge := logFee fee
  rw [show (initial.G:ℝ)/100=42 by norm_num [initial],
    show (initial.H:ℝ)/10=8.1 by norm_num [initial]] at charge
  unfold Cold
  by_cases reached : (n:ℝ)^(2.735*(2*ω-1)) ≤ q.r
  · have before := log_le_log (by positivity) (credit reached)
    rw [log_rpow np] at before
    rw [max_eq_right (sub_nonneg.mpr before)] at cold
    linarith only [cold,charge,le_max_right 0 (log t.U - (2*ω-1-0.000002)*log n)]
  have short := log_le_log q.hr (le_of_not_ge reached)
  rw [log_rpow np] at short
  linarith only [short,small,hs,log_nonneg (hq.one.trans k),
    le_max_left 0 (log t.U - (2*ω-1-0.000002)*log n)]

structure Quick (n : ℕ) (c : Price) (q t : State) : Prop where
  double : 2 ≤ t.r/q.r
  step : log t.r - log q.r ≤ 0.000001*log n
  volume : q.U ≤ t.U
  level : q.k ≤ t.k
  cost : slope c*(log t.r - log q.r) ≤
    10.20*(log t.U-log q.U) + 8.1*(log t.k-log q.k)

theorem Quick.short (hn : Room n) (hc : c ∈ wordPrices)
    (a : 2 ≤ t.r/q.r) (b : t.r/q.r ≤ M₀) (u : q.U ≤ t.U)
    (k : q.k ≤ t.k)
    (fee : t.r/q.r ≤ (t.U/q.U)^((c.v.G:ℝ)/100) * (t.k/q.k)^((c.v.H:ℝ)/10)) :
    Quick n c q t := by
  have small := log_le_log (div_pos t.hr q.hr) b
  rw [log_div t.hr.ne' q.hr.ne'] at small
  obtain ⟨hm,hs,tiny⟩ := overheads hn
  refine ⟨a,by linarith only [small,hm,hs,tiny],u,k,?_⟩
  refine (mul_le_mul_of_nonneg_left (logFee fee) (rateBound hc).1).trans ?_
  rw [mul_add,← mul_assoc,← mul_assoc (slope c) _ (log t.k - log q.k)]
  exact add_le_add (mul_le_mul_of_nonneg_right (priceBound hc).1
      (sub_nonneg.mpr (log_le_log q.hU u)))
    (mul_le_mul_of_nonneg_right (priceBound hc).2 (sub_nonneg.mpr (log_le_log q.hk k)))

theorem nextFast (hn : Room n) (hq : Reach β n ω p q) (hc : c ∈ wordPrices)
    (right : RightEdge n q c) (gate : Gate n ω q) (budget : Budget β n q)
    (low : q.U < (n:ℝ)^(0.0241:ℝ)) (lev : q.k ≤ q.U)
    (move : Quick n c q t) : Reach β n ω p t := by
  have lim := log_le_log q.hU low.le
  rw [log_rpow hn.pos] at lim
  have upr := (le_div_iff₀ q.hr).mp move.double
  have longer : q.r ≤ t.r := by linarith only [upr,q.hr]
  have mono := log_le_log q.hr longer
  have neu : Gate n ω t := ⟨gate.1.trans move.volume,gate.2.trans mono⟩
  have bound := budget last lastMem
  rw [show slope last = 1 by norm_num [slope,last],one_mul,
    show intercept last = 0.02325622 by norm_num [intercept,last]] at bound
  obtain ⟨hm,hs,tiny⟩ := overheads hn
  have l := log_pos hn.one
  refine ⟨hq.one.trans move.level,hq.volume.trans move.volume,hq.start.trans mono,
    pay hn ?_ ?_,.inr ⟨neu,?_⟩⟩
  · linarith only [l,log_le_log q.hk lev,bound,lim,move.step,tiny,hm,hs]
  · intro h
    linarith only [l,log_le_log q.hk move.level,h,bound,lim,move.step,tiny,hm,hs]
  intro d hd
  rcases le_or_gt d.a c.a with smaller|more
  · have e : slope d ≤ slope c :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr smaller) (by norm_num)
    have pay := (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr mono)).trans move.cost
    linarith only [budget d hd,pay]
  have edgeLimit : log t.r ≤ (edge c + 0.00001)*log n :=
    by linarith only [right d hd more,move.step,tiny,hm,l]
  have e : slope c ≤ slope d :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr more.le) (by norm_num)
  have ok := (mul_le_mul_of_nonneg_left edgeLimit (sub_nonneg.mpr e)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (changePrice hc hd more) l.le :
      (slope d - slope c) * ((edge c + 0.00001)*log n) ≤
      (intercept d - intercept c) * log n)
  linarith only [ok,budget c hc,move.cost]
end Six.WordProgress
end

#print axioms Six.WordProgress.column
#print axioms Six.WordProgress.first
#print axioms Six.WordProgress.nextSlow
#print axioms Six.WordProgress.Quick.short
#print axioms Six.WordProgress.nextFast
