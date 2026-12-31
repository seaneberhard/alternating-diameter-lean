import Ten.ReachFromZero
import Mathlib.Analysis.Complex.ExponentialBounds

section
/-!
# One-sided logarithm certificates from fixed-point integer squaring
-/
open Equiv Finset Real Filter Ten.Three Ten.TreeWeights
open scoped Classical
noncomputable section
namespace Ten.Passage
namespace Tables
open Asym

variable {q k n m j S D X Y : ℕ} {x y a b : ℝ}
/-- There are no transcendental operations in the certificate checker. -/
def ladder (D : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => ladder D k (a*a/D)

theorem divUpper (m : ℕ) (p : 0 < D) :
    ((m/D:ℕ):ℝ) ≤ (m:ℝ)/D := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < D)]
  exact_mod_cast Nat.div_mul_le_self m D

theorem ladderSound (p : 0 < D) (k : ℕ) (h : (X:ℝ) ≤ D * exp x) :
    (ladder D k X:ℝ) ≤ D * exp ((2:ℝ)^k*x) := by
  induction k generalizing X x with
  | zero => simpa [ladder] using h
  | succ k ih =>
    have t : ((X*X/D:ℕ):ℝ) ≤ D * exp (x+x) := by
      apply (divUpper _ p).trans
      rw [div_le_iff₀ (by positivity : (0:ℝ)<D),Nat.cast_mul,exp_add]
      exact (mul_self_le_mul_self (by positivity) h).trans_eq (by ring)
    rw [ladder,show (2:ℝ)^(k+1)*x = (2:ℝ)^k*(x+x) by ring]
    exact ih t

def stamp (D k S q : ℕ) :=
  ladder D k (D + D*(q*6931471803)/(2^k*(S*10000000000)))

theorem stampBound (p : 0 < D) (s : 0 < S) (k q : ℕ) :
    (stamp D k S q:ℝ) ≤ D*exp ((q:ℝ)/S*log 2) := by
  let y := (q:ℝ)/S*log 2
  have low : (0.6931471803:ℝ) ≤ log 2 := log_two_gt_d9.le
  have e : ((D*(q*6931471803)/(2^k*(S*10000000000)):ℕ):ℝ) ≤
      (D:ℝ)*(y/2^k) := by
    apply (divUpper _ (by positivity)).trans
    push_cast
    have h := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) q)
    unfold y
    field_simp
    linarith only [h]
  have h : ((D+D*(q*6931471803)/(2^k*(S*10000000000)):ℕ):ℝ) ≤ D * exp (y/2^k) := by
    rw [Nat.cast_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _))
    rwa [mul_add,mul_one,add_comm,add_le_add_iff_right]
  have r := ladderSound p k h
  rwa [mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] at r

theorem stampSound (p : 0 < D) (s : 0 < S) {Y : ℕ} (den : 0 < Y)
    (test : D*X ≤ stamp D k S q * Y) (hx : 0 < x) (fit : x*(Y:ℝ) ≤ X) :
    log x ≤ (q:ℝ)/S*log 2 := by
  apply (log_le_iff_le_exp hx).mpr
  have t : (D:ℝ)*X ≤ stamp D k S q*(Y:ℝ) := by exact_mod_cast test
  have b := mul_le_mul_of_nonneg_right (stampBound p s k q) (Nat.cast_nonneg Y)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<Y)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<D)
  rw [← mul_assoc _ (exp _) _]
  exact (mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg _)).trans (t.trans b)


end Tables

end Ten.Passage
end

/-!
## Integer upper bounds for the routing weights
-/
open Equiv Finset Real Filter Ten.Three Ten.TreeWeights
open scoped Classical
noncomputable section
namespace Ten.Passage
namespace Tables
open Asym

variable {q k n m j S D X Y : ℕ} {x y a b : ℝ}
def den : ℕ := 10000000000000
def ceilingTwo : ℕ := 14142135623731
def ceilingThree : ℕ := 17320508075689

def firstPart (j : ℕ) := 2^((j+1)/2)
def tailPart (j : ℕ) := 2^(j/2)-1
def routeNum (j : ℕ) := (firstPart j * den + tailPart j * ceilingTwo)*ceilingThree

theorem routeFormula (j : ℕ) : f j = firstPart j + (tailPart j:ℝ)*d := by
  unfold firstPart tailPart
  rw [Nat.cast_sub (one_le_pow₀ (by decide))]
  push_cast
  generalize q : j / 2 = n
  have h : j = 2*n ∨ j = 2*n+1 := by omega
  rcases h with e|e
  · rw [e,show (2*n+1)/2=n by omega,f,pow_mul,d2]
    ring
  rw [e,show (2*n+1+1)/2=n+1 by omega,f,pow_succ d,pow_mul d,d2,pow_succ]
  have v := congrArg (fun t : ℝ => (2:ℝ)^n*t) d2
  linarith only [v]

theorem ceilTwo : d*den ≤ (ceilingTwo:ℝ) := by
  unfold den ceilingTwo
  push_cast
  nlinarith only [d2,d_pos]

theorem ceilThree : √3*den ≤ (ceilingThree:ℝ) := by
  unfold den ceilingThree
  push_cast
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg (3:ℝ)]

theorem ceilingSound (j : ℕ) :
    f j*√3*((den^2:ℕ):ℝ) ≤ routeNum j := by
  unfold routeNum
  push_cast
  have a : f j*den ≤ firstPart j*(den:ℝ)+tailPart j*(ceilingTwo:ℝ) := by
    rw [routeFormula,add_mul,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ceilTwo (Nat.cast_nonneg _))
  rw [show f j*√3*(den:ℝ)^2 = f j*den*(√3*den) by ring]
  exact mul_le_mul a ceilThree (by positivity) (by positivity)

def units : ℕ := 1000000000000
def precision : ℕ := 2^112
def ticks (q : ℕ) := stamp precision 49 units q
def validates (q X Y : ℕ) := decide (precision*X ≤ ticks q*Y)

theorem valid {z : ℝ} (a : validates q X Y = true)
    (p : 0 < Y) (e : 0 < z) (u : z*(Y:ℝ) ≤ X) :
    log z ≤ (q:ℝ)/units*log 2 :=
  stampSound (k:=49) (D:=precision) (by decide) (by decide) p (of_decide_eq_true a) e u

theorem routePrice (a : validates q (routeNum j) (den^2) = true) :
    log (f j*√3) ≤ (q:ℝ)/units*log 2 :=
  valid a (by decide) (mul_pos (zero_lt_one.trans_le (f_ge _)) (by positivity))
    (ceilingSound _)

theorem errPrice (a : validates q (j+1) 1 = true) :
    log (bErr j*1) ≤ (q:ℝ)/units*log 2 :=
  valid a (by decide) (by unfold bErr; positivity) (by simp [bErr])


end Tables

end Ten.Passage
end

#print axioms Ten.Passage.Tables.ladderSound
#print axioms Ten.Passage.Tables.stampBound
#print axioms Ten.Passage.Tables.stampSound
#print axioms Ten.Passage.Tables.routeFormula
#print axioms Ten.Passage.Tables.ceilingSound
#print axioms Ten.Passage.Tables.routePrice
#print axioms Ten.Passage.Tables.errPrice
end

section
/-!
# Integer tests for a finite probability distribution
-/
open Equiv Finset Real Filter Ten.Three Ten.TreeWeights
open scoped Classical
noncomputable section
namespace Ten.Passage
namespace Tables
open Asym

variable {q k n m j S D X Y : ℕ} {x y a b : ℝ}
structure Cell where
  mass : ℕ
  logMass : ℕ
  route : ℕ
  error : ℕ

def Cell.test (j : ℕ) (a : Cell) :=
  decide (0 < a.mass) && validates a.logMass a.mass 1 &&
  validates a.route (routeNum j) (den^2) && validates a.error (j+1) 1

def allRows : ℕ → List Cell → Bool
  | _, [] => true
  | j, a::l => a.test j && allRows (j+1) l

def mass (l : List Cell) := (l.map Cell.mass).sum
def tally (l : List Cell) (c : Cell → ℕ) := (l.map fun a => a.mass*c a).sum
def radix : ℕ := 2^80

def accepts (l : List Cell) (e W B : ℕ) : Bool :=
  allRows 0 l && decide (0 < e) && decide (mass l = radix) &&
  decide (radix*units*units+e*tally l Cell.logMass < e*80*radix*units) &&
  decide (radix*units*units+e*tally l Cell.route ≤ W*radix*units) &&
  decide (e*tally l Cell.error ≤ B*radix*units)

theorem passAt {l : List Cell} (h : allRows j l = true) (i : Fin l.length) :
    (l.get i).test (j+i.val) = true := by
  induction l generalizing j with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    rw [allRows,Bool.and_eq_true] at h
    cases i using Fin.cases with
    | zero => exact h.1
    | succ k =>
      have y := ih h.2 k
      rw [show j+1+k.val=j+(k.val+1) by omega] at y
      exact y

theorem Cell.sound {a : Cell} (h : a.test j = true) :
    0 < (a.mass:ℝ) ∧ log a.mass ≤ (a.logMass:ℝ)/units*log 2 ∧
    log (f j*√3) ≤ (a.route:ℝ)/units*log 2 ∧
    log (bErr j*1) ≤ (a.error:ℝ)/units*log 2 := by
  simp only [Cell.test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨p,q⟩,s⟩,t⟩ := h
  exact ⟨by positivity,valid q (by decide) (by positivity) (by simp),
    routePrice s,errPrice t⟩

theorem Cell.here {l : List Cell} (h : allRows 0 l = true) (i : Fin l.length) :
    (l.get i).test i.val = true := by simpa only [zero_add] using passAt h i

theorem convertSum (l : List Cell) (c : Cell → ℕ) :
    ((l.map c).sum : ℝ) = ∑ i, (c (l.get i):ℝ) := by
  have e : (l.map c).sum = ∑ i, c (l.get i) := by
    rw [← List.sum_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]
  exact_mod_cast e


end Tables

end Ten.Passage
end

/-!
## Weighted sums of the cell bounds
-/
open Equiv Finset Real Filter Ten.Three Ten.TreeWeights
open scoped Classical
noncomputable section
namespace Ten.Passage
namespace Tables
open Asym

variable {q k n m j S D X Y : ℕ} {x y a b : ℝ}
variable {l : List Cell} {e W B : ℕ}
theorem radixPos : 0 < (radix:ℝ) := by unfold radix; positivity
theorem unitsPos : 0 < (units:ℝ) := by unfold units; norm_num

def distribution (l : List Cell) (m : mass l = radix) : Law (Fin l.length) where
  w i := ((l.get i).mass:ℝ)/radix
  nn i := by positivity
  total := by
    rw [← Finset.sum_div,← convertSum l Cell.mass,show (l.map Cell.mass).sum = radix from m]
    exact div_self radixPos.ne'

theorem positive (h : allRows 0 l = true) (m : mass l = radix) (i) :
    0 < (distribution l m).w i :=
  div_pos (Cell.sound (Cell.here h i)).1 radixPos

def avg (l : List Cell) (c : Cell → ℕ) := (tally l c:ℝ)/((radix:ℝ)*units)

theorem weighted (m : mass l = radix) (c : Cell → ℕ) (f : Fin l.length → ℝ)
    (le : ∀ i, f i ≤ (c (l.get i):ℝ)/units*log 2) :
    mean (distribution l m) f ≤ avg l c * log 2 := by
  refine (meanLe (distribution l m) le).trans (le_of_eq ?_)
  unfold mean avg tally
  rw [convertSum,Finset.sum_div,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  change ((l.get i).mass:ℝ)/radix*_ = _
  rw [Nat.cast_mul]
  ring

theorem entropyBound (h : allRows 0 l = true) (m : mass l = radix) :
    (80-avg l Cell.logMass)*log 2 ≤ Sample.entropy (distribution l m) := by
  let p := distribution l m
  have e := weighted m Cell.logMass (fun i => log (l.get i).mass)
    (fun i => (Cell.sound (Cell.here h i)).2.1)
  have r : log (radix:ℝ) = 80*log 2 := by
    unfold radix
    rw [Nat.cast_pow,log_pow]
    norm_num
  have a : (fun i => log (l.get i).mass) =
      (fun i => Sample.information p i + log radix) := by
    ext i
    change log (l.get i).mass = log (((l.get i).mass:ℝ)/radix) + _
    rw [log_div (Cell.sound (Cell.here h i)).1.ne' radixPos.ne',sub_add_cancel]
  rw [a,meanAdd,Markers.meanConst,r] at e
  change _ ≤ -mean p (Sample.information p)
  change mean p (Sample.information p) + _ ≤ _ at e
  linarith only [e]

theorem radiusBound {J : ℕ} (a : Cell) (t : List Cell) (len : t.length = J)
    (h : allRows 0 (a::t) = true) (m : mass (a::t) = radix) :
    ∃ p : Law (Fin (J+1)), (∀ i, 0 < p.w i) ∧
      (80-avg (a::t) Cell.logMass)*log 2 ≤ Sample.entropy p ∧
      Sample.radius p (√3) ≤ avg (a::t) Cell.route*log 2 ∧
      Sample.errors p ≤ avg (a::t) Cell.error*log 2 := by
  subst J
  refine ⟨distribution (a::t) m,positive h m,entropyBound h m,?_,?_⟩
  · exact weighted m Cell.route (Sample.logCost _ f (√3))
      (fun i => (Cell.sound (Cell.here h i)).2.2.1)
  exact weighted m Cell.error (Sample.logCost _ bErr 1)
    (fun i => (Cell.sound (Cell.here h i)).2.2.2)


end Tables

end Ten.Passage
end

/-!
## The connection between the integer checks and the three alphabet inequalities
-/
open Equiv Finset Real Filter Ten.Three Ten.TreeWeights
open scoped Classical
noncomputable section
namespace Ten.Passage
namespace Tables
open Asym

variable {q k n m j S D X Y : ℕ} {x y a b : ℝ}
variable {l : List Cell} {e W B : ℕ}
def scaled (x : ℕ) := (x:ℝ)/units
def Available (e W B : ℝ) := ∃ (J : ℕ) (p : Law (Fin (J+1))), Alphabet p e W B

theorem scores (h : accepts l e W B = true) : allRows 0 l = true ∧
    mass l = radix ∧ 0 < scaled e ∧ 1 < scaled e * (80 - avg l Cell.logMass) ∧
    1+scaled e*avg l Cell.route ≤ scaled W ∧ scaled e*avg l Cell.error ≤ scaled B := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩ := h
  have r := radixPos
  have u := unitsPos
  refine ⟨a,c,div_pos (by positivity) u,?_,?_,?_⟩
  · have t : (radix:ℝ)*units*units + e*(tally l Cell.logMass:ℝ) <
        (e:ℝ)*80*radix*units := by exact_mod_cast d
    unfold scaled avg
    field_simp
    linarith only [t]
  · have t : (radix:ℝ)*units*units + e*(tally l Cell.route:ℝ) ≤
        (W:ℝ)*radix*units := by exact_mod_cast f
    unfold scaled avg
    field_simp
    linarith only [t]
  · have t : (e:ℝ)*tally l Cell.error ≤ (B:ℝ)*radix*units := by exact_mod_cast g
    unfold scaled avg
    field_simp
    linarith only [t]

theorem costBound (h : 0 < x) (le : a ≤ b*log 2) : x/log 2 * a ≤ x*b := by
  have l := log_pos (by norm_num : (1:ℝ)<2)
  refine (mul_le_mul_of_nonneg_left le (div_pos h l).le).trans_eq ?_
  field_simp

theorem sound (h : accepts l e W B = true) : Available (scaled e) (scaled W) (scaled B) := by
  obtain ⟨all,t,pos,e₁,e₂,e₃⟩ := scores h
  have lg := log_pos (by norm_num : (1:ℝ) < 2)
  cases l with
  | nil => simp [mass,radix] at t
  | cons a l =>
    obtain ⟨p,hp,ent,rad,er⟩ := radiusBound a l rfl all t
    refine ⟨_,p,hp,pos,?_,(add_le_add le_rfl (costBound pos rad)).trans e₂,
      (costBound pos er).trans e₃⟩
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left ent pos.le)
    rw [← mul_assoc]
    exact lt_mul_of_one_lt_left lg e₁

theorem specialize {s w b : ℝ} (h : accepts l e W B = true) (a : scaled e = s)
    (t : scaled W = w) (u : scaled B = b) : Available s w b := by
  simpa only [a,t,u] using sound h


end Tables

end Ten.Passage
end

#print axioms Ten.Passage.Tables.passAt
#print axioms Ten.Passage.Tables.Cell.sound
#print axioms Ten.Passage.Tables.convertSum
#print axioms Ten.Passage.Tables.weighted
#print axioms Ten.Passage.Tables.entropyBound
#print axioms Ten.Passage.Tables.radiusBound
#print axioms Ten.Passage.Tables.scores
#print axioms Ten.Passage.Tables.sound
#print axioms Ten.Passage.Tables.specialize
end

section
/-!
# The integer probability and logarithm certificate for the initial moves
-/
open Equiv Finset Real Filter Ten.Three Ten.TreeWeights
open scoped Classical
noncomputable section
namespace Ten.Passage
namespace Tables
open Asym

variable {q k n m j S D X Y : ℕ} {x y a b : ℝ}
def a28127 : List Cell :=
  [⟨295312977550822527150244, 77966590968859, 792481250658, 1⟩,
   ⟨198027238447537943740416, 77390045096643, 1792481251033, 1000000000376⟩,
   ⟨145484253688650025402368, 76945209224509, 2564034554486, 1584962501316⟩,
   ⟨111523331835257937723392, 76561691779582, 3229233047012, 2000000000751⟩,
   ⟨87524220029453281001472, 76212100416267, 3835587858127, 2321928095759⟩,
   ⟨69674302917504418185216, 75883044779406, 4406324121869, 2584962501691⟩,
   ⟨55970908249529490866176, 75567095274649, 4954328227181, 2807354923111⟩,
   ⟨45232987280538622492672, 75259793393446, 5487333311645, 3000000001126⟩,
   ⟨36703174459872352665600, 74958322962887, 6010223935271, 3169925002632⟩,
   ⟨29864357099787362762752, 74660842780250, 6526193604093, 3321928096134⟩,
   ⟨24346294183526374834176, 74366120307849, 7037380114507, 3459431619935⟩,
   ⟨19874226905865917562880, 74073316856921, 7545238144801, 3584962502066⟩,
   ⟨16238710528130332753920, 73781855191775, 8050768891444, 3700439719529⟩,
   ⟨13276885186664770568192, 73491334839118, 8554666962293, 3807354923486⟩,
   ⟨10860257284097306525696, 73201476396582, 9057416971639, 3906890597074⟩,
   ⟨8886369554214922747904, 72912084159411, 9559358362993, 4000000001501⟩,
   ⟨7272899527648210845696, 72623020666026, 10060729558978, 4087462842784⟩,
   ⟨5953339441704170684416, 72334189174656, 10561698355039, 4169925003007⟩,
   ⟨4873747423471767388160, 72045521506593, 11062383004921, 4247927515037⟩,
   ⟨3990251129205283618816, 71756969565860, 11562866929524, 4321928096509⟩,
   ⟨3267097207753184116736, 71468499400160, 12063209018003, 4392317424426⟩,
   ⟨2675107764683576180736, 71180087029890, 12563450862194, 4459431620310⟩,
   ⟨2190447282634485661696, 70891715513046, 13063621847450, 4523561957754⟩,
   ⟨1793630676324087234560, 70603372876883, 13563742740110, 4584962502441⟩,
   ⟨1468721279010271657984, 70315050658917, 14063828218070, 4643856191517⟩,
   ⟨1202680021633635188736, 70026742877036, 14563888657114, 4700439719904⟩,
   ⟨984835917206304980992, 69738445302126, 15063931392499, 4754887503947⟩,
   ⟨806454433639217364992, 69450154944195, 15563961610270, 4807354923861⟩,
   ⟨660385189650173919232, 69161869689218, 16063982977134, 4857980996950⟩,
   ⟨540774123422292574208, 68873588042464, 16563998085652, 4906890597449⟩,
   ⟨442828177113054904320, 68585308947054, 17064008768947, 4954196312245⟩,
   ⟨362622823772251488256, 68297031655690, 17564016323185, 5000000001876⟩,
   ⟨296944583442608029696, 68008755639964, 18064021664868, 5044394121251⟩,
   ⟨243162137033628647424, 67720480526244, 18564025442052, 5087462843159⟩,
   ⟨199120826995745390592, 67432206050336, 19064028112973, 5129283018869⟩,
   ⟨163056290842837483520, 67143932025426, 19564030001652, 5169925003382⟩,
   ⟨133523751691975442432, 66855658319420, 20064031337202, 5209453367583⟩,
   ⟨109340123956071497728, 66567384838912, 20564032281634, 5247927515412⟩,
   ⟨89536609603676176384, 66279111517855, 21064032949502, 5285402220845⟩,
   ⟨73319882910212341760, 65990838309547, 21564033421811, 5321928096884⟩,
   ⟨60040306985462988800, 65702565180965, 22064033755838, 5357552006628⟩,
   ⟨49165907809549033472, 65414292108757, 22564033992087, 5392317424802⟩,
   ⟨40261062591064440832, 65126019076412, 23064034159194, 5426264756738⟩,
   ⟨32969048368039170048, 64837746072254, 23564034277412, 5459431620685⟩,
   ⟨26997751558401736704, 64549473088027, 24064034361059, 5491853098390⟩,
   ⟨22107965877357170688, 64261200117894, 24564034420262, 5523561958129⟩,
   ⟨18103809776651433984, 63972927157727, 25064034462180, 5554588853761⟩,
   ⟨14824879495844096000, 63684654204606, 25564034491875, 5584962502816⟩,
   ⟨12139823359656624128, 63396381256469, 26064034512927, 5614709846221⟩,
   ⟨9941079899158945792, 63108108311854, 26564034527868, 5643856191892⟩,
   ⟨8140569002061675520, 62819835369731, 27064034538488, 5672425344099⟩,
   ⟨6666163478261147648, 62531562429370, 27564034546053, 5700439720279⟩,
   ⟨5458799691522628608, 62243289490255, 28064034551457, 5727920456712⟩,
   ⟨4470111509796654080, 61955016552020, 28564034555333, 5754887504322⟩,
   ⟨3660492791057098752, 61666743614408, 29064034558128, 5781359715693⟩,
   ⟨2997510788736681984, 61378470677237, 29564034560160, 5807354924236⟩,
   ⟨2454606918632287744, 61090197740377, 30064034561652, 5832890016353⟩,
   ⟨2010032840768013056, 60801924803737, 30564034562761, 5857980997325⟩,
   ⟨1645979236322379008, 60513651867253, 31064034563601, 5882643051568⟩,
   ⟨1347862378992770816, 60225378930879, 31564034564249, 5906890597824⟩,
   ⟨1103739921325636352, 59937105994583, 32064034564763, 5930737339788⟩,
   ⟨903832492813380864, 59648833058342, 32564034565181, 5954196312620⟩,
   ⟨740131945310220544, 59360560122140, 33064034565532, 5977279925742⟩,
   ⟨606080552353243904, 59072287185965, 33564034565834, 6000000002251⟩,
   ⟨496308311340086912, 58784014249810, 34064034566103, 6022367815287⟩,
   ⟨406417825074898496, 58495741313669, 34564034566349, 6044394121626⟩,
   ⟨332808145190503040, 58207468377537, 35064034566577, 6066089192733⟩,
   ⟨272530520739977792, 57919195441412, 35564034566793, 6087462843534⟩,
   ⟨223170273349347744, 57630922505292, 36064034567001, 6108524459070⟩,
   ⟨182750066934559744, 57342649569176, 36564034567203, 6129283019244⟩,
   ⟨149650697036886560, 57054376633062, 37064034567401, 6149747121811⟩,
   ⟨122546226654309088, 56766103696950, 37564034567596, 6169925003757⟩,
   ⟨100350870156791584, 56477830760838, 38064034567788, 6189824561202⟩,
   ⟨82175497493191456, 56189557824728, 38564034567979, 6209453367958⟩,
   ⟨67292016279535384, 55901284888619, 39064034568169, 6228818692832⟩,
   ⟨55104204940673288, 55613011952510, 39564034568359, 6247927515787⟩,
   ⟨45123828501893240, 55324739016401, 40064034568548, 6266786543046⟩,
   ⟨36951080246249120, 55036466080292, 40564034568736, 6285402221220⟩,
   ⟨30258565744429224, 54748193144184, 41064034568924, 6303780750542⟩,
   ⟨24778187668896476, 54459920208075, 41564034569112, 6321928097259⟩,
   ⟨20290406007367312, 54171647271967, 42064034569300, 6339850005263⟩,
   ⟨16615443447489172, 53883374335859, 42564034569488, 6357552007003⟩,
   ⟨13606083626738562, 53595101399750, 43064034569675, 6375039433738⟩,
   ⟨11141773750599578, 53306828463642, 43564034569863, 6392317425177⟩,
   ⟨9123795334139668, 53018555527534, 44064034570051, 6409390938542⟩,
   ⟨7471309610356244, 52730282591426, 44564034570238, 6426264757113⟩,
   ⟨6118119187190816, 52442009655318, 45064034570426, 6442943498265⟩,
   ⟨5010016227514869, 52153736719210, 45564034570613, 6459431621060⟩,
   ⟨4102610922081005, 51865463783101, 46064034570801, 6475733433395⟩,
   ⟨3359553265624316, 51577190846993, 46564034570989, 6491853098765⟩,
   ⟨2751076901740909, 51288917910885, 47064034571176, 6507794642640⟩,
   ⟨2252806704014531, 51000644974777, 47564034571364, 6523561958504⟩,
   ⟨1844782325947057, 50712372038669, 48064034571551, 6539158813561⟩,
   ⟨1510658603803890, 50424099102561, 48564034571739, 6554588854136⟩,
   ⟨1237050781086144, 50135826166453, 49064034571926, 6569855610795⟩,
   ⟨1012998324791919, 49847553230344, 49564034572114, 6584962503191⟩,
   ⟨829525854330935, 49559280294236, 50064034572301, 6599912844663⟩,
   ⟨679283594219974, 49271007358128, 50564034572489, 6614709846596⟩,
   ⟨556252947352167, 48982734422020, 51064034572676, 6629356622566⟩,
   ⟨455505394316608, 48694461485912, 51564034572864, 6643856192267⟩,
   ⟨373005060448100, 48406188549804, 52064034573052, 6658211485249⟩,
   ⟨305447041584723, 48117915613696, 52564034573239, 6672425344474⟩,
   ⟨250125011979137, 47829642677588, 53064034573427, 6686500529691⟩,
   ⟨204822810831547, 47541369741479, 53564034573614, 6700439720654⟩,
   ⟨167725664478668, 47253096805371, 54064034573802, 6714245520185⟩,
   ⟨137347487863290, 46964823869263, 54564034573989, 6727920457087⟩,
   ⟨112471353033487, 46676550933155, 55064034574177, 6741466988930⟩,
   ⟨92100739882294, 46388277997047, 55564034574364, 6754887504697⟩,
   ⟨75419616267445, 46100005060939, 56064034574552, 6768184327316⟩,
   ⟨61759748349450, 45811732124831, 56564034574739, 6781359716068⟩,
   ⟨50573931623593, 45523459188723, 57064034574927, 6794415868899⟩,
   ⟨41414070300218, 45235186252614, 57564034575115, 6807354924611⟩,
   ⟨33913226909005, 44946913316506, 58064034575302, 6820178964973⟩,
   ⟨27770923047271, 44658640380398, 58564034575490, 6832890016728⟩,
   ⟨22741102430824, 44370367444290, 59064034575677, 6845490053512⟩,
   ⟨18622274055815, 44082094508182, 59564034575865, 6857980997700⟩,
   ⟨15249440613742, 43793821572074, 60064034576052, 6870364722160⟩,
   ⟨12487488817696, 43505548635966, 60564034576240, 6882643051944⟩,
   ⟨10225776861057, 43217275699858, 61064034576427, 6894817765894⟩,
   ⟨8373702186140, 42929002763750, 61564034576615, 6906890598199⟩,
   ⟨6857072010753, 42640729827641, 62064034576802, 6918863239870⟩,
   ⟨5615131218600, 42352456891533, 62564034576990, 6930737340163⟩,
   ⟨4598128552924, 42064183955425, 63064034577178, 6942514507943⟩,
   ⟨3765323616869, 41775911019317, 63564034577365, 6954196312995⟩,
   ⟨3083354842425, 41487638083209, 64064034577553, 6965784287275⟩,
   ⟨2524903049956, 41199365147100, 64564034577740, 6977279926117⟩,
   ⟨2067597061474, 40911092210993, 65064034577928, 6988684689394⟩,
   ⟨1693117527301, 40622819274885, 65564034578115, 7000000002626⟩,
   ⟨1386463066072, 40334546338776, 66064034578303, 7011227258053⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem a28127ok : accepts a28127 281270000000 1965362800000 490000000000 = true := by decide +kernel


end Tables

end Ten.Passage
end

/-!
## A numerical theorem from height zero with no remaining alphabet hypothesis
-/
open Equiv Finset Real Filter Ten.Three Ten.TreeWeights
open scoped Classical
noncomputable section
namespace Ten.Passage
namespace Tables
open Asym

variable {q k n m j S D X Y : ℕ} {x y a b : ℝ}
variable {l : List Cell} {e W B : ℕ}
theorem pilot : Seed.Pilot :=
  specialize a28127ok (by norm_num [scaled,units]) (by norm_num [scaled,units])
    (by norm_num [scaled,units])

universe v

theorem initial {β P y : ℝ} (pos : 0 < y) (hy : y ≤ 0.28) (f : 1+y < 2*β)
    (sp : 0.159 ≤ P) (up : P ≤ 1/3) : Seed.Gain.{v} β P y (2.734494*y) :=
  Seed.fromZero pilot pos hy f sp up


end Tables

end Ten.Passage
end

#print axioms Ten.Passage.Tables.a28127ok
#print axioms Ten.Passage.Tables.pilot
#print axioms Ten.Passage.Tables.initial
end

section
/-!
# Certifying a reusable finite list of routing alphabets
-/
open Equiv Finset Real Filter Ten.Three Ten.TreeWeights
open scoped Classical
noncomputable section
namespace Ten.Passage
namespace Tables
open Asym

variable {q k n m j S D X Y : ℕ} {x y a b : ℝ}

universe v
def costs : List (ℕ × ℕ) :=
  [(792481250658,1),(1792481251033,1000000000376),(2564034554486,1584962501316),
   (3229233047012,2000000000751),(3835587858127,2321928095759),(4406324121869,2584962501691),
   (4954328227181,2807354923111),(5487333311645,3000000001126),(6010223935271,3169925002632),
   (6526193604093,3321928096134),(7037380114507,3459431619935),(7545238144801,3584962502066),
   (8050768891444,3700439719529),(8554666962293,3807354923486),(9057416971639,3906890597074),
   (9559358362993,4000000001501),(10060729558978,4087462842784),(10561698355039,4169925003007),
   (11062383004921,4247927515037),(11562866929524,4321928096509),(12063209018003,4392317424426),
   (12563450862194,4459431620310),(13063621847450,4523561957754),(13563742740110,4584962502441),
   (14063828218070,4643856191517),(14563888657114,4700439719904),(15063931392499,4754887503947),
   (15563961610270,4807354923861),(16063982977134,4857980996950),(16563998085652,4906890597449),
   (17064008768947,4954196312245),(17564016323185,5000000001876),(18064021664868,5044394121251),
   (18564025442052,5087462843159),(19064028112973,5129283018869),(19564030001652,5169925003382),
   (20064031337202,5209453367583),(20564032281634,5247927515412),(21064032949502,5285402220845),
   (21564033421811,5321928096884),(22064033755838,5357552006628),(22564033992087,5392317424802),
   (23064034159194,5426264756738),(23564034277412,5459431620685),(24064034361059,5491853098390),
   (24564034420262,5523561958129),(25064034462180,5554588853761),(25564034491875,5584962502816),
   (26064034512927,5614709846221),(26564034527868,5643856191892),(27064034538488,5672425344099),
   (27564034546053,5700439720279),(28064034551457,5727920456712),(28564034555333,5754887504322),
   (29064034558128,5781359715693),(29564034560160,5807354924236),(30064034561652,5832890016353),
   (30564034562761,5857980997325),(31064034563601,5882643051568),(31564034564249,5906890597824),
   (32064034564763,5930737339788),(32564034565181,5954196312620),(33064034565532,5977279925742),
   (33564034565834,6000000002251),(34064034566103,6022367815287),(34564034566349,6044394121626),
   (35064034566577,6066089192733),(35564034566793,6087462843534),(36064034567001,6108524459070),
   (36564034567203,6129283019244),(37064034567401,6149747121811),(37564034567596,6169925003757),
   (38064034567788,6189824561202),(38564034567979,6209453367958),(39064034568169,6228818692832),
   (39564034568359,6247927515787),(40064034568548,6266786543046),(40564034568736,6285402221220),
   (41064034568924,6303780750542),(41564034569112,6321928097259),(42064034569300,6339850005263),
   (42564034569488,6357552007003),(43064034569675,6375039433738),(43564034569863,6392317425177),
   (44064034570051,6409390938542),(44564034570238,6426264757113),(45064034570426,6442943498265),
   (45564034570613,6459431621060),(46064034570801,6475733433395),(46564034570989,6491853098765),
   (47064034571176,6507794642640),(47564034571364,6523561958504),(48064034571551,6539158813561),
   (48564034571739,6554588854136),(49064034571926,6569855610795),(49564034572114,6584962503191),
   (50064034572301,6599912844663),(50564034572489,6614709846596),(51064034572676,6629356622566),
   (51564034572864,6643856192267),(52064034573052,6658211485249),(52564034573239,6672425344474),
   (53064034573427,6686500529691),(53564034573614,6700439720654),(54064034573802,6714245520185),
   (54564034573989,6727920457087),(55064034574177,6741466988930),(55564034574364,6754887504697),
   (56064034574552,6768184327316),(56564034574739,6781359716068),(57064034574927,6794415868899),
   (57564034575115,6807354924611),(58064034575302,6820178964973),(58564034575490,6832890016728),
   (59064034575677,6845490053512),(59564034575865,6857980997700),(60064034576052,6870364722160),
   (60564034576240,6882643051944),(61064034576427,6894817765894),(61564034576615,6906890598199),
   (62064034576802,6918863239870),(62564034576990,6930737340163),(63064034577178,6942514507943),
   (63564034577365,6954196312995),(64064034577553,6965784287275),(64564034577740,6977279926117),
   (65064034577928,6988684689394),(65564034578115,7000000002626),(66064034578303,7011227258053)]

def cells (w : List (ℕ × ℕ)) : List Cell :=
  List.zipWith (fun p c => ⟨p.1,p.2,c.1,c.2⟩) w costs

structure Offer where
  e : ℕ
  W : ℕ
  B : ℕ
  deriving DecidableEq

def Offer.ok (x : Offer) := Available (scaled x.e) (scaled x.W) (scaled x.B)
def Covered (xs : List Offer) := ∀ x ∈ xs, x.ok

theorem nil : Covered [] := by simp [Covered]

theorem cons {x : Offer} {xs : List Offer} (h : x.ok) (t : Covered xs) :
    Covered (x::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|k
  · exact h
  exact t y k

theorem append {xs ys : List Offer} (a : Covered xs) (b : Covered ys) :
    Covered (xs++ys) := by
  intro y h
  rcases List.mem_append.mp h with e|e
  · exact a y e
  exact b y e

theorem Offer.transfer {c : Offer} (h : c.ok) {u β P a y : ℝ}
    (m : Move u β P a (scaled c.e) y (scaled c.B)) :
    Future.{v} u β P y (a/2+scaled c.W*(y-a)) := by
  obtain ⟨_,_,q⟩ := h
  exact q.transfer m


end Tables

end Ten.Passage
end

#print axioms Ten.Passage.Tables.cons
#print axioms Ten.Passage.Tables.append
#print axioms Ten.Passage.Tables.Offer.transfer
end
