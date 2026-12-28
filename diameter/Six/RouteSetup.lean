import Six.RouteTriple
import Six.RouteBatch
import Six.RouteSigned
import Six.RoutePrices
import Six.RoutePick
import Six.RouteConj
import Six.BlockStopLayer

/-! The four simultaneous estimates on the two independent conjugators.
Paper.tex 1889–1914, 2380–2391 and 2664–2673. -/

noncomputable section
namespace Six.RouteSetup
open Babai.Alt Finset Real RouteRec RouteLeaf RouteTriple RouteSigned RouteBatch
  RouteLate NestLoss NestSigned NestChain Diameter250
open scoped Classical

variable {n k i m h : ℕ}

def conj (w σ : A n) := σ⁻¹*w*σ

def trial (A B : Babai.Alt.A n) (i : ℕ) :=
  signed A B i (RoutePrices.blocks n)
def path (A B : Babai.Alt.A n) (i : ℕ) := three (batch (trial A B i) 400)
def domain (A B : Babai.Alt.A n) (i : ℕ) :=
  Finset.univ.filter fun a => (path A B i).failure a ≤ eta n
def fresh (A B : Babai.Alt.A n) (i : ℕ) :=
  (domain A B i).filter fun a => a ∈ pins A.val B.val (i+1)
def oneHS (A B : Babai.Alt.A n) (i : ℕ) :=
  ∑ x, ∑ t, ((trial A B i).row x t - 1/(n:ℝ))^2
def twoHS (A B : Babai.Alt.A n) (i : ℕ) :=
  ∑ x : Pair (Fin n), ∑ t : Pair (Fin n),
    ((trial A B i).joint x.1.1 x.1.2 t.1.1 t.1.2 - 1/((n:ℝ)*((n:ℝ)-1)))^2
def loss (A B : Babai.Alt.A n) (i : ℕ) := ∑ a, (path A B i).failure a

structure Selected (A B : Babai.Alt.A n) (m h : ℕ) : Prop where
  one : ∀ i ≤ h, oneHS A B i ≤ (n:ℝ)^(-0.016:ℝ)
  two : ∀ i ≤ h, twoHS A B i ≤ (n:ℝ)^(-0.016:ℝ)
  avg : ∀ i ≤ h, loss A B i ≤ (n:ℝ)*(eta n)^2
  supply : ∀ i < h, m ≤ (fresh A B i).card

def across (w : A n) (a : A n → A n → ℕ → ℝ) (j : A n × A n) :=
  a (conj w j.1) (conj w j.2)

def scant (m h : ℕ) (A B : Babai.Alt.A n) (i : ℕ) :=
  if i < h ∧ (fresh A B i).card < m then (2:ℝ) else 0

structure Estimates (w : A n) (P : _root_.Law (A n)) (m h : ℕ) : Prop where
  one : ∀ i ≤ h, (RouteConj.law P).mean (fun j => across w oneHS j i) ≤
    (n:ℝ)^(-0.016:ℝ) / (log (n:ℝ))^2
  two : ∀ i ≤ h, (RouteConj.law P).mean (fun j => across w twoHS j i) ≤
    (n:ℝ)^(-0.016:ℝ) / (log (n:ℝ))^2
  avg : ∀ i ≤ h, (RouteConj.law P).mean (fun j => across w loss j i) ≤
    ((n:ℝ)*(eta n)^2) / (log (n:ℝ))^2
  supply : ∀ i < h, (RouteConj.law P).mean (fun j => across w (scant m h) j i) ≤
    1 / (log (n:ℝ))^2

end Six.RouteSetup
