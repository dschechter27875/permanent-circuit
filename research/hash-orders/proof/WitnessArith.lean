import Permanent.Data

/-! Computable witness checker. No optimizer or previously computed
acceptance result is imported. Proofs of soundness are in companion files. -/
namespace Permanent.Exact
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def gridN : Nat := 10^18

structure Fr where
  a : Int
  d : Int
  pos : 0 < d

def whole (i : Int) : Fr := ⟨i,1,by decide⟩
def plus (x y : Fr) : Fr := ⟨x.a*y.d + y.a*x.d,x.d*y.d,Int.mul_pos x.pos y.pos⟩
def minus (x y : Fr) : Fr := ⟨x.a*y.d - y.a*x.d,x.d*y.d,Int.mul_pos x.pos y.pos⟩
def times (x y : Fr) : Fr := ⟨x.a*y.a,x.d*y.d,Int.mul_pos x.pos y.pos⟩
def power (x : Fr) (n : Nat) : Fr := ⟨x.a^n,x.d^n,Int.pow_pos x.pos⟩
def leq (x y : Fr) : Bool := decide (x.a*y.d ≤ y.a*x.d)
def posPart (x : Fr) := if x.a < 0 then whole 0 else x
def invSize (a : Nat) : Fr := ⟨1,(a:Int)+1,by omega⟩
def fracG (a : Int) : Fr := ⟨a,gridN,by decide⟩
def logU (a d : Int) : Fr := ⟨logHi a d,Q,by decide⟩
def midpoint (a b : Fr) := times (plus a b) ⟨1,2,by decide⟩
def tangent (b x : Fr) : Nat → Fr
  | 0 => whole 1
  | n+1 => times (plus b (times (whole ((n:Nat)+1)) (minus x b))) (power b n)

structure Prices where
  j : Fr
  l : Fr
  h : Fr
  b : Fr
  v : Fr
  w : Fr
  t : Fr

def prices (r : Row) : Prices :=
  ⟨logU (S+r.x) S,logU S r.x,logU (S+r.w) S,logU S r.w,
   logU (S+r.z) S,logU (S+r.y) S,logU (S*S) (r.z*r.y)⟩

def ratio (a b : Int) : Bool :=
  ratioOK (a,b) && decide (a ≤ b*2^128) && decide (b ≤ a*2^128)

def legal (r : Row) : Bool :=
  decide (0 < r.x ∧ r.x ≤ S ∧ 0 < r.w ∧ 0 < r.z ∧ 0 < r.y ∧ r.z*r.y ≤ S*S) &&
  ratio (S+r.x) S && ratio S r.x && ratio (S+r.w) S && ratio S r.w &&
  ratio (S+r.z) S && ratio (S+r.y) S && ratio (S*S) (r.z*r.y)

structure Dual where
  b : Nat
  ps : List (Nat × Nat)
  deriving Inhabited

structure Span where
  mode : Nat
  lo : Nat
  hi : Nat
  r : Row
  left : Dual
  right : Dual
  deriving Inhabited

structure Record where
  cut : Nat
  tier : Nat
  pivot : Nat
  scale : Nat
  weight : Nat
  values : Array Int
  spans : List Span
  deriving Inhabited

abbrev Book := Array Record
def entry (c : Book) (i : Nat) : Record := c[i]?.getD default
def U (c : Book) (i a : Nat) : Int := ((entry c i).values[a]?).getD 0

def fY (v : Record) (s : Span) (t : Nat) : Fr :=
  minus (whole 1) (fracG (if s.mode = 2 then v.pivot else t : Nat))
def fX (v : Record) (s : Span) (t : Nat) : Fr :=
  if s.mode = 2 then minus (fracG v.pivot) (fracG t) else
  if s.mode = 1 then fracG t else whole 0
def midY (v : Record) (s : Span) := midpoint (fY v s s.lo) (fY v s s.hi)
def midZ (v : Record) (s : Span) :=
  midpoint (plus (fY v s s.lo) (fX v s s.lo)) (plus (fY v s s.hi) (fX v s s.hi))

def approx (p : Prices) (v : Record) (s : Span) (t a : Nat) : Fr :=
  let y := fY v s t
  let x := fX v s t
  let first := a+1 ≤ v.tier
  let second := v.tier < a+1 ∧ a+1 ≤ v.cut
  let base := plus (plus (times y p.j) (times x p.h)) p.w
  let ordinary := fun _ : Unit => times p.l (minus y (tangent (midY v s) y (a+1)))
  let extra := if v.cut < a+1 then
      plus (plus (times x p.b) (times (minus (whole 1) y) p.v)) (times (invSize a) p.t)
    else whole 0
  let core := plus (plus base (if first then times x p.b else whole 0)) extra
  let f := if first then ordinary () else whole 0
  let g := if second then
      if s.mode = 2 then times (posPart (plus (times y p.l) (times x p.b)))
        (minus (whole 1) (tangent (midZ v s) (plus y x) a))
      else if s.mode = 1 then whole 0 else ordinary ()
    else whole 0
  plus (plus core f) g

def prior (c : Book) (a : Nat) (ps : List (Nat × Nat)) :=
  (ps.map fun z => (z.2:Int)*U c z.1 a).sum
def residual (c : Book) (i a : Nat) (d : Dual) :=
  ((entry c i).scale:Int)*U c i a - prior c a d.ps
def boundTest (c : Book) (i : Nat) (s : Span) (p : Prices) (t : Nat) (d : Dual) (a : Nat) :=
  leq (times (whole d.b)
    (minus (times (whole gridN) (approx p (entry c i) s t a)) (whole 944517640000000000)))
    (whole (residual c i a d))

def dualOK (c : Book) (i : Nat) (s : Span) (p : Prices) (t : Nat) (d : Dual) :=
  decide (0 < d.b) && d.ps.all (fun z => decide (z.1 < i)) &&
  (List.range 86).all (boundTest c i s p t d)
def fits (v : Record) (s : Span) : Bool :=
  decide (s.lo < s.hi ∧ s.hi ≤ gridN/2 ∧ (s.mode = 2 → s.hi ≤ v.pivot ∧ S ≤ s.r.w) ∧
    (s.mode = 2 → s.lo = 0 → v.tier = 0 → s.r.x*s.r.w ≤ S*S))
def spanOK (c : Book) (i : Nat) (s : Span) :=
  let p := prices s.r
  fits (entry c i) s && legal s.r &&
    dualOK c i s p s.lo s.left && dualOK c i s p s.hi s.right

def chain (last : Nat) : Nat → List Span → Bool
  | x,[] => decide (x = last)
  | x,s::ss => decide (x = s.lo) && chain last s.hi ss
def portion (v : Record) (m : Nat) := v.spans.filter fun s => decide (s.mode = m)
def cover (v : Record) : Bool :=
  decide (v.tier < v.cut ∧ v.cut ≤ 85 ∧ v.pivot < gridN/2 ∧ 0 < v.scale) &&
  chain (gridN/2) v.pivot (portion v 0) &&
  (decide (v.tier = 0) || chain v.pivot 0 (portion v 1)) &&
  chain v.pivot 0 (portion v 2)
def checkRow (c : Book) (i : Nat) :=
  cover (entry c i) && (entry c i).spans.all (spanOK c i)
def finalScore (c : Book) (a : Nat) : Int :=
  ((List.range 272).map fun i => ((entry c i).weight:Int) * U c i a).sum
def accept (c : Book) :=
  (List.range 272).all (checkRow c) &&
  (List.range 86).all (fun a => decide (finalScore c a < 0))

def pairs : List Nat → List (Nat × Nat)
  | i::v::xs => (i,v)::pairs xs
  | _ => []
def parseSpan (s : String) : Span :=
  match ((s.splitOn ",").map (fun v => v.toNat?.getD 0) : List Nat) with
  | m::l::h::x::w::z::y::a::u::rest =>
    let row : Row := ⟨0,0,0,0,0,x,z,y,w,0,[]⟩
    let t := rest.drop (2*u)
    ⟨m,l*10^6,h*10^6,row,⟨a,pairs (rest.take (2*u))⟩,⟨t.headD 0,pairs (t.drop 2)⟩⟩
  | _ => default
def parseRec (s : String) : Record :=
  let t := s.splitOn "\n"
  match ((t.headD "").splitOn ",").map (fun v => v.toInt?.getD 0) with
  | c::k::r::d::w::vals =>
    ⟨c.toNat,k.toNat,r.toNat*10^6,d.toNat,w.toNat,vals.toArray,t.tail.map parseSpan⟩
  | _ => default
def readBook (s : String) : Book := ((s.splitOn "\n\n").map parseRec).toArray
end Permanent.Exact
