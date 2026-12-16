import Std

/-! Self-contained integer interpretation of the optimized 14242-interval
    certificate for the model in Permanent_Review.pdf. No Python values apart from the input CSV are read.
    Q, S and den are scale factors. T is the rounded log of 1/(zy).
    This file defines the arithmetic. It does not postulate real log estimates. -/
namespace Permanent

def Q : Int := 10^12
def S : Int := 10^22
def den : Int := 24*Q
def target : Int := 944632900000

def up (p q : Int) : Int := -((-p)/q)

def logLow (p q : Int) : Int :=
  (List.range 20).foldl (fun acc i =>
    let k : Nat := 2*i+1
    acc + (2*Q*(p-q)^k)/((k : Int)*(p+q)^k)) 0

def norm (p q : Int) : Int × Int × Int :=
  let u := p.toNat.log2
  let v := q.toNat.log2
  let x := p*2^(v-u)
  let y := q*2^(u-v)
  let k := (u : Int) - v
  if x < y then (x*2, y, k-1) else (x, y, k)

def logHi (p q : Int) : Int :=
  let (x,y,k) := norm p q
  k*Q + up ((logLow x y + 21)*Q) (logLow 2 1)

structure Row where
  id : Nat
  cut : Nat
  early : Int
  lo : Int
  hi : Int
  x : Int
  z : Int
  y : Int
  w : Int
  b : Int
  multipliers : List Nat
  deriving Inhabited, Repr, DecidableEq

def parse (s : String) : Option Row := do
  let i::c::r::l::h::x::z::y::w::b::coeff ← (s.splitOn ",").mapM String.toNat? | none
  return ⟨i,c,r,l,h,x,z,y,w,b,coeff⟩

def source : String := include_str "../schedule.csv"
def lines : List String := ((source.trim.splitOn "\n").drop 1)
def raw : List (List Row) := (lines.filterMap parse).splitBy (fun a b => a.id == b.id)

def ratioOK (pq : Int × Int) : Bool :=
  let (x,y,_) := norm pq.1 pq.2
  0 < pq.1 && 0 < pq.2 && y ≤ x && x ≤ 2*y

def rowOK (r : Row) : Bool :=
  1 ≤ r.cut && r.cut ≤ 85 && 0 ≤ r.early && 2*r.early ≤ Q &&
  0 ≤ r.lo && r.lo < r.hi && 2*r.hi ≤ Q &&
  (r.hi ≤ r.early || (r.early ≤ r.lo && r.w == S)) &&
  0 < r.x && r.x ≤ S && S ≤ r.w && 0 < r.z && 0 < r.y &&
  r.z*r.y ≤ S*S && 0 < r.b &&
  [(S+r.x,S), (S,r.x), (S+r.z,S), (S+r.y,S),
   (S*S,r.z*r.y), (S+r.w,S), (S,r.w)].all ratioOK

def linked (r : Row) (last : Int) : List Row → Bool
  | [] => 2*last == Q
  | h :: t => r.id == h.id && r.cut == h.cut && r.early == h.early &&
      last == h.lo && rowOK h && linked r h.hi t

def checkCSV : Bool :=
  lines.length == 14242 && (lines.filterMap parse).length == 14242 && raw.length == 54 &&
  raw.flatten.length == 14242 && (raw.map (fun g => (g.headD default).id)) == List.range' 1 54 &&
  raw.all fun g => linked (g.headD default) 0 g

/-- One endpoint of the interval. t denotes 1-s,
    t₀ is its segment midpoint, both at scale den. -/
structure Point where
  row : Row
  cut : Nat
  early : Bool
  t : Int
  t₀ : Int
  base : Int
  mult : Int
  deferred : Int
  T : Int
  L : Int
  b : Int
  deriving Inhabited, Repr

def expand (r : Row) : List Point :=
  let J := logHi (S+r.x) S
  let L := logHi S r.x
  let W := logHi (S+r.y) S
  let V := logHi (S+r.z) S
  let T := logHi (S*S) (r.z*r.y)
  let H := logHi (S+r.w) S
  let B := min 0 (logHi S r.w)
  let early := decide (r.hi ≤ r.early)
  let width := 12*(r.hi - r.lo)
  (List.range 1).flatMap fun (i : Nat) =>
    let l := (Q-r.hi)*24 + 2*(i:Int)*width
    [l, l+2*width].map fun t =>
      let tail := if early then den-r.early*24 else t
      let base := tail*J + (t-tail)*H + den*W
      let mult := max 0 (tail*L + (t-tail)*B)
      let defer := base + (den-tail)*V + (t-tail)*B
      ⟨r,r.cut,early,t,l+width,base,mult,defer,T,L,r.b⟩

abbrev Strategy := List Point
def schedules : List Strategy := raw.map (fun g => g.flatMap expand)

def valid (p : Point) : Bool :=
  0 < p.b && 0 ≤ p.T && 1 ≤ p.cut && p.cut ≤ 85 && 0 ≤ p.L &&
  0 ≤ p.mult && den ≤ 2*p.t && p.t ≤ den && den ≤ 2*p.t₀ && p.t₀ ≤ den

def tangent (p : Point) (a : Nat) : Int :=
  if a = 1 then 0 else
    den^(a-1) - (p.t₀ + ((a-1:Nat):Int)*(p.t-p.t₀))*p.t₀^(a-2)

/-- Endpoint bound in units of 10⁻¹². Ceiling twice in the deferred case
    gives ceil((a*deferred+den*T)/(den*a)), for a>0. -/
def bound (p : Point) (a : Nat) : Int :=
  if p.cut < a then up (p.deferred + up (den*p.T) a) den
  else
    let d := den^(a-1)
    if p.early then
      up (p.base*d+p.mult*tangent p a) (den*d)
    else
      up (p.base*d+p.L*(p.t*d-(p.t₀+(a:Int)*(p.t-p.t₀))*p.t₀^(a-1))) (den*d)

def margin (p : Point) (a : Nat) : Int := p.b * (bound p a - target)

def top (s : Strategy) (a : Nat) : Int :=
  s.foldl (fun m p => max m (margin p a)) (-(10^60))

/-- The first 29 schedules provide necessary inequalities when they all fail.
A prefix of the available inequalities is enough. An omitted coefficient is zero. -/
def boost : List Nat → List Int → Int
  | k::ks, v::vs => (k:Int)*v + boost ks vs
  | _, _ => 0

def initial := schedules.take 29
def finalRows := schedules.drop 29
def basis (a : Nat) : List Int := initial.map (fun s => top s a)
def lifted (v : List Int) (s : Strategy) (a : Nat) : Int :=
  s.foldl (fun m p => max m (margin p a + boost p.row.multipliers v)) (-(10^100))

def total (a : Nat) : Int :=
  let v := basis a
  (finalRows.map (fun s => lifted v s a)).sum
def sizes : List Nat := List.range' 1 86
def report : List Int := sizes.map total
def reported : Int := -4768033371126556997162948166394252575314516

def validation : Bool :=
  checkCSV && schedules.flatten.length == 28484 &&
  schedules.all (fun s => !s.isEmpty && s.all valid) &&
  report.all (fun v => decide (v < 0)) && report.max? == some reported

end Permanent
