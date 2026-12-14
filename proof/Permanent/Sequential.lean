import Permanent.Data

/-! A third, standalone integer calculation. This module recomputes every cap from
the price and multiplier data. It uses Data.logHi at 10^12 and rounds each fee
up at 10^18. There is no imported cap, optimizer or Python arithmetic. -/
namespace Permanent.Sequential
set_option maxHeartbeats 1500000
abbrev Vec := Array Int
def D : Int := 944524933000000000
def unit : Int := 10^15
def zeros : Vec := Array.replicate 86 0
def numbers (s : String) : Option (List Nat) := (s.splitOn ",").mapM String.toNat?
def src : String := include_str "../batches.txt"

def addVec (v w : Vec) (b : Int) : Vec := Id.run do
  let mut z := v
  for i in [:86] do z := z.set! i (z[i]! + b*w[i]!)
  return z

def joinMax (top v : Vec) : Vec := Id.run do
  if top.isEmpty then return v
  let mut z := top
  for i in [:86] do z := z.set! i (max z[i]! v[i]!)
  return z

structure Cost where
  cut : Nat
  k : Nat
  e : Int
  lo : Int
  hi : Int
  mode : Nat
  J : Int
  L : Int
  H : Int
  B : Int
  V : Int
  Y : Int
  T : Int

def price (c k : Nat) (r l h : Int) (mode : Nat) (x w z y : Int) : Option Cost := do
  guard (0 < c && c ≤ 85 && k < c && 0 ≤ r && 2*r ≤ Q &&
    0 ≤ l && l < h && 2*h ≤ Q && 0 < x && x ≤ S && 0 < w && 0 < z && 0 < y &&
    z*y ≤ S*S && (mode != 2 || w ≥ S))
  guard ([(S+x,S),(S,x),(S+w,S),(S,w),(S+z,S),(S+y,S),(S*S,z*y)].all ratioOK)
  let b := logHi S w
  let L := logHi S x
  let T := logHi (S*S) (z*y)
  guard (L ≥ 0 && T ≥ 0)
  return ⟨c,k,r,l,h,mode,logHi (S+x) S,L,logHi (S+w) S,if w ≥ S then min 0 b else b,
    logHi (S+z) S,logHi (S+y) S,T⟩

/-- Integer upper scores, with D already subtracted. -/
def endpoint (p : Cost) (s : Int) : Option Vec := do
  let r := if p.mode == 2 then p.e else s
  let e := if p.mode == 2 then p.e-s else if p.mode == 1 then s else 0
  let v := (Q-r)*p.J+e*p.H+Q*p.Y
  let d := v+e*p.B+r*p.V
  let K := max 0 ((Q-r)*p.L+e*p.B)
  let mid := 2*Q-p.lo-p.hi
  let change := 2*(Q-s)-mid
  let mut fees : Vec := #[]
  for a in [1:87] do
    let mut u := v
    let mut den : Int := 1
    if a > p.cut then
      den := a
      u := d*a + Q*p.T
    else if p.mode == 2 then
      if a ≤ p.k then
        den := Q^(a-1)
        u := (v+e*p.B)*den + (Q-r)*p.L*(den-(Q-r)^(a-1))
      else
        den := (2*Q)^(a-1)
        let tangent := if a == 1 then 0 else den-(mid+((a:Int)-1)*change)*mid^(a-2)
        guard (tangent ≥ 0)
        u := v*den + K*tangent
    else if p.mode == 0 || a ≤ p.k then
      den := (2*Q)^a
      let tangent := (Q-s)*den - Q*(mid+(a:Int)*change)*mid^(a-1)
      guard (tangent ≥ 0)
      u := (v+e*p.B)*den + p.L*tangent
    fees := fees.push (up (u*10^6) (den*Q) - D)
  return fees

/-- The seed file uses unnormalized earlier rows; normalize only at the end. -/
def initial (normalizers : List Nat) : Option (Array Vec) := do
  guard (checkCSV && normalizers.length == 54 && normalizers.all (· > 0))
  let mut rows : Array Vec := #[]
  for batch in raw do
    let mut top := #[]
    for a in batch do
      let m := if a.hi ≤ a.early then 2 else 0
      let p ← price a.cut 0 a.early a.lo a.hi m a.x a.w a.z a.y
      let x ← endpoint p p.lo
      let y ← endpoint p p.hi
      let mut val := (joinMax x y).map (fun t => t*a.b)
      for b in a.multipliers, i in [:29] do
        if b > 0 then
          guard (i < rows.size)
          val := addVec val rows[i]! b
      top := joinMax top val
    guard (top.size == 86)
    rows := rows.push top
  let mut out := #[]
  for v in rows, n in normalizers do out := out.push (v.map (fun t => up t n))
  return out

def weigh (rows : Array Vec) (fees : Vec) (s : String) : Option Vec := do
  let b::pairs ← numbers s | none
  guard (b > 0 && pairs.length % 2 == 0)
  let mut val := fees.map (fun t => t*(b:Int))
  let ps := pairs.toArray
  for j in [0:ps.size:2] do
    let i := ps[j]!
    guard (i < rows.size)
    val := addVec val rows[i]! ps[j+1]!
  return val

def advance (rows : Array Vec) (chunk : String) : Option (Vec × Nat) := do
  let header::rest := chunk.splitOn "\n" | none
  let [c,k,r] ← numbers header | none
  guard (k == 0 || r > 0)
  let mut pos := #[r,0,0]
  let mut top := #[]
  for line in rest do
    let [a,left,right] := line.splitOn " " | none
    let [mode,l,h,x,w,z,y] ← numbers a | none
    guard (mode < 3 && pos[mode]! == l && (mode != 1 || k > 0) && (mode == 0 || h ≤ r))
    pos := pos.set! mode h
    let p ← price c k r l h mode x w z y
    let t ← weigh rows (← endpoint p p.lo) left
    let u ← weigh rows (← endpoint p p.hi) right
    top := joinMax top (joinMax t u)
  guard (2*pos[0]! == Q && pos[1]! == (if k == 0 then 0 else r) &&
    pos[2]! == r && top.size == 86)
  return (top.map (fun t => up t unit),rest.length)

def audit : Option Int := do
  let normalizers::weights::chunks := src.trim.splitOn "\n\n" | none
  let mut rows ← initial (← numbers normalizers)
  let mut count := 0
  for block in chunks do
    let (v,n) ← advance rows block
    count := count + n
    rows := rows.push v
  let w ← numbers weights
  guard (rows.size == 326 && w.length == rows.size && count == 21623)
  let mut result := zeros
  for b in w, v in rows do result := addVec result v b
  return result.foldl max result[0]!

def accepted := match audit with
  | none => false
  | some x => decide (x < 0)

end Permanent.Sequential
