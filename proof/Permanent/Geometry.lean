import Permanent.Choice
namespace Permanent

-- The segment checker connects each endpoint back to its source price tuple.
def codeOK (p : Point) : Bool :=
  let r := p.row
  let t := p.t
  let h := if p.early then den-24*r.early else t
  let J := logHi (S+r.x) S
  let L := logHi S r.x
  let W := logHi (S+r.y) S
  let V := logHi (S+r.z) S
  let T := logHi (S*S) (r.z*r.y)
  let H := logHi (S+r.w) S
  let B := min 0 (logHi S r.w)
  rowOK r && p.cut == r.cut && den ≤ 2*t && t ≤ den &&
  (decide (if p.early then den-24*r.early ≤ t else t ≤ den-24*r.early)) &&
  p.base == h*J+(t-h)*H+den*W &&
  p.mult == max 0 (h*L+(t-h)*B) &&
  p.deferred == p.base+(den-h)*V+(t-h)*B && p.T == T && p.L == L &&
  0 ≤ L && 24*(Q-r.hi) ≤ t && t ≤ 24*(Q-r.lo)

def consecutive : List Point → List (Point × Point)
  | p::q::rest => (p,q)::consecutive rest
  | _ => []

def sortedPairs (s : Strategy) :=
  (consecutive s).mergeSort (fun a b => decide (a.1.t ≤ b.1.t))

def cover (cut : Nat) (R fromT : Int) : List (Point × Point) → Bool
  | [] => fromT == den
  | (p,q)::rest => fromT == p.t && p.t ≤ q.t &&
      decide (p.row = q.row) && p.early == q.early && p.cut == cut && p.row.early == R &&
      codeOK p && codeOK q && cover cut R q.t rest

def coverCheck : Bool :=
  schedules.all fun s =>
    let r := (s.headD default).row
    cover r.cut r.early (den/2) (sortedPairs s)

theorem fullCover : coverCheck = true := by native_decide
end Permanent
