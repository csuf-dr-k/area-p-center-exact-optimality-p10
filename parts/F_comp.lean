/-!
# Stage F (computational layer): kernel-evaluated certificate checker

All arithmetic is on `ℕ` using kernel-accelerated primitives.  Candidate centers are
integer points in *offset* coordinates `X = x + OFF` (scaled by `D = 10^6`), so all
quantities are natural numbers.  Witnesses are stored in offset coordinates too.

This file only defines the computation; soundness is proved in the F_sound part.
-/

namespace P10Cert

/-! ## Constants -/

def RR : ℕ := 218240
def R2 : ℕ := 47628697600          -- RR^2
def FR2 : ℕ := 190514790400        -- 4 RR^2
def RHO2 : ℕ := 47630007049        -- (RR+3)^2
def RLO2 : ℕ := 47627388169        -- (RR-3)^2
def KK : ℕ := 1000000000
def K2 : ℕ := 1000000000000000000  -- KK^2
def TK : ℕ := 2000000000           -- 2 KK
def OFF : ℕ := 524288
def DD : ℕ := 1000000

/-- force a natural number to a literal before continuing (kernel evaluation hygiene). -/
def fz {α : Sort _} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (k 0) (fun m => k (Nat.succ m))

theorem fz_eq {α : Sort _} (n : ℕ) (k : ℕ → α) : fz n k = k n := by
  cases n <;> rfl

/-- `|a - b|` on naturals. -/
def adiff (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

def sq (a : ℕ) : ℕ := Nat.mul a a

/-- Squared distance of two offset points. -/
def d2 (x y u v : ℕ) : ℕ := Nat.add (sq (adiff x u)) (sq (adiff y v))

/-- maximum on ℕ -/
def nmax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

/-! ## Integer square root (heuristic, always verified by the caller)

Start `2^e` with `n < 4^e` and `e` minimal (inline comparison tree, `n < 4^64`), then seven
unrolled Newton steps and a final downward correction.  Correctness is NOT assumed: callers
verify `k^2 ≤ n < (k+1)^2` with `isIsq`. -/

def isqStart (n : ℕ) : ℕ := (cond (Nat.blt n 18446744073709551616) (cond (Nat.blt n 4294967296) (cond (Nat.blt n 65536) (cond (Nat.blt n 256) (cond (Nat.blt n 16) (cond (Nat.blt n 4) (cond (Nat.blt n 1) 1 2) 4) (cond (Nat.blt n 64) 8 16)) (cond (Nat.blt n 4096) (cond (Nat.blt n 1024) 32 64) (cond (Nat.blt n 16384) 128 256))) (cond (Nat.blt n 16777216) (cond (Nat.blt n 1048576) (cond (Nat.blt n 262144) 512 1024) (cond (Nat.blt n 4194304) 2048 4096)) (cond (Nat.blt n 268435456) (cond (Nat.blt n 67108864) 8192 16384) (cond (Nat.blt n 1073741824) 32768 65536)))) (cond (Nat.blt n 281474976710656) (cond (Nat.blt n 1099511627776) (cond (Nat.blt n 68719476736) (cond (Nat.blt n 17179869184) 131072 262144) (cond (Nat.blt n 274877906944) 524288 1048576)) (cond (Nat.blt n 17592186044416) (cond (Nat.blt n 4398046511104) 2097152 4194304) (cond (Nat.blt n 70368744177664) 8388608 16777216))) (cond (Nat.blt n 72057594037927936) (cond (Nat.blt n 4503599627370496) (cond (Nat.blt n 1125899906842624) 33554432 67108864) (cond (Nat.blt n 18014398509481984) 134217728 268435456)) (cond (Nat.blt n 1152921504606846976) (cond (Nat.blt n 288230376151711744) 536870912 1073741824) (cond (Nat.blt n 4611686018427387904) 2147483648 4294967296))))) (cond (Nat.blt n 79228162514264337593543950336) (cond (Nat.blt n 1208925819614629174706176) (cond (Nat.blt n 4722366482869645213696) (cond (Nat.blt n 295147905179352825856) (cond (Nat.blt n 73786976294838206464) 8589934592 17179869184) (cond (Nat.blt n 1180591620717411303424) 34359738368 68719476736)) (cond (Nat.blt n 75557863725914323419136) (cond (Nat.blt n 18889465931478580854784) 137438953472 274877906944) (cond (Nat.blt n 302231454903657293676544) 549755813888 1099511627776))) (cond (Nat.blt n 309485009821345068724781056) (cond (Nat.blt n 19342813113834066795298816) (cond (Nat.blt n 4835703278458516698824704) 2199023255552 4398046511104) (cond (Nat.blt n 77371252455336267181195264) 8796093022208 17592186044416)) (cond (Nat.blt n 4951760157141521099596496896) (cond (Nat.blt n 1237940039285380274899124224) 35184372088832 70368744177664) (cond (Nat.blt n 19807040628566084398385987584) 140737488355328 281474976710656)))) (cond (Nat.blt n 5192296858534827628530496329220096) (cond (Nat.blt n 20282409603651670423947251286016) (cond (Nat.blt n 1267650600228229401496703205376) (cond (Nat.blt n 316912650057057350374175801344) 562949953421312 1125899906842624) (cond (Nat.blt n 5070602400912917605986812821504) 2251799813685248 4503599627370496)) (cond (Nat.blt n 324518553658426726783156020576256) (cond (Nat.blt n 81129638414606681695789005144064) 9007199254740992 18014398509481984) (cond (Nat.blt n 1298074214633706907132624082305024) 36028797018963968 72057594037927936))) (cond (Nat.blt n 1329227995784915872903807060280344576) (cond (Nat.blt n 83076749736557242056487941267521536) (cond (Nat.blt n 20769187434139310514121985316880384) 144115188075855872 288230376151711744) (cond (Nat.blt n 332306998946228968225951765070086144) 576460752303423488 1152921504606846976)) (cond (Nat.blt n 21267647932558653966460912964485513216) (cond (Nat.blt n 5316911983139663491615228241121378304) 2305843009213693952 4611686018427387904) (cond (Nat.blt n 85070591730234615865843651857942052864) 9223372036854775808 18446744073709551616))))))

def nstep (n x : ℕ) : ℕ := Nat.shiftRight (Nat.add x (Nat.div n x)) 1

def isq (n : ℕ) : ℕ :=
  fz (nstep n (nstep n (nstep n (nstep n (isqStart n))))) fun x =>
  fz (nstep n (nstep n (nstep n x))) fun y =>
  cond (Nat.ble (Nat.mul y y) n) y (Nat.sub y 1)

/-- `k` is the integer square root of `n`. -/
def isIsq (k n : ℕ) : Bool := Nat.ble (sq k) n && Nat.blt n (sq (Nat.succ k))

-- elaborator-only: proofs never unfold the heuristic square root (the kernel still evaluates it)
attribute [irreducible] isqStart isq

/-! ## Cells and annulus -/

structure Cell where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ

/-- gap from `a` to the interval `[b0, b1]` -/
def gapN (a b0 b1 : ℕ) : ℕ := Nat.add (Nat.sub a b1) (Nat.sub b0 a)

/-- witness (offset) can be at distance in `[RR-3, RR+3]` from some point of the closed cell box. -/
def annulus (q : Cell) (w : ℕ × ℕ) : Bool :=
  Nat.ble (Nat.add (sq (gapN w.1 q.x0 q.x1)) (sq (gapN w.2 q.y0 q.y1))) RHO2 &&
  Nat.ble RLO2 (Nat.add (sq (nmax (adiff w.1 q.x0) (adiff w.1 q.x1)))
                        (sq (nmax (adiff w.2 q.y0) (adiff w.2 q.y1))))

/-- point in the half-open cell -/
def inCell (q : Cell) (X Y : ℕ) : Bool :=
  Nat.ble q.x0 X && Nat.blt X q.x1 && Nat.ble q.y0 Y && Nat.blt Y q.y1

/-! ## Candidate generators (offset coordinates) -/

/-- The two rounded intersection points for a given verified square root `k`
(reference integer formula with `K = 10^9`). -/
def ccPair (s t : ℕ × ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  let A := Nat.div (Nat.sub (Nat.mul (Nat.add s.1 t.1) KK) (Nat.mul (adiff t.2 s.2) k)) TK
  let B := Nat.div (Nat.add (Nat.mul (Nat.add s.1 t.1) KK) (Nat.mul (adiff t.2 s.2) k)) TK
  let C := Nat.div (Nat.sub (Nat.mul (Nat.add s.2 t.2) KK) (Nat.mul (adiff t.1 s.1) k)) TK
  let E := Nat.div (Nat.add (Nat.mul (Nat.add s.2 t.2) KK) (Nat.mul (adiff t.1 s.1) k)) TK
  cond (Bool.xor (Nat.ble s.1 t.1) (Nat.ble s.2 t.2)) [(A, C), (B, E)] [(A, E), (B, C)]

/-- radicand for the circle-circle candidates -/
def ccN (L : ℕ) : ℕ := Nat.div (Nat.mul (Nat.sub FR2 L) K2) L

/-- circle–circle candidates given the squared distance `L` and a candidate root `k` -/
def ccCandsK (s t : ℕ × ℕ) (L k : ℕ) : List (ℕ × ℕ) :=
  cond (Nat.ble L FR2 && Nat.blt 0 L) (cond (isIsq k (ccN L)) (ccPair s t k) [(0, 0)]) []

/-- Circle–circle candidates for an (ordered) witness pair, if their disks meet.
A failed square-root verification emits the sentinel `(0,0)`, rejected by the cell check. -/
def ccCands (s t : ℕ × ℕ) : List (ℕ × ℕ) :=
  fz (d2 s.1 s.2 t.1 t.2) fun L => fz (isq (ccN L)) fun k => ccCandsK s t L k

/-- vertical-line candidate given `e1 = (a - w.1)^2` and a candidate root `t` -/
def vlCandK (a : ℕ) (w : ℕ × ℕ) (e1 t : ℕ) : List (ℕ × ℕ) :=
  cond (Nat.ble e1 R2) (cond (isIsq t (Nat.sub R2 e1)) [(a, Nat.add w.2 t)] [(0, 0)]) []

/-- Upper intersection of the circle around `w` with the vertical line `X = a`. -/
def vlCand (a : ℕ) (w : ℕ × ℕ) : List (ℕ × ℕ) :=
  fz (sq (adiff a w.1)) fun e1 => fz (isq (Nat.sub R2 e1)) fun t => vlCandK a w e1 t

/-- horizontal-line candidate given `e1 = (b - w.2)^2` and a candidate root `t` -/
def hlCandK (b : ℕ) (w : ℕ × ℕ) (e1 t : ℕ) : List (ℕ × ℕ) :=
  cond (Nat.ble e1 R2) (cond (isIsq t (Nat.sub R2 e1)) [(Nat.add w.1 t, b)] [(0, 0)]) []

/-- Right intersection of the circle around `w` with the horizontal line `Y = b`. -/
def hlCand (b : ℕ) (w : ℕ × ℕ) : List (ℕ × ℕ) :=
  fz (sq (adiff b w.2)) fun e1 => fz (isq (Nat.sub R2 e1)) fun t => hlCandK b w e1 t

/-- Bisector pre-filter: the intersection points of the circles around `s`, `t` lie on their
perpendicular bisector; a point of the cell is within `rq` of the doubled center `(cx2/2, cy2/2)`.
Test `⟨2q - s - t, t - s⟩² ≤ 4 (rq+3)² |t - s|²` with `2q = (cx2, cy2)`, in integers (signs explicit). -/
def bisOK (cx2 cy2 rq3sq4 : ℕ) (s t : ℕ × ℕ) : Bool :=
  -- u = 2q - s - t (signed via pos/neg parts), d = t - s
  let up := Nat.sub cx2 (Nat.add s.1 t.1)
  let un := Nat.sub (Nat.add s.1 t.1) cx2
  let vp := Nat.sub cy2 (Nat.add s.2 t.2)
  let vn := Nat.sub (Nat.add s.2 t.2) cy2
  let dp := Nat.sub t.1 s.1
  let dn := Nat.sub s.1 t.1
  let ep := Nat.sub t.2 s.2
  let en := Nat.sub s.2 t.2
  -- dot = (up - un)(dp - dn) + (vp - vn)(ep - en) = P - N
  let P := Nat.add (Nat.add (Nat.mul up dp) (Nat.mul un dn)) (Nat.add (Nat.mul vp ep) (Nat.mul vn en))
  let N := Nat.add (Nat.add (Nat.mul up dn) (Nat.mul un dp)) (Nat.add (Nat.mul vp en) (Nat.mul vn ep))
  Nat.ble (sq (adiff P N)) (Nat.mul rq3sq4 (d2 s.1 s.2 t.1 t.2))

/-- all pairs (s before t) of a list passing the bisector pre-filter -/
def pairCands (cx2 cy2 rq3sq4 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | s :: ts => (ts.flatMap (fun t => cond (bisOK cx2 cy2 rq3sq4 s t) (ccCands s t) [])) ++
      pairCands cx2 cy2 rq3sq4 ts

/-- All candidates relevant to a cell: from annulus witnesses `A` and lines `XS`, `YS`
already restricted to the cell's coordinate ranges.  (Superset; filtered by `inCell`.) -/
def cellCands (cx2 cy2 rq3sq4 : ℕ) (A : List (ℕ × ℕ)) (XS YS : List ℕ) : List (ℕ × ℕ) :=
  (XS.flatMap fun a => YS.map fun b => (a, b)) ++
  (XS.flatMap fun a => A.flatMap fun w => vlCand a w) ++
  (YS.flatMap fun b => A.flatMap fun w => hlCand b w) ++
  (A.map fun w => (Nat.add w.1 RR, w.2)) ++
  pairCands cx2 cy2 rq3sq4 A

/-! ## Eligibility of a candidate for the ten groups -/

/-- Instance description (all in offset coordinates). -/
structure Inst where
  /-- witnesses -/
  W : List (ℕ × ℕ)
  /-- E box (closed) -/
  ex0 : ℕ
  ex1 : ℕ
  ey0 : ℕ
  ey1 : ℕ
  /-- anchor centers restricted to the square (complement instance) -/
  inQ : Bool
  /-- vertical / horizontal lines -/
  XS : List ℕ
  YS : List ℕ
  /-- number of layouts (0 or 18) -/
  nL : ℕ
  /-- layouts: for each layout, ten boxes (lo, hi, bot, top) of active bounds in offset
  coordinates; an inactive bound is encoded as `0`. -/
  lay : List (List (ℕ × ℕ × ℕ × ℕ))

/-- anchor `i = 3a + b` at offset `(OFF + a D/2, OFF + b D/2)` -/
def ancX (i : ℕ) : ℕ := Nat.add OFF (Nat.mul (Nat.div i 3) 500000)
def ancY (i : ℕ) : ℕ := Nat.add OFF (Nat.mul (Nat.mod i 3) 500000)

def nearAnc (i X Y : ℕ) : Bool := Nat.ble (d2 X Y (ancX i) (ancY i)) RHO2

def inEbox (I : Inst) (X Y : ℕ) : Bool :=
  Nat.ble I.ex0 (Nat.add X 2) && Nat.ble X (Nat.add I.ex1 2) &&
  Nat.ble I.ey0 (Nat.add Y 2) && Nat.ble Y (Nat.add I.ey1 2)

def inQ2 (X Y : ℕ) : Bool :=
  Nat.ble OFF (Nat.add X 2) && Nat.ble X (Nat.add (Nat.add OFF DD) 2) &&
  Nat.ble OFF (Nat.add Y 2) && Nat.ble Y (Nat.add (Nat.add OFF DD) 2)

/-- bitmask (bit `g`) of groups for which candidate `(X, Y)` is eligible (Horner form:
bit `i < 9` = within `RR + 3` of anchor `i`, bit 9 = in the expanded E box) -/
def eligMask (I : Inst) (X Y : ℕ) : ℕ :=
  cond (I.inQ && !inQ2 X Y) 0
    (Nat.add (cond (Nat.ble (d2 X Y 524288 524288) RHO2) 1 0) (Nat.mul 2 (Nat.add (cond (Nat.ble (d2 X Y 524288 1024288) RHO2) 1 0) (Nat.mul 2 (Nat.add (cond (Nat.ble (d2 X Y 524288 1524288) RHO2) 1 0) (Nat.mul 2 (Nat.add (cond (Nat.ble (d2 X Y 1024288 524288) RHO2) 1 0) (Nat.mul 2 (Nat.add (cond (Nat.ble (d2 X Y 1024288 1024288) RHO2) 1 0) (Nat.mul 2 (Nat.add (cond (Nat.ble (d2 X Y 1024288 1524288) RHO2) 1 0) (Nat.mul 2 (Nat.add (cond (Nat.ble (d2 X Y 1524288 524288) RHO2) 1 0) (Nat.mul 2 (Nat.add (cond (Nat.ble (d2 X Y 1524288 1024288) RHO2) 1 0) (Nat.mul 2 (Nat.add (cond (Nat.ble (d2 X Y 1524288 1524288) RHO2) 1 0) (Nat.mul 2 (cond (inEbox I X Y) 1 0)))))))))))))))))))

/-! ## Mask tables: binary trie of masks indexed by cluster number (bits from the LSB) -/

inductive MT where
  | e : MT
  | lf : ℕ → MT
  | nd : MT → MT → MT

def MT.get : MT → ℕ → Option ℕ
  | MT.e, _ => none
  | MT.lf m, _ => some m
  | MT.nd l r, c => cond (Nat.beq (Nat.mod c 2) 0) (MT.get l (Nat.div c 2)) (MT.get r (Nat.div c 2))

def MT.leaves : MT → List ℕ
  | MT.e => []
  | MT.lf m => [m]
  | MT.nd l r => MT.leaves l ++ MT.leaves r

/-! ## Witness quadtree for dominance checks -/

structure Box where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ

inductive QT where
  | lf : List (ℕ × ℕ × ℕ) → QT                -- (index, X, Y)
  | nd : Box → ℕ → QT → QT → QT               -- bounding box, bitset of indices, children

def testB (m j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m j) 1) 1

/-- all lanes are farther than `RR + 3` from `(x, y)` -/
def allFar (x y : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: ps => Nat.blt RHO2 (d2 p.1 p.2 x y) && allFar x y ps

/-- the box `b` is farther than `RR+3` from every point of the box `lb` -/
def boxFar (b lb : Box) : Bool :=
  Nat.blt RHO2 (Nat.add (sq (Nat.add (Nat.sub b.x0 lb.x1) (Nat.sub lb.x0 b.x1)))
                        (sq (Nat.add (Nat.sub b.y0 lb.y1) (Nat.sub lb.y0 b.y1))))

/-- every witness not in `m` is far from every lane -/
def domW (m : ℕ) (lanes : List (ℕ × ℕ)) (lb : Box) : QT → Bool
  | QT.lf ws => ws.all fun w => testB m w.1 || allFar w.2.1 w.2.2 lanes
  | QT.nd b bits l r => Nat.beq (Nat.land bits m) bits || boxFar b lb ||
      (domW m lanes lb l && domW m lanes lb r)

/-- lane bounding box (start from the first lane) -/
def laneBox : List (ℕ × ℕ) → Box
  | [] => ⟨0, 0, 0, 0⟩
  | p :: ps => ps.foldl (fun b q => ⟨min b.x0 q.1, nmax b.x1 q.1, min b.y0 q.2, nmax b.y1 q.2⟩)
      ⟨p.1, p.1, p.2, p.2⟩

/-- flag test of layout box `(lo, hi, bot, top)` (active bounds only, 0 = inactive) -/
def flagT (bx : ℕ × ℕ × ℕ × ℕ) (X Y : ℕ) : Bool :=
  (Nat.blt 0 bx.1 && Nat.ble X (Nat.add bx.1 2)) ||
  (Nat.blt 0 bx.2.1 && Nat.ble bx.2.1 (Nat.add X 2)) ||
  (Nat.blt 0 bx.2.2.1 && Nat.ble Y (Nat.add bx.2.2.1 2)) ||
  (Nat.blt 0 bx.2.2.2 && Nat.ble bx.2.2.2 (Nat.add Y 2))

/-- no lane in bounding box `lb` triggers the flag -/
def noFlagBox (bx : ℕ × ℕ × ℕ × ℕ) (lb : Box) : Bool :=
  (Nat.beq bx.1 0 || Nat.blt (Nat.add bx.1 2) lb.x0) &&
  (Nat.beq bx.2.1 0 || Nat.blt (Nat.add lb.x1 2) bx.2.1) &&
  (Nat.beq bx.2.2.1 0 || Nat.blt (Nat.add bx.2.2.1 2) lb.y0) &&
  (Nat.beq bx.2.2.2 0 || Nat.blt (Nat.add lb.y1 2) bx.2.2.2)

/-- flags of all lanes are contained in `m` (bits `n + k`) -/
def domF (n m g : ℕ) (lanes : List (ℕ × ℕ)) (lb : Box) : List (List (ℕ × ℕ × ℕ × ℕ)) → ℕ → Bool
  | [], _ => true
  | L :: Ls, k =>
      (testB m (Nat.add n k) ||
        (let bx := L.getD g (0, 0, 0, 0)
         noFlagBox bx lb || lanes.all fun p => !flagT bx p.1 p.2)) &&
      domF n m g lanes lb Ls (Nat.succ k)

/-! ## Cell check -/

/-- in-cell candidates of a cell, canonical order -/
def inCellL (q : Cell) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => cond (inCell q p.1 p.2) (p :: inCellL q ps) (inCellL q ps)

/-- no failure sentinel among the computed candidates -/
def noSentinel : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: ps => !(Nat.beq p.1 0) && noSentinel ps

/-- pack: `(PX, PY, E)` with 24-bit coordinate lanes and the 10-bit eligibility lanes
(accumulated by addition: `acc + v * 2^(w k)`). -/
def packL (I : Inst) : List (ℕ × ℕ) → ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | [], _, acc => acc
  | p :: ps, k, (px, py, e) =>
      packL I ps (Nat.succ k) (Nat.add px (Nat.shiftLeft p.1 (Nat.mul 24 k)),
        Nat.add py (Nat.shiftLeft p.2 (Nat.mul 24 k)),
        Nat.add e (Nat.shiftLeft (eligMask I p.1 p.2) (Nat.mul 10 k)))

def lane24 (P k : ℕ) : ℕ := Nat.mod (Nat.shiftRight P (Nat.mul 24 k)) 16777216

/-- coverage bitset of the certificate entries (bit `10 ℓ + g`) -/
def covOf : List (ℕ × ℕ × List ℕ) → ℕ
  | [] => 0
  | (g, _, ls) :: es => Nat.lor (ls.foldl (fun acc l => Nat.lor acc (Nat.shiftLeft 1 (Nat.add (Nat.mul 10 l) g))) 0) (covOf es)

/-! ## Packed witness lanes (48-bit lanes) and mask spreading -/

/-- `x * SPMAG` = 47 copies of a 47-bit `x` at offsets `47 u`. -/
def SPMAG : ℕ := 671197956405281148614889141415610012679690391559969564382363087589971552143343861954649390462342276250398973220200283759021581530848376998631412275799845318176162697316852545302272878784656574804584099767572629953766576232085689776500761660473151121243389540894203909462436476513036523722543497551113160340307625563547884308740964521747922400345618702966989427506613356543057867021122749487769921680254652654947104062276762763762350694488241333714292285603505721605662057845264265127900242198908428514077628475034751866157305791969699285075530518044577933342086190845648680045253934547799119432340873965037543188721289235002740183803374194893250363393
/-- bits `48 t`, `t < 47` -/
def SPPAT : ℕ := 47231357286853935322205857247287225744045472276236370642270916474193819760043856532300028488574319446539363270236778909046798877982768099569591776108885332869256741945991342425194239775823109720031711403535341275179620838736877802720577132994888980324421838312078481444612676372086480307312525438557050228368908972980937597443162000300707326266858291684194966652719924974757147047608708978691458700230223648370511613728935985713286928380448018424187086318810586925702732819773223708820290887968942476251517110623855776373768880993396036504990231772971768726344983392757764723806096449095690283837976272061152682549394461683797090050336036667467811001281671883390977

/-- spread a mask: bit `j` of `m` (for `j < 47 * nch`) to bit `48 j + 47` -/
def spread (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | Nat.succ k => Nat.lor (Nat.shiftLeft (Nat.land (Nat.mul (Nat.land (Nat.shiftRight m (Nat.mul 47 k)) 140737488355327) SPMAG) SPPAT)
                          (Nat.add (Nat.mul 2256 k) 47)) (spread m k)

/-- Packed witnesses: `WX = Σ x_j 2^(48 j)` etc., `ONES = Σ 2^(48 j)`, `HI = Σ 2^(48 j + 47)`. -/
structure WPack where
  WX : ℕ
  WY : ℕ
  WS : ℕ
  ONES : ℕ
  HI : ℕ
  deriving DecidableEq

/-- bias `2^47 - 1 - RHO2` -/
def BIAS : ℕ := 140689858348278

/-- bits `48 j + 47` set exactly for witnesses `j` within `RR + 3` of `(X, Y)` -/
def nearBits (P : WPack) (X Y : ℕ) : ℕ :=
  Nat.xor P.HI (Nat.land P.HI
    (Nat.sub (Nat.add P.WS (Nat.mul (Nat.add (Nat.add (sq X) (sq Y)) BIAS) P.ONES))
             (Nat.add (Nat.mul (Nat.mul 2 X) P.WX) (Nat.mul (Nat.mul 2 Y) P.WY))))

/-- all lanes' near-witness sets are contained in the spread mask `spm` -/
def lanesIn (P : WPack) (spm : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: ps => fz (nearBits P p.1 p.2) (fun nb => Nat.beq (Nat.land nb spm) nb) && lanesIn P spm ps

/-- dominance of one certificate entry `(g, c, lanes)` -/
def entryOK (I : Inst) (n nch : ℕ) (tabs : List MT) (P : WPack) (px py : ℕ) (en : ℕ × ℕ × List ℕ) : Bool :=
  match (tabs.getD en.1 MT.e).get en.2.1 with
  | none => false
  | some m =>
      let pts := en.2.2.map fun l => (lane24 px l, lane24 py l)
      fz (spread m nch) (fun spm => lanesIn P spm pts) && domF n m en.1 pts (laneBox pts) I.lay 0

def cellOK (I : Inst) (n nch : ℕ) (tabs : List MT) (P : WPack) (q : Cell) (h : ℕ)
    (ents : List (ℕ × ℕ × List ℕ)) : Bool :=
  let A := I.W.filter (annulus q)
  let XS := I.XS.filter (fun a => Nat.ble q.x0 a && Nat.blt a q.x1)
  let YS := I.YS.filter (fun b => Nat.ble q.y0 b && Nat.blt b q.y1)
  let CC := cellCands (Nat.add q.x0 q.x1) (Nat.add q.y0 q.y1) (sq (Nat.add h 6)) A XS YS
  let C := inCellL q CC
  match packL I C 0 (0, 0, 0) with
  | (px, py, e) =>
    Nat.ble q.x1 2097152 && Nat.ble q.y1 2097152 &&
    Nat.ble (Nat.add (sq (Nat.sub q.x1 q.x0)) (sq (Nat.sub q.y1 q.y0))) (sq h) &&
    noSentinel CC && Nat.beq (Nat.land e (covOf ents)) e && ents.all (entryOK I n nch tabs P px py)

/-! ## Finite relaxation: refutation of the mask-selection problem

State: one list of masks per group (ten lists).  Requirements are the bits of `FULL`.
Propagation (sound and deterministic): a requirement supported by exactly one group must be
covered by that group, so that group's masks are filtered.  Leaves: an empty domain or an
unsupported requirement.  Branching on requirement `j` (read from the certificate): one child
per group whose union contains `j`, with that group's domain restricted to masks containing `j`. -/

def orL : List ℕ → ℕ
  | [] => 0
  | m :: ms => Nat.lor m (orL ms)

def andL (full : ℕ) : List ℕ → ℕ
  | [] => full
  | m :: ms => Nat.land m (andL full ms)

/-- union of all lists except the one at position `i` -/
def orExcept : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: us, 0 => orL us
  | u :: us, Nat.succ i => Nat.lor u (orExcept us i)

def filtR (r : ℕ) (d : List ℕ) : List ℕ := d.filter fun m => Nat.beq (Nat.land m r) r

def anyEmpty : List (List ℕ) → Bool
  | [] => false
  | d :: ds => d.isEmpty || anyEmpty ds

/-- forced requirement sets per group: requirements (bits of `full`) supported by group `i` only -/
def forcedL (full : ℕ) (U : List ℕ) : List ℕ :=
  (List.range U.length).map fun i =>
    Nat.xor (Nat.land (U.getD i 0) full) (Nat.land (Nat.land (U.getD i 0) full) (orExcept U i))

/-- does propagation change some domain? -/
def propChanges (full : ℕ) (doms : List (List ℕ)) (F : List ℕ) : Bool :=
  (List.range doms.length).any fun i =>
    !(Nat.beq (Nat.land (andL full (doms.getD i [])) (F.getD i 0)) (F.getD i 0))

/-- children of a branching node on requirement `j` -/
def refKids (full : ℕ) (rec : List (List ℕ) → List ℕ → Bool × List ℕ) (doms : List (List ℕ))
    (U : List ℕ) (j : ℕ) : List ℕ → Bool × List ℕ → Bool × List ℕ
  | [], acc => acc
  | i :: is, acc =>
      refKids full rec doms U j is
        (cond (acc.1 && testB (U.getD i 0) j)
          (rec (doms.set i (filtR (Nat.shiftLeft 1 j) (doms.getD i []))) acc.2) acc)

def refute (full : ℕ) : ℕ → List (List ℕ) → List ℕ → Bool × List ℕ
  | 0, _, js => (false, js)
  | Nat.succ f, doms, js =>
    cond (anyEmpty doms) (true, js) <|
    let U := doms.map orL
    cond (!(Nat.beq (Nat.land (orL U) full) full)) (true, js) <|
    let F := forcedL full U
    cond (propChanges full doms F)
      (refute full f ((List.range doms.length).map fun i => filtR (F.getD i 0) (doms.getD i [])) js) <|
    match js with
    | [] => (false, [])
    | j :: js' =>
      cond (testB full j)
        (refKids full (refute full f) doms U j (List.range doms.length) (true, js'))
        (false, js')

end P10Cert
