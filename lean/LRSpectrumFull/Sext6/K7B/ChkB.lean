import LRSpectrumFull.Sext6.K313.Chk
/- K7B: core-only Bool checker, generic in the leaf test.
   No Mathlib.  Reuses KC.clr / lowb / idx / msk / red / andAll / unc0 / kidsB / memB (K313.Chk).
   p-grid stage: exact-cover DFS over sets containing speed 1, branching on the lowest uncovered residue,
   last pick by AND of the coverage rows; leaf = lookup of a dilation certificate (key, repIndex, u).
   mixed stage: survivors mod 2 (2p grid), mod 3 (3p grid), pairs on the 6p grid; a survivor must be an
   aligned vector of a shape.  Nothing from the generator is trusted at the 6p stage. -/
namespace K7B
open KC
-- the bit width of every mask is at most 128 (h <= 127, W = h + 1), so 128 is a sufficient fuel
def cvb8 (p h r a : Nat) : Bool :=
  decide (1 ≤ r) && decide (r ≤ h) && decide (1 ≤ a) && decide (a ≤ h) &&
  decide (8 * min ((r * a) % p) (p - (r * a) % p) < p)
def tabOK8 (p h T M W : Nat) : Bool :=
  (List.range 256).all fun r => (List.range W).all fun a => (msk T M W r).testBit a == cvb8 p h r a
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
def repsOK (p h : Nat) (R : List (List Nat)) : Bool :=
  R.all fun xs => xs.length == 7 && nodupB xs && xs.all (fun x => decide (1 ≤ x) && decide (x ≤ h))
def dilMask (p u : Nat) (xs : List Nat) : Nat := xs.foldl (fun m x => m ||| (1 <<< red p (u * x))) 0
def leafB7 (p : Nat) (R : List (List Nat)) (D : List (Nat × Nat × Nat)) (s : Nat) : Bool :=
  D.any fun e => e.1 == s && decide (e.2.1 < R.length) && decide (0 < e.2.2 % p) &&
    dilMask p e.2.2 (R.getD e.2.1 []) == s
-- generic skeleton (= KC.stepB / dfsB / topB with the leaf test as a parameter and the last pick always by AND)
def leavesG (leaf : Nat → Bool) (s : Nat) : Nat → Nat → Bool
  | 0, cand => cand == 0
  | f+1, cand => cand == 0 || (leaf (s ||| lowb cand) && leavesG leaf s f (clr cand))
def lastG (leaf : Nat → Bool) (T M W unc ex s : Nat) : Bool :=
  let m := msk T M W (idx (lowb unc))
  leavesG leaf s 128 (andAll T M W 128 (clr unc) (m ^^^ (m &&& ex)))
def stepG (leaf : Nat → Bool) (T M W : Nat) (k : Nat) (rec : Nat → Nat → Nat → Bool) (unc ex s : Nat) : Bool :=
  if unc == 0 then leaf s
  else if k == 0 then lastG leaf T M W unc ex s
  else
    let m := msk T M W (idx (lowb unc))
    kidsB rec T M W unc s 128 (m ^^^ (m &&& ex)) ex
def dfsG (leaf : Nat → Bool) (T M W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, unc, _, s => if unc == 0 then leaf s else true
  | k+1, unc, ex, s => stepG leaf T M W k (dfsG leaf T M W k) unc ex s
def topG (leaf : Nat → Bool) (T M W : Nat) (m : Nat) (rec : Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, unc, ex, s => rec unc ex s
  | D+1, unc, ex, s => stepG leaf T M W (m + D) (topG leaf T M W m rec D) unc ex s
-- mixed stage tables: bit (x*q+c)*(q*p) + k*p + t  <->  8 * fold(q*x*t + p*c*k, q*p) > q*p   (copied from K7.Chk7)
def wExp (p q x c k t : Nat) : Bool :=
  let MM := q * p
  let r := (q * x * t + p * c * k) % MM
  decide (MM < 8 * (min r (MM - r)))
def wtOKs (p q WT x0 x1 : Nat) : Bool :=
  (List.range (x1 - x0)).all fun i => (List.range q).all fun c => (List.range q).all fun k => (List.range p).all fun t =>
    WT.testBit (((x0 + i) * q + c) * (q * p) + k * p + t) == (decide (1 ≤ x0 + i) && wExp p q (x0 + i) c k t)
def wtBound (p n q WT : Nat) : Bool := decide (WT < 1 <<< ((n + 1) * q * (q * p)))
def wrow (WT RW q x c : Nat) : Nat := (WT >>> ((x * q + c) * RW)) % (1 <<< RW)
def survGo (WT RW q : Nat) : List Nat → Nat → Nat → Nat → List Nat → List Nat
  | [], acc, code, _, out => if acc == 0 && code != 0 then code :: out else out
  | x :: xs, acc, code, wgt, out =>
    (List.range q).foldl (fun o cv => survGo WT RW q xs (acc &&& wrow WT RW q x cv) (code + cv * wgt) (wgt * q) o) out
def surv (WT RW q : Nat) (xs : List Nat) : List Nat := survGo WT RW q xs ((1 <<< RW) - 1) 0 1 []
def dig (q code i : Nat) : Nat := (code / q ^ i) % q
def cvec (a b : Nat) : List Nat := (List.range 7).map fun i => (3 * dig 2 a i + 4 * dig 3 b i) % 6
def acc6 (WT6 RW6 : Nat) (xs cs : List Nat) : Nat :=
  (xs.zip cs).foldl (fun acc xc => acc &&& wrow WT6 RW6 6 xc.1 xc.2) ((1 <<< RW6) - 1)
def alignedB (xs cs : List Nat) : Bool :=
  cs == xs.map (· % 6) || cs == xs.map (fun x => (6 - x % 6) % 6)
def shapesN : List (List Nat) := [[1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 7, 12], [1, 4, 5, 6, 7, 11, 13]]
-- shape list is a parameter so that the negative controls can drop a shape; the claim uses shapesN
def repOKA (shp : List (List Nat)) (p WT2 WT3 WT6 : Nat) (xs : List Nat) : Bool :=
  (surv WT2 (2 * p) 2 xs).all fun a => (surv WT3 (3 * p) 3 xs).all fun b =>
    let cs := cvec a b
    acc6 WT6 (6 * p) xs cs != 0 || (decide (xs ∈ shp) && alignedB xs cs)
end K7B
