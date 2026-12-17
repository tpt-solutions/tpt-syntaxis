def sumI (l : List Int) : Int := l.foldl (· + ·) 0
def natSum (l : List Nat) : Nat := l.foldl (· + ·) 0

def seqsI : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, maxv => ((List.range (maxv+1)).map fun x => (seqsI n x).map (x :: ·)).join

def egOKI (d : List Nat) : Bool :=
  let n := d.length
  (List.range (2^n)).all fun mask =>
    let inT : Nat → Bool := fun i => (mask / 2^i) % 2 == 1
    let T := (List.range n).filter inT
    let C := (List.range n).filter (fun i => !inT i)
    let k := T.length
    Nat.ble (natSum (T.map fun i => d.getD i 0)) (k * (k - 1) + natSum (C.map fun i => min (d.getD i 0) k))

def Dint (d : List Nat) (j : Nat) : Int := ((d.getD j 0 : Nat) : Int)

-- EG slack for a set S of indices of W (vertex 0 is the max-degree vertex v)
def egSlack (d : List Nat) (S : List Nat) : Int :=
  let n := d.length
  let s : Int := S.length
  let comp := (List.range n).filter (fun j => !S.contains j)
  s * (s - 1) + sumI (comp.map fun j => min (Dint d j) s) - sumI (S.map (Dint d))

-- reduced degree on V (indices 1..n-1)
def eV (d : List Nat) (j : Nat) : Int :=
  if j ≤ d.headD 0 then Dint d j - 1 else Dint d j

def Tset (m a b : Nat) : List Nat := (List.range a).map (· + 1) ++ (List.range b).map (fun i => m + 1 + i)

-- Phi(T) computed directly from the reduced sequence
def Phi (d : List Nat) (Tl : List Nat) : Int :=
  let n := d.length
  let k : Int := Tl.length
  let V := (List.range (n-1)).map (· + 1)
  let comp := V.filter (fun j => !Tl.contains j)
  k * (k - 1) + sumI (comp.map fun j => min (eV d j) k) - sumI (Tl.map (eV d))

def Acount (d : List Nat) (a k : Nat) : Int :=
  let m := d.headD 0
  let n := d.length
  (((List.range n).filter fun j => a < j && j ≤ m && Dint d j ≤ (k : Int)).length : Int)

def Ccount (d : List Nat) (m b k : Nat) : Int :=
  let n := d.length
  (((List.range n).filter fun j => m + b < j && Dint d j ≥ (k : Int) + 1).length : Int)

def runIdent (n : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (seqsI n (n-1)).foldl (fun (acc : Nat × Nat × Nat × Nat × Nat) d =>
    let (tested, failI, failII, failPhi, uncovered) := acc
    let m := d.headD 0
    if natSum d % 2 == 0 && egOKI d && 1 ≤ m && m ≤ n - 1 then
      (List.range (m + 1)).foldl (fun acc2 a =>
        (List.range (n - m)).foldl (fun acc3 b =>
          let (t, fI, fII, fP, unc) := acc3
          let Tl := Tset m a b
          let k := a + b
          let kI : Int := k
          let A : Int := (a : Int) - (min (m : Int) kI) - Acount d a k
          let c := Ccount d m b k
          let phi := Phi d Tl
          let sT := egSlack d Tl
          let s0 := egSlack d (0 :: Tl)
          let iI := phi == sT + A
          let iII := phi == s0 - 2 * (b : Int) - c
          let nonneg := decide (0 ≤ phi)
          let uncov := decide (A < 0) && !(b == 0 && c == 0)
          (t + 1, fI + (if iI then 0 else 1), fII + (if iII then 0 else 1),
            fP + (if nonneg then 0 else 1), unc + (if uncov then 1 else 0))) acc2) (tested, failI, failII, failPhi, uncovered)
    else (tested, failI, failII, failPhi, uncovered)) (0, 0, 0, 0, 0)

#eval [3, 4, 5, 6, 7, 8].map fun n => (n, runIdent n)
