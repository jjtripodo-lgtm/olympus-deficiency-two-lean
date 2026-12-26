module
public import NormWitnessArithmetic
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
section
namespace SymconfGeneral

structure CensusRow where
  a : ℕ
  n : ℕ
  t : ℕ
  deriving DecidableEq, BEq, Repr

def configOrder (k : ℕ) : ℕ := k*(k-1)+3
def rowOrder (rows : List CensusRow) : ℕ := (rows.map (fun r=>r.a*r.n)).sum
def rowBelow (rows : List CensusRow) (a : ℕ) : ℕ :=
  (rows.map (fun r=> if r.a∣a then r.a*r.n else 0)).sum

/-- All proper possibilities have degree ≤6 and order ≤33 for the
four specified k. Only divisor lengths less than the actual maximum
are considered. -/
def stepRow (k L a : ℕ) (rs : List CensusRow) : List (List CensusRow) :=
  rs :: (if 3≤a ∧ a<L ∧ a∣L then
    (List.range 7).filterMap (fun t =>
      let B := rowBelow rs a
      let N := configOrder t
      let n := (N-B)/a
      if (t-1)^2≤k-3 ∧ B<N ∧ a∣N-B ∧ 0<n then
        some (rs++[⟨a,n,t⟩]) else none)
    else [])

def enumPrefix (k L : ℕ) : ℕ → List (List CensusRow)
  | 0 => [[]]
  | m+1 => (enumPrefix k L m).flatMap (stepRow k L m)

def finishRows (k L : ℕ) (rs : List CensusRow) : Option (List CensusRow) :=
  let v := configOrder k
  let B := rowOrder rs
  if B<v ∧ L∣v-B then some (rs++[⟨L,(v-B)/L,k⟩]) else none

def cumulativeParityOK (rs : List CensusRow) : Bool :=
  rs.all (fun x =>
    let lo := rs.filter (fun r => r.a∣x.a)
    decide ((lo.map (·.n)).sum % 2 = 1 ∨
      (x.a=6 ∧ (lo.map (·.n)).sum=2)))

def betweenRows (rs : List CensusRow) (a b : ℕ) : List CensusRow :=
  rs.filter (fun r => a<r.a ∧ r.a<b ∧ a∣r.a ∧ r.a∣b)

/-- Only zero- and one-intermediate intervals are needed in the four
finite censuses. Longer intervals impose no condition here. -/
def shortTransitionOK (rs : List CensusRow) : Bool :=
  rs.all (fun x => rs.all (fun y =>
    if x.a<y.a ∧ x.a∣y.a then
      match betweenRows rs x.a y.a with
      | [] => decide ((y.a:ℤ)∣(x.a:ℤ)*((y.t:ℤ)-x.t))
      | [z] => decide ((y.a:ℤ)∣(x.a:ℤ)*((y.t:ℤ)-z.t))
      | _ => true
    else true))

def candidateRows (k L : ℕ) : List (List CensusRow) :=
  if 3≤L ∧ L≤configOrder k then
    ((enumPrefix k L 34).filterMap (finishRows k L)).filter
      (fun rs=>cumulativeParityOK rs && shortTransitionOK rs)
  else []

def censusRows (k : ℕ) : List (List CensusRow) :=
  (List.range (configOrder k+1)).flatMap (candidateRows k)

def rowKey (rs : List CensusRow) : List (ℕ×ℕ) := rs.map (fun r=>(r.a,r.n))

def censusKeys (k : ℕ) : List (List (ℕ×ℕ)) :=
  ((censusRows k).map rowKey).eraseDups

def witnessKeys (k : ℕ) : List (List (ℕ×ℕ)) :=
  ((fourExclusionProfileWitnesses.filter (fun w=>w.k=k)).map (·.profile)).eraseDups

/-- Inclusion of both finite lists as sets. -/
def sameKeys (k : ℕ) : Bool :=
  let x := censusKeys k
  let y := witnessKeys k
  x.all (fun r=>y.contains r) && y.all (fun r=>x.contains r)

end SymconfGeneral

