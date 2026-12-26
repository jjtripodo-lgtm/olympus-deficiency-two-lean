module
public import NormWitnessArithmetic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
section
namespace SymconfGeneral

def traceCoeff (m l : ℤ) (j : ℕ) : ℤ×ℤ := (tracePair m l j).1

def shortDet (m l : ℤ) (j : ℕ) : ℤ :=
  let r := tracePair m l j
  (r.1.1-1)*(r.2.2-1)-r.1.2*r.2.1

structure TraceWitness where
  w : InertWitness
  N : ℕ
  l : ℤ
  g : ℤ
  deriving DecidableEq

def traceMod (r : TraceWitness) : ℕ := r.w.q^(r.N+1)
def traceAlpha (r : TraceWitness) : ℤ := (r.w.k:ℤ)-1-r.l
def traceT (r : TraceWitness) : ℕ := (r.N-2)/2-r.w.e

def gramUU (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>(traceCoeff (traceMod r) r.l j).1^2)).sum
def gramUV (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>2*(traceCoeff (traceMod r) r.l j).1*(traceCoeff (traceMod r) r.l j).2)).sum
def gramVV (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>(traceCoeff (traceMod r) r.l j).2^2)).sum
def sumCoeffU (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>(traceCoeff (traceMod r) r.l j).1)).sum
def sumCoeffV (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>(traceCoeff (traceMod r) r.l j).2)).sum

def traceWitnessValid (r : TraceWitness) : Prop :=
  0<r.N ∧ 2*(r.w.e+traceT r)+2≤r.N ∧
  r.w.k*(r.w.k-1)+3 < r.w.q^(traceT r+1) ∧
  ((r.w.q:ℤ)^r.w.e∣traceAlpha r) ∧ ¬((r.w.q:ℤ)^(r.w.e+1)∣traceAlpha r) ∧
  tracePair (traceMod r) r.l r.w.d=((1,0),(0,1)) ∧
  (∀ j∈List.range r.w.d, j≠0 → ¬(r.w.q:ℤ)∣shortDet (traceMod r) r.l j) ∧
  ((4-r.l^2)*r.g)%(traceMod r)=1 ∧
  sumCoeffU r%(traceMod r)=0 ∧ sumCoeffV r%(traceMod r)=0 ∧
  (gramUU r-2*(r.w.d:ℤ)*r.g)%(traceMod r)=0 ∧
  (gramVV r-2*(r.w.d:ℤ)*r.g)%(traceMod r)=0 ∧
  (gramUV r+2*(r.w.d:ℤ)*r.g*r.l)%(traceMod r)=0

instance (r : TraceWitness) : Decidable (traceWitnessValid r) := by
  unfold traceWitnessValid
  infer_instance

def traceWitnesses : List TraceWitness := [
  ⟨⟨15,3,5,1,15⟩,10,48828124,16276042⟩,
  ⟨⟨15,71,283,1,11713461429985431144994492828770312436319⟩,4,1614798036238,562160228860⟩,
  ⟨⟨18,3,2,1,18⟩,20,2097151,699051⟩,
  ⟨⟨18,103,16273,1,503822363369101213798545488184340575448068239488735660342013743⟩,4,377234703545251764864,396437507652022627689⟩,
  ⟨⟨24,3,2,3,24⟩,26,134217727,44739243⟩,
  ⟨⟨24,5,19,1,551⟩,8,146863395813,228777479061⟩,
  ⟨⟨24,37,73,1,3278114197474402229367601⟩,6,2328758758307,1017123856694⟩,
  ⟨⟨34,3,2,1,34⟩,24,33554431,11184811⟩,
  ⟨⟨34,5,19,1,1121⟩,8,175824301965,93910218719⟩,
  ⟨⟨34,15,29,1,1145761⟩,8,3023265366698,87422116501⟩
]

/-- Every actual arithmetic donor witness has a finite recurrence
certificate. -/
theorem traceWitnesses_cover :
    inertWitnesses.all (fun w => traceWitnesses.any (fun r => decide (r.w=w)))=true := by decide +kernel

/-- Exact finite trace period and Gram certificates, no assumed lift. -/
theorem traceWitnesses_exact : traceWitnesses.all (fun r=>decide (traceWitnessValid r))=true := by decide +kernel

theorem traceWitness_for (w : InertWitness) (hw : w∈inertWitnesses) :
    ∃ r∈traceWitnesses, r.w=w ∧ traceWitnessValid r := by
  have h := List.all_eq_true.mp traceWitnesses_cover w hw
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp h
  exact ⟨r,hr,of_decide_eq_true he,of_decide_eq_true (List.all_eq_true.mp traceWitnesses_exact r hr)⟩

end SymconfGeneral
#print axioms SymconfGeneral.traceWitnesses_cover
#print axioms SymconfGeneral.traceWitnesses_exact
#print axioms SymconfGeneral.traceWitness_for

