module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
set_option maxRecDepth 4000
set_option maxHeartbeats 0
section
namespace SymconfGeneral

/-- Exact centered-power recurrence T_0=2, T_1=s, T_(n+2)=s T_(n+1)-T_n.
Computational definition is linear-time per index. -/
def normTracePair (s : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2,s)
  | n+1 => let p := normTracePair s n; (p.2,s*p.2-p.1)

/-- Exact reduced row vectors of the base two-coordinate recurrence.
No extension ring appears. -/
def tracePair (m l : ℤ) : ℕ→(ℤ×ℤ)×(ℤ×ℤ)
  | 0 => ((1,0),(0,1))
  | j+1 => let r := tracePair m l j
          (r.2,((l*r.2.1-r.1.1)%m,(l*r.2.2-r.1.2)%m))

/-- Tail-recursive accumulation of T_1+...+T_n. -/
def traceSumLoop (s : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, _prev, _curr, acc => acc
  | n+1, prev, curr, acc => traceSumLoop s n curr (s*curr-prev) (acc+curr)

/-- For odd prime d, Psi_d(s)=1+sum_{j=1}^{(d-1)/2} T_j(s); for d=15
the explicit normalized cyclotomic polynomial is T_4-T_3+T_1-1.
Only those sectors occur in the four-case witness list. -/
def witnessPsi (d : ℕ) (s : ℤ) : ℤ :=
  if d=15 then (normTracePair s 4).1-(normTracePair s 3).1+s-1
  else traceSumLoop s ((d-1)/2) 2 s 1

structure InertWitness where
  k : ℕ
  d : ℕ
  q : ℕ
  e : ℕ
  value : ℤ
  deriving DecidableEq

/-- Exact arithmetic needed by the conditional inert-prime norm test.
This is not a proof of the local quadratic-form obstruction. -/
def inertWitnessValid (w : InertWitness) : Prop :=
  (w.d=15 ∨ w.d.Prime) ∧ 3≤w.d ∧ w.q.Prime ∧ w.d∣w.q+1 ∧
  w.e%2=1 ∧ witnessPsi w.d ((w.k:ℤ)-1)=w.value ∧
  ((w.q:ℤ)^w.e ∣ w.value) ∧ ¬ ((w.q:ℤ)^(w.e+1) ∣ w.value)

instance (w : InertWitness) : Decidable (inertWitnessValid w) := by
  unfold inertWitnessValid
  infer_instance

def inertWitnesses : List InertWitness := [
  ⟨15, 3, 5, 1, 15⟩,
  ⟨15, 71, 283, 1, 11713461429985431144994492828770312436319⟩,
  ⟨18, 3, 2, 1, 18⟩,
  ⟨18, 103, 16273, 1, 503822363369101213798545488184340575448068239488735660342013743⟩,
  ⟨24, 3, 2, 3, 24⟩,
  ⟨24, 5, 19, 1, 551⟩,
  ⟨24, 37, 73, 1, 3278114197474402229367601⟩,
  ⟨34, 3, 2, 1, 34⟩,
  ⟨34, 5, 19, 1, 1121⟩,
  ⟨34, 15, 29, 1, 1145761⟩
]

theorem inertWitness_0 : inertWitnessValid ⟨15, 3, 5, 1, 15⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitness_1 : inertWitnessValid ⟨15, 71, 283, 1, 11713461429985431144994492828770312436319⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitness_2 : inertWitnessValid ⟨18, 3, 2, 1, 18⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitness_3 : inertWitnessValid ⟨18, 103, 16273, 1, 503822363369101213798545488184340575448068239488735660342013743⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitness_4 : inertWitnessValid ⟨24, 3, 2, 3, 24⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitness_5 : inertWitnessValid ⟨24, 5, 19, 1, 551⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitness_6 : inertWitnessValid ⟨24, 37, 73, 1, 3278114197474402229367601⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitness_7 : inertWitnessValid ⟨34, 3, 2, 1, 34⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitness_8 : inertWitnessValid ⟨34, 5, 19, 1, 1121⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitness_9 : inertWitnessValid ⟨34, 15, 29, 1, 1145761⟩ := by
  unfold inertWitnessValid
  refine ⟨?_,by decide,?_,by decide,by decide,?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide
  · norm_num
  · norm_num

theorem inertWitnesses_valid (w : InertWitness) (hw : w∈inertWitnesses) :
    inertWitnessValid w := by
  simp only [inertWitnesses,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · subst w; exact inertWitness_0
  · subst w; exact inertWitness_1
  · subst w; exact inertWitness_2
  · subst w; exact inertWitness_3
  · subst w; exact inertWitness_4
  · subst w; exact inertWitness_5
  · subst w; exact inertWitness_6
  · subst w; exact inertWitness_7
  · subst w; exact inertWitness_8
  · subst w; exact inertWitness_9

/-- Ten exact arithmetic witnesses, not merely stored residues. -/
theorem inertWitnesses_exact : inertWitnesses.all (fun w => decide (inertWitnessValid w))=true :=
  List.all_eq_true.mpr (fun w hw => decide_eq_true (inertWitnesses_valid w hw))

structure ProfileWitness where
  k : ℕ
  profile : List (ℕ × ℕ)
  witness : InertWitness
  deriving DecidableEq

def profileSectorMultiplicity (profile : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  (profile.map (fun x => if d∣x.1 then x.2 else 0)).sum

def profileOrder (profile : List (ℕ × ℕ)) : ℕ :=
  (profile.map (fun x => x.1*x.2)).sum

def profileWitnessValid (r : ProfileWitness) : Prop :=
  r.witness.k=r.k ∧ r.witness∈inertWitnesses ∧
  profileOrder r.profile=r.k*(r.k-1)+3 ∧ profileSectorMultiplicity r.profile r.witness.d%2=1

instance (r : ProfileWitness) : Decidable (profileWitnessValid r) := by
  unfold profileWitnessValid
  infer_instance

def fourExclusionProfileWitnesses : List ProfileWitness := [
  ⟨15, [(213,1)], ⟨15,3,5,1,15⟩⟩,
  ⟨15, [(3,71)], ⟨15,3,5,1,15⟩⟩,
  ⟨15, [(71,3)], ⟨15,71,283,1,11713461429985431144994492828770312436319⟩⟩,
  ⟨15, [(3,1), (15,14)], ⟨15,3,5,1,15⟩⟩,
  ⟨15, [(3,1), (21,10)], ⟨15,3,5,1,15⟩⟩,
  ⟨15, [(3,3), (6,34)], ⟨15,3,5,1,15⟩⟩,
  ⟨15, [(3,5), (33,6)], ⟨15,3,5,1,15⟩⟩,
  ⟨15, [(3,1), (6,1), (12,17)], ⟨15,3,5,1,15⟩⟩,
  ⟨18, [(103,3)], ⟨18,103,16273,1,503822363369101213798545488184340575448068239488735660342013743⟩⟩,
  ⟨18, [(309,1)], ⟨18,3,2,1,18⟩⟩,
  ⟨18, [(3,103)], ⟨18,3,2,1,18⟩⟩,
  ⟨18, [(3,1), (51,6)], ⟨18,3,2,1,18⟩⟩,
  ⟨18, [(3,1), (9,34)], ⟨18,3,2,1,18⟩⟩,
  ⟨18, [(3,3), (15,20)], ⟨18,3,2,1,18⟩⟩,
  ⟨18, [(3,5), (21,14)], ⟨18,3,2,1,18⟩⟩,
  ⟨24, [(111,5)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(15,37)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(185,3)], ⟨24,5,19,1,551⟩⟩,
  ⟨24, [(37,15)], ⟨24,37,73,1,3278114197474402229367601⟩⟩,
  ⟨24, [(3,185)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(555,1)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(5,111)], ⟨24,5,19,1,551⟩⟩,
  ⟨24, [(15,1), (30,18)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(3,1), (12,46)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(3,1), (69,8)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(3,1), (6,92)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(3,3), (21,26)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(3,5), (15,36)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(3,5), (30,18)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(3,5), (6,90)], ⟨24,3,2,3,24⟩⟩,
  ⟨24, [(5,1), (55,10)], ⟨24,5,19,1,551⟩⟩,
  ⟨24, [(5,3), (10,54)], ⟨24,5,19,1,551⟩⟩,
  ⟨24, [(3,1), (6,2), (30,18)], ⟨24,3,2,3,24⟩⟩,
  ⟨34, [(1125,1)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(125,9)], ⟨34,5,19,1,1121⟩⟩,
  ⟨34, [(15,75)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(225,5)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(25,45)], ⟨34,5,19,1,1121⟩⟩,
  ⟨34, [(375,3)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(3,375)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(45,25)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(5,225)], ⟨34,5,19,1,1121⟩⟩,
  ⟨34, [(75,15)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(9,125)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(3,1), (33,34)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(3,1), (51,22)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(3,11), (21,52)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(3,11), (42,26)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(3,11), (6,182)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(3,3), (93,12)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(3,5), (15,74)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(5,1), (10,112)], ⟨34,5,19,1,1121⟩⟩,
  ⟨34, [(5,1), (20,56)], ⟨34,5,19,1,1121⟩⟩,
  ⟨34, [(5,1), (40,28)], ⟨34,5,19,1,1121⟩⟩,
  ⟨34, [(5,1), (80,14)], ⟨34,5,19,1,1121⟩⟩,
  ⟨34, [(5,3), (15,74)], ⟨34,5,19,1,1121⟩⟩,
  ⟨34, [(9,1), (279,4)], ⟨34,3,2,1,34⟩⟩,
  ⟨34, [(3,5), (5,3), (15,73)], ⟨34,15,29,1,1145761⟩⟩
]

/-- Exact independent arithmetic check of all 58 listed surviving rows.
Completeness of the survivor enumeration is not asserted by this theorem. -/
theorem fourExclusionProfileWitnesses_exact :
    fourExclusionProfileWitnesses.all (fun r => decide (profileWitnessValid r))=true := by
  decide

/-- Direct certificate interface: any of the listed rows violates an
hypothesized necessary inert-prime parity law. The physical norm
condition is explicit, not a hidden axiom. -/
theorem listed_profile_contradiction (r : ProfileWitness)
    (hr : r∈fourExclusionProfileWitnesses)
    (hPhysical : ∀ w : InertWitness, inertWitnessValid w → w.k=r.k →
      profileSectorMultiplicity r.profile w.d%2=0) : False := by
  have hvalid := of_decide_eq_true ((List.all_eq_true.mp fourExclusionProfileWitnesses_exact) r hr)
  have hv : profileWitnessValid r := hvalid
  have hw := of_decide_eq_true ((List.all_eq_true.mp inertWitnesses_exact) r.witness hv.2.1)
  have hzero := hPhysical r.witness hw hv.1
  have hone := hv.2.2.2
  omega

#print axioms inertWitnesses_exact
#print axioms fourExclusionProfileWitnesses_exact
#print axioms listed_profile_contradiction

end SymconfGeneral
