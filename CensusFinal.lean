module
public import CensusWitnessBridge
public import CensusCheck15
public import CensusCheck18
public import CensusCheck24
public import CensusCheck34
public import CensusReverse

@[expose] public section
set_option maxHeartbeats 0
section
namespace SymconfGeneral
open Matrix SimpleGraph
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem four_census_coverage (k : ℕ) (hk : k=15 ∨ k=18 ∨ k=24 ∨ k=34) :
    rangeCheck k 0 (configOrder k+1)=true := by
  rcases hk with h|h|h|h <;> subst k
  · exact censusCovered15
  · exact censusCovered18
  · exact censusCovered24
  · exact censusCovered34

theorem four_census_key_iff (k : ℕ) (hk : k=15 ∨ k=18 ∨ k=24 ∨ k=34) (p : List (ℕ×ℕ)) :
    p∈censusKeys k ↔ p∈witnessKeys k := by
  apply censusKeys_iff_of_checks k (four_census_coverage k hk)
  rcases hk with h|h|h|h <;> subst k
  · exact reverse15
  · exact reverse18
  · exact reverse24
  · exact reverse34

theorem four_census_set_eq (k : ℕ) (hk : k=15 ∨ k=18 ∨ k=24 ∨ k=34) :
    (censusKeys k).toFinset=(witnessKeys k).toFinset := by
  ext p
  simp only [List.mem_toFinset]
  exact four_census_key_iff k hk p

theorem four_census_counts :
    (censusKeys 15).toFinset.card=8 ∧ (censusKeys 18).toFinset.card=7 ∧
    (censusKeys 24).toFinset.card=18 ∧ (censusKeys 34).toFinset.card=25 := by
  rw [four_census_set_eq 15 (by decide),four_census_set_eq 18 (by decide),
    four_census_set_eq 24 (by decide),four_census_set_eq 34 (by decide)]
  decide +kernel

/-- In every ACTUAL configuration of the four orders, the census and
verified arithmetic select a literal odd multiplicity inert witness. -/
theorem actual_four_case_norm_witness {k : ℕ} {A : IMat I}
    (hA : Incidence (k:ℤ) A) (hk : k=15 ∨ k=18 ∨ k=24 ∨ k=34)
    (hsize : (Fintype.card I : ℤ)=(k:ℤ)*((k:ℤ)-1)+3) :
    let L := originalRowLayout hA hsize
    let : Fintype (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
    ∃ w∈inertWitnesses, inertWitnessValid w ∧ w.k=k ∧
      (Finset.univ.filter (fun c=>w.d∣L.len c)).card%2=1 :=
  actual_census_has_witness_of_cover hA hk hsize (four_census_coverage k hk)

/-- Explicit conditional completion. The remaining physical unramified
norm necessity is precisely the hypothesis, NOT an internal axiom. -/
theorem actual_four_case_exclusion_conditional {k : ℕ} {A : IMat I}
    (hA : Incidence (k:ℤ) A) (hk : k=15 ∨ k=18 ∨ k=24 ∨ k=34)
    (hsize : (Fintype.card I : ℤ)=(k:ℤ)*((k:ℤ)-1)+3)
    (hPhysical : let L := originalRowLayout hA hsize
      let : Fintype (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
      ∀ w : InertWitness, inertWitnessValid w → w.k=k →
        (Finset.univ.filter (fun c=>w.d∣L.len c)).card%2=0) :
    False := by
  obtain ⟨w,_,hw,hk',ho⟩ := actual_four_case_norm_witness hA hk hsize
  have he := hPhysical w hw hk'
  omega

#print axioms four_census_coverage
#print axioms four_census_key_iff
#print axioms four_census_counts
#print axioms actual_four_case_norm_witness
#print axioms actual_four_case_exclusion_conditional
end SymconfGeneral

