module
public import ActualCensus
public import CensusChunkProof

@[expose] public section
set_option maxHeartbeats 0
section
namespace SymconfGeneral
open Matrix SimpleGraph
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Numeric census coverage and actual extraction yield a literal
violated inert-prime sector condition. No physical norm law is assumed
or discharged here. -/
theorem actual_census_has_witness_of_cover {k : ℕ} {A : IMat I}
    (hA : Incidence (k:ℤ) A) (hk : k=15 ∨ k=18 ∨ k=24 ∨ k=34)
    (hsize : (Fintype.card I : ℤ)=(k:ℤ)*((k:ℤ)-1)+3)
    (hcover : rangeCheck k 0 (configOrder k+1)=true) :
    let L := originalRowLayout hA hsize
    let : Fintype (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
    ∃ w∈inertWitnesses, inertWitnessValid w ∧ w.k=k ∧
      (Finset.univ.filter (fun c=>w.d∣L.len c)).card%2=1 := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let : Fintype (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨M,rs,hr,hsect⟩ := actual_census_rows hA hk hsize
  have hMr : M<configOrder k+1 := by
    unfold candidateRows at hr
    split_ifs at hr with h
    · omega
    · simp at hr
  have hkey := rangeCheck_member k 0 (configOrder k+1) M hMr hcover rs (by simpa using hr)
  unfold witnessKeys at hkey
  rw [List.mem_eraseDups,List.mem_map] at hkey
  obtain ⟨r,hr',hkey⟩ := hkey
  have hmem := List.mem_filter.mp hr'
  have hrk : r.k=k := of_decide_eq_true hmem.2
  have hv : profileWitnessValid r := of_decide_eq_true
    (List.all_eq_true.mp fourExclusionProfileWitnesses_exact r hmem.1)
  refine ⟨r.witness,hv.2.1,inertWitnesses_valid r.witness hv.2.1,hv.1.trans hrk,?_⟩
  have hh := hsect r.witness.d
  change profileSectorMultiplicity (rowKey rs) r.witness.d =
      (Finset.univ.filter (fun c=>r.witness.d∣L.len c)).card at hh
  rw [←hkey] at hh
  rw [←hh]
  exact hv.2.2.2

#print axioms actual_census_has_witness_of_cover
end SymconfGeneral

