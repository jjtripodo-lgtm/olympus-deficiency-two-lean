module
public import CensusChunkProof

@[expose] public section
set_option maxRecDepth 24000
set_option maxHeartbeats 0
section
namespace SymconfGeneral

def keyAccepted (k : ℕ) (p : List (ℕ×ℕ)) : Bool :=
  ((candidateRows k ((p.getLast?.map Prod.fst).getD 0)).map rowKey).contains p

theorem reverse15 : (witnessKeys 15).all (keyAccepted 15)=true := by decide +kernel
#print axioms reverse15
theorem reverse18 : (witnessKeys 18).all (keyAccepted 18)=true := by decide +kernel
#print axioms reverse18
theorem reverse24 : (witnessKeys 24).all (keyAccepted 24)=true := by decide +kernel
#print axioms reverse24
theorem reverse34 : (witnessKeys 34).all (keyAccepted 34)=true := by decide +kernel
#print axioms reverse34

theorem witnessKeys_sizes :
    (witnessKeys 15).length=8 ∧ (witnessKeys 18).length=7 ∧
    (witnessKeys 24).length=18 ∧ (witnessKeys 34).length=25 := by decide +kernel

theorem censusKeys_iff_of_checks (k : ℕ) (h1 : rangeCheck k 0 (configOrder k+1)=true)
    (h2 : (witnessKeys k).all (keyAccepted k)=true) (p : List (ℕ×ℕ)) :
    p∈censusKeys k ↔ p∈witnessKeys k := by
  classical
  unfold censusKeys censusRows
  rw [List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨L,hL,hr'⟩ := List.mem_flatMap.mp hr
    exact rangeCheck_member k 0 (configOrder k+1) L (List.mem_range.mp hL) h1 r (by simpa using hr')
  · intro hp
    have hh := List.all_eq_true.mp h2 p hp
    unfold keyAccepted at hh
    have hm := List.contains_iff_mem.mp hh
    obtain ⟨r,hr,hkey⟩ := List.mem_map.mp hm
    refine ⟨r,List.mem_flatMap.mpr ⟨(p.getLast?.map Prod.fst).getD 0, ?_,hr⟩,hkey⟩
    unfold candidateRows at hr
    split_ifs at hr with h
    · exact List.mem_range.mpr (by omega)
    · simp at hr

#print axioms witnessKeys_sizes
#print axioms censusKeys_iff_of_checks
end SymconfGeneral

