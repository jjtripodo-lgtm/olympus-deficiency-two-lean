module
public import CensusDefs

@[expose] public section
set_option maxRecDepth 24000
set_option maxHeartbeats 0
section
namespace SymconfGeneral

def rangeCheck (k lo len : ℕ) : Bool :=
  (List.range len).all (fun i => (candidateRows k (lo+i)).all (fun r => (witnessKeys k).contains (rowKey r)))

theorem rangeCheck_add (k lo n m : ℕ) :
    rangeCheck k lo (n+m)= (rangeCheck k lo n && rangeCheck k (lo+n) m) := by
  unfold rangeCheck
  rw [List.range_add,List.all_append,List.all_map]
  simp only [Function.comp_def,Nat.add_assoc]

theorem rangeCheck_member (k lo len i : ℕ) (hi : i<len) (h : rangeCheck k lo len=true)
    (r : List CensusRow) (hr : r∈candidateRows k (lo+i)) :
    rowKey r∈witnessKeys k := by
  unfold rangeCheck at h
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have hk := List.all_eq_true.mp hh r hr
  exact List.contains_iff_mem.mp hk

end SymconfGeneral

