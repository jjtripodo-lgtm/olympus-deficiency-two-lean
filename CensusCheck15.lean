module
public import CensusChunkProof

@[expose] public section
set_option maxRecDepth 24000
set_option maxHeartbeats 0
section
namespace SymconfGeneral
theorem check_15_0 : rangeCheck 15 0 24=true := by decide +kernel
theorem check_15_24 : rangeCheck 15 24 24=true := by decide +kernel
theorem check_15_48 : rangeCheck 15 48 24=true := by decide +kernel
theorem check_15_72 : rangeCheck 15 72 24=true := by decide +kernel
theorem check_15_96 : rangeCheck 15 96 24=true := by decide +kernel
theorem check_15_120 : rangeCheck 15 120 24=true := by decide +kernel
theorem check_15_144 : rangeCheck 15 144 24=true := by decide +kernel
theorem check_15_168 : rangeCheck 15 168 24=true := by decide +kernel
theorem check_15_192 : rangeCheck 15 192 22=true := by decide +kernel
theorem censusCovered15 : rangeCheck 15 0 214=true := by
  rw [show 214=24+190 by decide,rangeCheck_add,check_15_0,Bool.true_and]
  change rangeCheck 15 24 190=true
  rw [show 190=24+166 by decide,rangeCheck_add,check_15_24,Bool.true_and]
  change rangeCheck 15 48 166=true
  rw [show 166=24+142 by decide,rangeCheck_add,check_15_48,Bool.true_and]
  change rangeCheck 15 72 142=true
  rw [show 142=24+118 by decide,rangeCheck_add,check_15_72,Bool.true_and]
  change rangeCheck 15 96 118=true
  rw [show 118=24+94 by decide,rangeCheck_add,check_15_96,Bool.true_and]
  change rangeCheck 15 120 94=true
  rw [show 94=24+70 by decide,rangeCheck_add,check_15_120,Bool.true_and]
  change rangeCheck 15 144 70=true
  rw [show 70=24+46 by decide,rangeCheck_add,check_15_144,Bool.true_and]
  change rangeCheck 15 168 46=true
  rw [show 46=24+22 by decide,rangeCheck_add,check_15_168,Bool.true_and]
  change rangeCheck 15 192 22=true
  exact check_15_192
#print axioms censusCovered15
end SymconfGeneral

