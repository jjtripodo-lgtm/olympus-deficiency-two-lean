module
public import CensusChunkProof

@[expose] public section
set_option maxRecDepth 24000
set_option maxHeartbeats 0
section
namespace SymconfGeneral
theorem check_18_0 : rangeCheck 18 0 24=true := by decide +kernel
theorem check_18_24 : rangeCheck 18 24 24=true := by decide +kernel
theorem check_18_48 : rangeCheck 18 48 24=true := by decide +kernel
theorem check_18_72 : rangeCheck 18 72 24=true := by decide +kernel
theorem check_18_96 : rangeCheck 18 96 24=true := by decide +kernel
theorem check_18_120 : rangeCheck 18 120 24=true := by decide +kernel
theorem check_18_144 : rangeCheck 18 144 24=true := by decide +kernel
theorem check_18_168 : rangeCheck 18 168 24=true := by decide +kernel
theorem check_18_192 : rangeCheck 18 192 24=true := by decide +kernel
theorem check_18_216 : rangeCheck 18 216 24=true := by decide +kernel
theorem check_18_240 : rangeCheck 18 240 24=true := by decide +kernel
theorem check_18_264 : rangeCheck 18 264 24=true := by decide +kernel
theorem check_18_288 : rangeCheck 18 288 22=true := by decide +kernel
theorem censusCovered18 : rangeCheck 18 0 310=true := by
  rw [show 310=24+286 by decide,rangeCheck_add,check_18_0,Bool.true_and]
  change rangeCheck 18 24 286=true
  rw [show 286=24+262 by decide,rangeCheck_add,check_18_24,Bool.true_and]
  change rangeCheck 18 48 262=true
  rw [show 262=24+238 by decide,rangeCheck_add,check_18_48,Bool.true_and]
  change rangeCheck 18 72 238=true
  rw [show 238=24+214 by decide,rangeCheck_add,check_18_72,Bool.true_and]
  change rangeCheck 18 96 214=true
  rw [show 214=24+190 by decide,rangeCheck_add,check_18_96,Bool.true_and]
  change rangeCheck 18 120 190=true
  rw [show 190=24+166 by decide,rangeCheck_add,check_18_120,Bool.true_and]
  change rangeCheck 18 144 166=true
  rw [show 166=24+142 by decide,rangeCheck_add,check_18_144,Bool.true_and]
  change rangeCheck 18 168 142=true
  rw [show 142=24+118 by decide,rangeCheck_add,check_18_168,Bool.true_and]
  change rangeCheck 18 192 118=true
  rw [show 118=24+94 by decide,rangeCheck_add,check_18_192,Bool.true_and]
  change rangeCheck 18 216 94=true
  rw [show 94=24+70 by decide,rangeCheck_add,check_18_216,Bool.true_and]
  change rangeCheck 18 240 70=true
  rw [show 70=24+46 by decide,rangeCheck_add,check_18_240,Bool.true_and]
  change rangeCheck 18 264 46=true
  rw [show 46=24+22 by decide,rangeCheck_add,check_18_264,Bool.true_and]
  change rangeCheck 18 288 22=true
  exact check_18_288
#print axioms censusCovered18
end SymconfGeneral

