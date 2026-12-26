module
public import CensusChunkProof

@[expose] public section
set_option maxRecDepth 24000
set_option maxHeartbeats 0
section
namespace SymconfGeneral
theorem check_24_0 : rangeCheck 24 0 24=true := by decide +kernel
theorem check_24_24 : rangeCheck 24 24 24=true := by decide +kernel
theorem check_24_48 : rangeCheck 24 48 24=true := by decide +kernel
theorem check_24_72 : rangeCheck 24 72 24=true := by decide +kernel
theorem check_24_96 : rangeCheck 24 96 24=true := by decide +kernel
theorem check_24_120 : rangeCheck 24 120 24=true := by decide +kernel
theorem check_24_144 : rangeCheck 24 144 24=true := by decide +kernel
theorem check_24_168 : rangeCheck 24 168 24=true := by decide +kernel
theorem check_24_192 : rangeCheck 24 192 24=true := by decide +kernel
theorem check_24_216 : rangeCheck 24 216 24=true := by decide +kernel
theorem check_24_240 : rangeCheck 24 240 24=true := by decide +kernel
theorem check_24_264 : rangeCheck 24 264 24=true := by decide +kernel
theorem check_24_288 : rangeCheck 24 288 24=true := by decide +kernel
theorem check_24_312 : rangeCheck 24 312 24=true := by decide +kernel
theorem check_24_336 : rangeCheck 24 336 24=true := by decide +kernel
theorem check_24_360 : rangeCheck 24 360 24=true := by decide +kernel
theorem check_24_384 : rangeCheck 24 384 24=true := by decide +kernel
theorem check_24_408 : rangeCheck 24 408 24=true := by decide +kernel
theorem check_24_432 : rangeCheck 24 432 24=true := by decide +kernel
theorem check_24_456 : rangeCheck 24 456 24=true := by decide +kernel
theorem check_24_480 : rangeCheck 24 480 24=true := by decide +kernel
theorem check_24_504 : rangeCheck 24 504 24=true := by decide +kernel
theorem check_24_528 : rangeCheck 24 528 24=true := by decide +kernel
theorem check_24_552 : rangeCheck 24 552 4=true := by decide +kernel
theorem censusCovered24 : rangeCheck 24 0 556=true := by
  rw [show 556=24+532 by decide,rangeCheck_add,check_24_0,Bool.true_and]
  change rangeCheck 24 24 532=true
  rw [show 532=24+508 by decide,rangeCheck_add,check_24_24,Bool.true_and]
  change rangeCheck 24 48 508=true
  rw [show 508=24+484 by decide,rangeCheck_add,check_24_48,Bool.true_and]
  change rangeCheck 24 72 484=true
  rw [show 484=24+460 by decide,rangeCheck_add,check_24_72,Bool.true_and]
  change rangeCheck 24 96 460=true
  rw [show 460=24+436 by decide,rangeCheck_add,check_24_96,Bool.true_and]
  change rangeCheck 24 120 436=true
  rw [show 436=24+412 by decide,rangeCheck_add,check_24_120,Bool.true_and]
  change rangeCheck 24 144 412=true
  rw [show 412=24+388 by decide,rangeCheck_add,check_24_144,Bool.true_and]
  change rangeCheck 24 168 388=true
  rw [show 388=24+364 by decide,rangeCheck_add,check_24_168,Bool.true_and]
  change rangeCheck 24 192 364=true
  rw [show 364=24+340 by decide,rangeCheck_add,check_24_192,Bool.true_and]
  change rangeCheck 24 216 340=true
  rw [show 340=24+316 by decide,rangeCheck_add,check_24_216,Bool.true_and]
  change rangeCheck 24 240 316=true
  rw [show 316=24+292 by decide,rangeCheck_add,check_24_240,Bool.true_and]
  change rangeCheck 24 264 292=true
  rw [show 292=24+268 by decide,rangeCheck_add,check_24_264,Bool.true_and]
  change rangeCheck 24 288 268=true
  rw [show 268=24+244 by decide,rangeCheck_add,check_24_288,Bool.true_and]
  change rangeCheck 24 312 244=true
  rw [show 244=24+220 by decide,rangeCheck_add,check_24_312,Bool.true_and]
  change rangeCheck 24 336 220=true
  rw [show 220=24+196 by decide,rangeCheck_add,check_24_336,Bool.true_and]
  change rangeCheck 24 360 196=true
  rw [show 196=24+172 by decide,rangeCheck_add,check_24_360,Bool.true_and]
  change rangeCheck 24 384 172=true
  rw [show 172=24+148 by decide,rangeCheck_add,check_24_384,Bool.true_and]
  change rangeCheck 24 408 148=true
  rw [show 148=24+124 by decide,rangeCheck_add,check_24_408,Bool.true_and]
  change rangeCheck 24 432 124=true
  rw [show 124=24+100 by decide,rangeCheck_add,check_24_432,Bool.true_and]
  change rangeCheck 24 456 100=true
  rw [show 100=24+76 by decide,rangeCheck_add,check_24_456,Bool.true_and]
  change rangeCheck 24 480 76=true
  rw [show 76=24+52 by decide,rangeCheck_add,check_24_480,Bool.true_and]
  change rangeCheck 24 504 52=true
  rw [show 52=24+28 by decide,rangeCheck_add,check_24_504,Bool.true_and]
  change rangeCheck 24 528 28=true
  rw [show 28=24+4 by decide,rangeCheck_add,check_24_528,Bool.true_and]
  change rangeCheck 24 552 4=true
  exact check_24_552
#print axioms censusCovered24
end SymconfGeneral

