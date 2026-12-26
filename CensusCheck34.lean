module
public import CensusChunkProof

@[expose] public section
set_option maxRecDepth 24000
set_option maxHeartbeats 0
section
namespace SymconfGeneral
theorem check_34_0 : rangeCheck 34 0 24=true := by decide +kernel
theorem check_34_24 : rangeCheck 34 24 24=true := by decide +kernel
theorem check_34_48 : rangeCheck 34 48 24=true := by decide +kernel
theorem check_34_72 : rangeCheck 34 72 24=true := by decide +kernel
theorem check_34_96 : rangeCheck 34 96 24=true := by decide +kernel
theorem check_34_120 : rangeCheck 34 120 24=true := by decide +kernel
theorem check_34_144 : rangeCheck 34 144 24=true := by decide +kernel
theorem check_34_168 : rangeCheck 34 168 24=true := by decide +kernel
theorem check_34_192 : rangeCheck 34 192 24=true := by decide +kernel
theorem check_34_216 : rangeCheck 34 216 24=true := by decide +kernel
theorem check_34_240 : rangeCheck 34 240 24=true := by decide +kernel
theorem check_34_264 : rangeCheck 34 264 24=true := by decide +kernel
theorem check_34_288 : rangeCheck 34 288 24=true := by decide +kernel
theorem check_34_312 : rangeCheck 34 312 24=true := by decide +kernel
theorem check_34_336 : rangeCheck 34 336 24=true := by decide +kernel
theorem check_34_360 : rangeCheck 34 360 24=true := by decide +kernel
theorem check_34_384 : rangeCheck 34 384 24=true := by decide +kernel
theorem check_34_408 : rangeCheck 34 408 24=true := by decide +kernel
theorem check_34_432 : rangeCheck 34 432 24=true := by decide +kernel
theorem check_34_456 : rangeCheck 34 456 24=true := by decide +kernel
theorem check_34_480 : rangeCheck 34 480 24=true := by decide +kernel
theorem check_34_504 : rangeCheck 34 504 24=true := by decide +kernel
theorem check_34_528 : rangeCheck 34 528 24=true := by decide +kernel
theorem check_34_552 : rangeCheck 34 552 24=true := by decide +kernel
theorem check_34_576 : rangeCheck 34 576 24=true := by decide +kernel
theorem check_34_600 : rangeCheck 34 600 24=true := by decide +kernel
theorem check_34_624 : rangeCheck 34 624 24=true := by decide +kernel
theorem check_34_648 : rangeCheck 34 648 24=true := by decide +kernel
theorem check_34_672 : rangeCheck 34 672 24=true := by decide +kernel
theorem check_34_696 : rangeCheck 34 696 24=true := by decide +kernel
theorem check_34_720 : rangeCheck 34 720 24=true := by decide +kernel
theorem check_34_744 : rangeCheck 34 744 24=true := by decide +kernel
theorem check_34_768 : rangeCheck 34 768 24=true := by decide +kernel
theorem check_34_792 : rangeCheck 34 792 24=true := by decide +kernel
theorem check_34_816 : rangeCheck 34 816 24=true := by decide +kernel
theorem check_34_840 : rangeCheck 34 840 24=true := by decide +kernel
theorem check_34_864 : rangeCheck 34 864 24=true := by decide +kernel
theorem check_34_888 : rangeCheck 34 888 24=true := by decide +kernel
theorem check_34_912 : rangeCheck 34 912 24=true := by decide +kernel
theorem check_34_936 : rangeCheck 34 936 24=true := by decide +kernel
theorem check_34_960 : rangeCheck 34 960 24=true := by decide +kernel
theorem check_34_984 : rangeCheck 34 984 24=true := by decide +kernel
theorem check_34_1008 : rangeCheck 34 1008 24=true := by decide +kernel
theorem check_34_1032 : rangeCheck 34 1032 24=true := by decide +kernel
theorem check_34_1056 : rangeCheck 34 1056 24=true := by decide +kernel
theorem check_34_1080 : rangeCheck 34 1080 24=true := by decide +kernel
theorem check_34_1104 : rangeCheck 34 1104 22=true := by decide +kernel
theorem censusCovered34 : rangeCheck 34 0 1126=true := by
  rw [show 1126=24+1102 by decide,rangeCheck_add,check_34_0,Bool.true_and]
  change rangeCheck 34 24 1102=true
  rw [show 1102=24+1078 by decide,rangeCheck_add,check_34_24,Bool.true_and]
  change rangeCheck 34 48 1078=true
  rw [show 1078=24+1054 by decide,rangeCheck_add,check_34_48,Bool.true_and]
  change rangeCheck 34 72 1054=true
  rw [show 1054=24+1030 by decide,rangeCheck_add,check_34_72,Bool.true_and]
  change rangeCheck 34 96 1030=true
  rw [show 1030=24+1006 by decide,rangeCheck_add,check_34_96,Bool.true_and]
  change rangeCheck 34 120 1006=true
  rw [show 1006=24+982 by decide,rangeCheck_add,check_34_120,Bool.true_and]
  change rangeCheck 34 144 982=true
  rw [show 982=24+958 by decide,rangeCheck_add,check_34_144,Bool.true_and]
  change rangeCheck 34 168 958=true
  rw [show 958=24+934 by decide,rangeCheck_add,check_34_168,Bool.true_and]
  change rangeCheck 34 192 934=true
  rw [show 934=24+910 by decide,rangeCheck_add,check_34_192,Bool.true_and]
  change rangeCheck 34 216 910=true
  rw [show 910=24+886 by decide,rangeCheck_add,check_34_216,Bool.true_and]
  change rangeCheck 34 240 886=true
  rw [show 886=24+862 by decide,rangeCheck_add,check_34_240,Bool.true_and]
  change rangeCheck 34 264 862=true
  rw [show 862=24+838 by decide,rangeCheck_add,check_34_264,Bool.true_and]
  change rangeCheck 34 288 838=true
  rw [show 838=24+814 by decide,rangeCheck_add,check_34_288,Bool.true_and]
  change rangeCheck 34 312 814=true
  rw [show 814=24+790 by decide,rangeCheck_add,check_34_312,Bool.true_and]
  change rangeCheck 34 336 790=true
  rw [show 790=24+766 by decide,rangeCheck_add,check_34_336,Bool.true_and]
  change rangeCheck 34 360 766=true
  rw [show 766=24+742 by decide,rangeCheck_add,check_34_360,Bool.true_and]
  change rangeCheck 34 384 742=true
  rw [show 742=24+718 by decide,rangeCheck_add,check_34_384,Bool.true_and]
  change rangeCheck 34 408 718=true
  rw [show 718=24+694 by decide,rangeCheck_add,check_34_408,Bool.true_and]
  change rangeCheck 34 432 694=true
  rw [show 694=24+670 by decide,rangeCheck_add,check_34_432,Bool.true_and]
  change rangeCheck 34 456 670=true
  rw [show 670=24+646 by decide,rangeCheck_add,check_34_456,Bool.true_and]
  change rangeCheck 34 480 646=true
  rw [show 646=24+622 by decide,rangeCheck_add,check_34_480,Bool.true_and]
  change rangeCheck 34 504 622=true
  rw [show 622=24+598 by decide,rangeCheck_add,check_34_504,Bool.true_and]
  change rangeCheck 34 528 598=true
  rw [show 598=24+574 by decide,rangeCheck_add,check_34_528,Bool.true_and]
  change rangeCheck 34 552 574=true
  rw [show 574=24+550 by decide,rangeCheck_add,check_34_552,Bool.true_and]
  change rangeCheck 34 576 550=true
  rw [show 550=24+526 by decide,rangeCheck_add,check_34_576,Bool.true_and]
  change rangeCheck 34 600 526=true
  rw [show 526=24+502 by decide,rangeCheck_add,check_34_600,Bool.true_and]
  change rangeCheck 34 624 502=true
  rw [show 502=24+478 by decide,rangeCheck_add,check_34_624,Bool.true_and]
  change rangeCheck 34 648 478=true
  rw [show 478=24+454 by decide,rangeCheck_add,check_34_648,Bool.true_and]
  change rangeCheck 34 672 454=true
  rw [show 454=24+430 by decide,rangeCheck_add,check_34_672,Bool.true_and]
  change rangeCheck 34 696 430=true
  rw [show 430=24+406 by decide,rangeCheck_add,check_34_696,Bool.true_and]
  change rangeCheck 34 720 406=true
  rw [show 406=24+382 by decide,rangeCheck_add,check_34_720,Bool.true_and]
  change rangeCheck 34 744 382=true
  rw [show 382=24+358 by decide,rangeCheck_add,check_34_744,Bool.true_and]
  change rangeCheck 34 768 358=true
  rw [show 358=24+334 by decide,rangeCheck_add,check_34_768,Bool.true_and]
  change rangeCheck 34 792 334=true
  rw [show 334=24+310 by decide,rangeCheck_add,check_34_792,Bool.true_and]
  change rangeCheck 34 816 310=true
  rw [show 310=24+286 by decide,rangeCheck_add,check_34_816,Bool.true_and]
  change rangeCheck 34 840 286=true
  rw [show 286=24+262 by decide,rangeCheck_add,check_34_840,Bool.true_and]
  change rangeCheck 34 864 262=true
  rw [show 262=24+238 by decide,rangeCheck_add,check_34_864,Bool.true_and]
  change rangeCheck 34 888 238=true
  rw [show 238=24+214 by decide,rangeCheck_add,check_34_888,Bool.true_and]
  change rangeCheck 34 912 214=true
  rw [show 214=24+190 by decide,rangeCheck_add,check_34_912,Bool.true_and]
  change rangeCheck 34 936 190=true
  rw [show 190=24+166 by decide,rangeCheck_add,check_34_936,Bool.true_and]
  change rangeCheck 34 960 166=true
  rw [show 166=24+142 by decide,rangeCheck_add,check_34_960,Bool.true_and]
  change rangeCheck 34 984 142=true
  rw [show 142=24+118 by decide,rangeCheck_add,check_34_984,Bool.true_and]
  change rangeCheck 34 1008 118=true
  rw [show 118=24+94 by decide,rangeCheck_add,check_34_1008,Bool.true_and]
  change rangeCheck 34 1032 94=true
  rw [show 94=24+70 by decide,rangeCheck_add,check_34_1032,Bool.true_and]
  change rangeCheck 34 1056 70=true
  rw [show 70=24+46 by decide,rangeCheck_add,check_34_1056,Bool.true_and]
  change rangeCheck 34 1080 46=true
  rw [show 46=24+22 by decide,rangeCheck_add,check_34_1080,Bool.true_and]
  change rangeCheck 34 1104 22=true
  exact check_34_1104
#print axioms censusCovered34
end SymconfGeneral

