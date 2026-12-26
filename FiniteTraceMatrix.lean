module
public import FiniteTraceWave

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
section
namespace SymconfGeneral.FiniteTrace
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {R : Type*} [CommRing R]

def castMat (M : IMat I) : Matrix I I R := M.map (Int.castRingHom R)

theorem castMat_mul (M N : IMat I) :
    (castMat (R:=R) (M*N))=castMat M*castMat N := Matrix.map_mul
theorem castMat_transpose (M : IMat I) : castMat (R:=R) Mᵀ=(castMat M)ᵀ := rfl

theorem perm_mat_action (s : Equiv.Perm I) (x : I→R) :
    (castMat (permMat s) *ᵥ x) = fun i => x (s i) := by
  funext i
  simp [castMat,permMat,Matrix.mulVec,dotProduct,apply_ite]

theorem symmetric_mat_action (s : Equiv.Perm I) (x : I→R) :
    (castMat (symmetricStep s 1) *ᵥ x) = fun i => x (s i)+x (s⁻¹ i) := by
  unfold symmetricStep castMat
  rw [pow_one,pow_one,Matrix.map_add _ (map_add _),Matrix.add_mulVec]
  change castMat (permMat s) *ᵥ x + castMat (permMat s⁻¹) *ᵥ x = _
  rw [perm_mat_action,perm_mat_action]
  rfl

variable {k : ℤ} {A : IMat I}

theorem actual_wave_iff (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (l : R) (x : I→R) :
    wave (originalRowLayout hA hsize) l x ↔ castMat (rowLeave k A) *ᵥ x = l • x := by
  have he : castMat (R:=R) (rowLeave k A) *ᵥ x =
      fun i => x ((originalRowLayout hA hsize).rotation i)+x (((originalRowLayout hA hsize).rotation)⁻¹ i) :=
    (congrArg (fun M : IMat I => castMat M *ᵥ x)
      (leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) (originalRowLayout hA hsize))).trans
       (symmetric_mat_action _ _)
  rw [he]
  exact ⟨fun h=>funext h,fun h i=>congrFun h i⟩

theorem actual_wave_transfer (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (l : R) (x : I→R)
    (hx : wave (originalRowLayout hA hsize) l x) :
    wave (originalRowLayout hA.transpose hsize) l (castMat Aᵀ *ᵥ x) := by
  rw [actual_wave_iff] at hx ⊢
  have h := leave_intertwines hA.transpose
  change rowLeave k Aᵀ * Aᵀ = Aᵀ * rowLeave k (Aᵀ)ᵀ at h
  rw [Matrix.transpose_transpose] at h
  have hc := congrArg (castMat (R:=R)) h
  rw [castMat_mul,castMat_mul] at hc
  rw [Matrix.mulVec_mulVec,hc,←Matrix.mulVec_mulVec,hx,Matrix.mulVec_smul]

theorem cast_gram (A : IMat I) (k : ℤ) :
    castMat (R:=R) A * castMat Aᵀ =
      ((k-1:ℤ):R) • (1:Matrix I I R)+castMat onesMat-castMat (rowLeave k A) := by
  have h : A*Aᵀ=(k-1) • (1:IMat I)+onesMat-rowLeave k A := by unfold rowLeave; abel
  have hc := congrArg (castMat (R:=R)) h
  rw [castMat_mul] at hc
  rw [hc]
  ext i j
  change (((k-1)*((1:IMat I) i j)+onesMat i j-rowLeave k A i j:ℤ):R) =
    ((k-1:ℤ):R)*((1:Matrix I I R) i j)+(onesMat i j: R)-(rowLeave k A i j:R)
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul]
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem actual_wave_gram (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (l : R) (x : I→R)
    (hx : wave (originalRowLayout hA hsize) l x) (hs : ∑ i,x i=0) :
    castMat A *ᵥ (castMat Aᵀ *ᵥ x) = (((k-1:ℤ):R)-l) • x := by
  rw [actual_wave_iff] at hx
  rw [Matrix.mulVec_mulVec,cast_gram,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hx]
  have hz : castMat onesMat *ᵥ x=0 := by
    funext i
    simp [castMat,onesMat,Matrix.mulVec,dotProduct,hs]
  rw [hz,add_zero,sub_smul]

theorem actual_wave_quadratic (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (l : R) (x : I→R)
    (hx : wave (originalRowLayout hA hsize) l x) (hs : ∑ i,x i=0) :
    (∑ i,(castMat Aᵀ *ᵥ x) i ^ 2) = (((k-1:ℤ):R)-l)*(∑ i,x i^2) := by
  have hi := actual_wave_gram hA hsize l x hx hs
  simp_rw [pow_two]
  change (castMat Aᵀ *ᵥ x) ⬝ᵥ (castMat Aᵀ *ᵥ x) = _
  have ht : (castMat Aᵀ *ᵥ x) = x ᵥ* castMat (R:=R) A := by
    rw [castMat_transpose]
    exact (Matrix.vecMul_transpose (castMat A)ᵀ x).symm.trans (by rw [Matrix.transpose_transpose])
  nth_rewrite 1 [ht]
  rw [←Matrix.dotProduct_mulVec,hi]
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem expand_smul (r : TraceWitness) {G : SimpleGraph I}
    (L : Symconf59.CycleLayout G) (C : Coordinates r L) (a : ZMod (traceMod r)) :
    expand r L (a • C) = a • expand r L C := by
  classical
  funext i
  obtain ⟨⟨c,j⟩,hi⟩ := L.allSites.surjective i
  rw [←hi,expand_chart]
  change traceSeq r (basePair r L (a • C) c) j.val = a * expand r L C (L.allSites ⟨c,j⟩)
  rw [expand_chart,traceSeq_formula,traceSeq_formula]
  unfold basePair
  split_ifs with h
  · change _ * (a*(C ⟨c,h⟩).1) + _ * (a*(C ⟨c,h⟩).2) = a*(_*(C ⟨c,h⟩).1+_*(C ⟨c,h⟩).2)
    ring
  · simp

theorem extract_smul (r : TraceWitness) {G : SimpleGraph I}
    (L : Symconf59.CycleLayout G) (x : I→ZMod (traceMod r)) (a : ZMod (traceMod r)) :
    extract r L (a • x) = a • extract r L x := by rfl

noncomputable def transferCoords (r : TraceWitness) (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (C : Coordinates r (originalRowLayout hA hsize)) :
    Coordinates r (originalRowLayout hA.transpose hsize) :=
  extract r _ (castMat Aᵀ *ᵥ expand r _ C)

theorem expand_transferCoords (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (hA : Incidence k A) (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (C : Coordinates r (originalRowLayout hA hsize)) :
    expand r _ (transferCoords r hA hsize C)=castMat Aᵀ *ᵥ expand r _ C := by
  apply expand_extract r hv hw
  exact actual_wave_transfer hA hsize _ _ (expand_wave r hv hw _ C)

theorem actual_coordinate_composition (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (hA : Incidence k A) (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (C : Coordinates r (originalRowLayout hA hsize)) :
    transferCoords r hA.transpose hsize (transferCoords r hA hsize C)=
      (((k-1:ℤ):ZMod (traceMod r))-(r.l:ZMod (traceMod r))) • C := by
  classical
  let : Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
  -- On the twice-transposed side the graph/layout types contain the proof of incidence.
  unfold transferCoords
  rw [expand_extract r hv hw _ _ (actual_wave_transfer hA hsize _ _ (expand_wave r hv hw _ C))]
  change extract r (originalRowLayout hA hsize) (castMat A *ᵥ (castMat Aᵀ *ᵥ expand r (originalRowLayout hA hsize) C)) = _
  rw [actual_wave_gram hA hsize _ _ (expand_wave r hv hw _ C) (expand_sum_zero r hv _ C),extract_smul,extract_expand]

theorem actual_coordinate_gram (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (hA : Incidence k A) (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (selectedCycles (originalRowLayout hA hsize) r.w.d)]
    [Fintype (selectedCycles (originalRowLayout hA.transpose hsize) r.w.d)]
    (C : Coordinates r (originalRowLayout hA hsize)) :
    2*coordNorm r _ (transferCoords r hA hsize C)=
      (((k-1:ℤ):ZMod (traceMod r))-(r.l:ZMod (traceMod r)))*(2*coordNorm r _ C) := by
  classical
  let : Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent := Fintype.ofFinite _
  rw [←expand_gram r hv _ (transferCoords r hA hsize C),←expand_gram r hv _ C,expand_transferCoords r hv hw]
  exact actual_wave_quadratic hA hsize _ _ (expand_wave r hv hw _ C) (expand_sum_zero r hv _ C)

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.actual_wave_transfer
#print axioms SymconfGeneral.FiniteTrace.actual_wave_gram
#print axioms SymconfGeneral.FiniteTrace.actual_wave_quadratic
#print axioms SymconfGeneral.FiniteTrace.expand_transferCoords
#print axioms SymconfGeneral.FiniteTrace.actual_coordinate_composition
#print axioms SymconfGeneral.FiniteTrace.actual_coordinate_gram

