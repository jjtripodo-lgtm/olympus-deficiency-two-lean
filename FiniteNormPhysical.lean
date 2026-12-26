module
public import FiniteNormCoset
public import CensusFinal

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {G : SimpleGraph I}

theorem expand_add (r : TraceWitness) (L : Symconf59.CycleLayout G) (C D : Coordinates r L) :
    expand r L (C+D)=expand r L C+expand r L D := by
  classical
  funext i
  obtain ⟨⟨c,j⟩,hi⟩ := L.allSites.surjective i
  rw [←hi,expand_chart]
  change traceSeq r (basePair r L (C+D) c) j.val=expand r L C (L.allSites ⟨c,j⟩)+expand r L D (L.allSites ⟨c,j⟩)
  rw [expand_chart,expand_chart,traceSeq_formula,traceSeq_formula,traceSeq_formula]
  unfold basePair
  split_ifs with h
  · change _*((C ⟨c,h⟩).1+(D ⟨c,h⟩).1)+_*((C ⟨c,h⟩).2+(D ⟨c,h⟩).2)=
      (_*(C ⟨c,h⟩).1+_*(C ⟨c,h⟩).2)+(_*(D ⟨c,h⟩).1+_*(D ⟨c,h⟩).2)
    ring
  · simp

theorem extract_add (r : TraceWitness) (L : Symconf59.CycleLayout G) (x y : I→ZMod (traceMod r)) :
    extract r L (x+y)=extract r L x+extract r L y := by rfl

variable {k : ℤ} {A : IMat I}
noncomputable def transferCoordsLin (r : TraceWitness) (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) :
    Coordinates r (originalRowLayout hA hsize)→ₗ[ZMod (traceMod r)]
      Coordinates r (originalRowLayout hA.transpose hsize) where
  toFun := transferCoords r hA hsize
  map_add' x y := by unfold transferCoords; rw [expand_add,Matrix.mulVec_add,extract_add]
  map_smul' a x := by unfold transferCoords; simp only [RingHom.id_apply]; rw [expand_smul,Matrix.mulVec_smul,extract_smul]

def reindexPi {X Y R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] (e : X≃Y) :
    (X→P)≃ₗ[R](Y→P) where
  toFun x := fun i=>x (e.symm i)
  invFun y := fun i=>y (e i)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp
  map_add' x y := rfl
  map_smul' a x := rfl

theorem reindexPi_apply {X Y R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (e : X≃Y) (x : X→P) (i : Y) : reindexPi (R:=R) e x i=x (e.symm i) := rfl

theorem reindexPi_symm_apply {X Y R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (e : X≃Y) (y : Y→P) (i : X) : (reindexPi (R:=R) e).symm y i=y (e i) := rfl

def selectedEquiv {G' : SimpleGraph I} (L : Symconf59.CycleLayout G) (L' : Symconf59.CycleLayout G')
    (d : ℕ) (e : G.ConnectedComponent≃G'.ConnectedComponent)
    (he : ∀ c,L'.len (e c)=L.len c) :
    selectedCycles L d≃selectedCycles L' d where
  toFun c := ⟨e c.val,he c.val ▸ c.property⟩
  invFun c := ⟨e.symm c.val,by rw [←he (e.symm c.val),Equiv.apply_symm_apply]; exact c.property⟩
  left_inv c := Subtype.ext (e.symm_apply_apply c.val)
  right_inv c := Subtype.ext (e.apply_symm_apply c.val)

theorem selectedEquiv_length {G' : SimpleGraph I} (L : Symconf59.CycleLayout G) (L' : Symconf59.CycleLayout G')
    (d : ℕ) (e : G.ConnectedComponent≃G'.ConnectedComponent)
    (he : ∀ c,L'.len (e c)=L.len c) (c : selectedCycles L d) :
    L'.len (selectedEquiv L L' d e he c).val=L.len c.val := he _

theorem reindex_norm (r : TraceWitness) (L : Symconf59.CycleLayout G)
    [Fintype (selectedCycles L r.w.d)] (m : ℕ) (E : selectedCycles L r.w.d≃Fin m)
    (C : Coordinates r L) :
    (∑ i,2*(L.len (E.symm i).val:ZMod (traceMod r))*(r.g:ZMod (traceMod r))*
      normQuad (r.l:ZMod (traceMod r)) (reindexPi (R:=ZMod (traceMod r)) E C i))=2*coordNorm r L C := by
  unfold coordNorm
  rw [Finset.mul_sum]
  simp_rw [reindexPi_apply]
  rw [←Equiv.sum_comp E (fun i : Fin m=>2*(L.len (E.symm i).val:ZMod (traceMod r))*(r.g:ZMod (traceMod r))*normQuad (r.l:ZMod (traceMod r)) (C (E.symm i)))]
  simp
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_common_coords (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (hA : Incidence k A) (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (m : ℕ) (E : selectedCycles (originalRowLayout hA hsize) r.w.d≃Fin m)
    (F : selectedCycles (originalRowLayout hA.transpose hsize) r.w.d≃Fin m)
    (hEF : ∀ i,(originalRowLayout hA hsize).len (E.symm i).val=
      (originalRowLayout hA.transpose hsize).len (F.symm i).val) :
    let U := ZMod (traceMod r)
    let V := Fin m→U×U
    let a := ((k-1:ℤ):U)-(r.l:U)
    let Q := fun x : V=>∑ i,2*((originalRowLayout hA hsize).len (E.symm i).val:U)*(r.g:U)*normQuad (r.l:U) (x i)
    ∃ B B' : V→ₗ[U]V, (∀ x,B (B' x)=a • x) ∧ (∀ x,Q (B x)=a*Q x) := by
  classical
  let U := ZMod (traceMod r)
  let V := Fin m→U×U
  let L := originalRowLayout hA hsize
  let L' := originalRowLayout hA.transpose hsize
  let RE : Coordinates r L ≃ₗ[U] V := reindexPi E
  let RF : Coordinates r L' ≃ₗ[U] V := reindexPi F
  let B : V→ₗ[U]V := RF.toLinearMap.comp ((transferCoordsLin r hA hsize).comp RE.symm.toLinearMap)
  let B' : V→ₗ[U]V := RE.toLinearMap.comp ((transferCoordsLin r hA.transpose hsize).comp RF.symm.toLinearMap)
  let : Fintype (selectedCycles L r.w.d) := Fintype.ofEquiv (Fin m) E.symm
  let : Fintype (selectedCycles L' r.w.d) := Fintype.ofEquiv (Fin m) F.symm
  refine ⟨B,B',?_,?_⟩
  · intro x
    change RF (transferCoords r hA hsize (RE.symm (RE (transferCoords r hA.transpose hsize (RF.symm x)))))=_
    have he : RE.symm (RE (transferCoords r hA.transpose hsize (RF.symm x)))=transferCoords r hA.transpose hsize (RF.symm x) := RE.symm_apply_apply _
    rw [he]
    have h := actual_coordinate_composition r hv hw hA.transpose hsize (RF.symm x)
    change transferCoords r hA hsize (transferCoords r hA.transpose hsize (RF.symm x))=
      (((k-1:ℤ):U)-(r.l:U)) • RF.symm x at h
    rw [h,map_smul,LinearEquiv.apply_symm_apply]
  · intro x
    let x' := RE.symm x
    have hx : RE x'=x := RE.apply_symm_apply x
    have hb : B x = RF (transferCoords r hA hsize x') := rfl
    change (∑ i,2*(L.len (E.symm i).val:U)*(r.g:U)*normQuad (r.l:U) ((B x) i))=
      (((k-1:ℤ):U)-(r.l:U))*(∑ i,2*(L.len (E.symm i).val:U)*(r.g:U)*normQuad (r.l:U) (x i))
    calc
      _ = ∑ i,2*(L'.len (F.symm i).val:U)*(r.g:U)*normQuad (r.l:U) ((B x) i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hEF i]
      _ = 2*coordNorm r L' (transferCoords r hA hsize x') := by
        rw [hb]
        exact reindex_norm r L' m F _
      _ = (((k-1:ℤ):U)-(r.l:U))*(2*coordNorm r L x') := actual_coordinate_gram r hv hw hA hsize x'
      _ = _ := by
        have hh := reindex_norm r L m E x'
        change (∑ i,2*(L.len (E.symm i).val:U)*(r.g:U)*normQuad (r.l:U) (RE x' i))=2*coordNorm r L x' at hh
        rw [hx] at hh
        rw [←hh]

theorem trace_inverse_units (r : TraceWitness) (hv : traceWitnessValid r) :
    IsUnit ((4:ZMod (traceMod r))-(r.l:ZMod (traceMod r))^2) ∧ IsUnit (r.g:ZMod (traceMod r)) := by
  have h := hv.2.2.2.2.2.2.2.1
  have he : (((4-r.l^2)*r.g:ℤ):ZMod (traceMod r))=1 := by
    rw [←ZMod.intCast_mod,h,Int.cast_one]
  push_cast at he
  exact ⟨⟨⟨_,_,he,by rw [mul_comm]; exact he⟩,rfl⟩,⟨⟨_,_,by rw [mul_comm]; exact he,he⟩,rfl⟩⟩

theorem trace_alpha_factor (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w) :
    let : NeZero (r.w.q^(r.N+1)) := ⟨pow_ne_zero _ hw.2.2.1.ne_zero⟩
    ∃ u : (ZMod (r.w.q^(r.N+1)))ˣ, (traceAlpha r:ZMod (r.w.q^(r.N+1)))=(r.w.q:ZMod (r.w.q^(r.N+1)))^r.w.e*u := by
  let : NeZero (r.w.q^(r.N+1)) := ⟨pow_ne_zero _ hw.2.2.1.ne_zero⟩
  obtain ⟨b,hb⟩ := hv.2.2.2.1
  have hbu : ¬(r.w.q:ℤ)∣b := by
    rintro ⟨d,hd⟩
    apply hv.2.2.2.2.1
    exact ⟨d,by rw [hb,hd,pow_succ,mul_assoc]⟩
  have hu := int_unit_of_not_dvd hw.2.2.1 (Nat.succ_pos r.N) b hbu
  refine ⟨hu.unit,?_⟩
  rw [IsUnit.unit_spec,hb]
  push_cast
  rfl

theorem trace_coefficient_factor (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (L : ℕ) (hL : 0<L) (hLmax : L≤r.w.k*(r.w.k-1)+3) :
    let : NeZero (r.w.q^(r.N+1)) := ⟨pow_ne_zero _ hw.2.2.1.ne_zero⟩
    ∃ j≤traceT r+1, ∃ u : (ZMod (r.w.q^(r.N+1)))ˣ,
      2*(L:ZMod (r.w.q^(r.N+1)))*(r.g:ZMod (r.w.q^(r.N+1)))=(r.w.q:ZMod (r.w.q^(r.N+1)))^j*u := by
  let p := r.w.q
  have hp := hw.2.2.1
  let : NeZero (p^(r.N+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let a := 2*L
  have ha : a≠0 := by dsimp [a]; omega
  let j := a.factorization p
  let b := ordCompl[p] a
  have hbp : ¬p∣b := Nat.not_dvd_ordCompl hp ha
  have hfac : p^j*b=a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hb : IsUnit (b:ZMod (p^(r.N+1))) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos r.N)).mpr hbp
  have hg := (trace_inverse_units r hv).2
  change IsUnit (r.g:ZMod (p^(r.N+1))) at hg
  have hj : j≤traceT r+1 := by
    by_contra! h
    have hdiv : p^(traceT r+2)∣a := (pow_dvd_pow p h).trans ⟨b,hfac.symm⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hdiv
    have hlt : a<p^(traceT r+2) := by
      calc
        a=2*L := rfl
        _≤2*(r.w.k*(r.w.k-1)+3) := Nat.mul_le_mul_left _ hLmax
        _<2*p^(traceT r+1) := Nat.mul_lt_mul_of_pos_left hv.2.2.1 (by decide)
        _≤p*p^(traceT r+1) := Nat.mul_le_mul_right _ hp.two_le
        _=p^(traceT r+2) := (pow_succ' p (traceT r+1)).symm
    omega
  refine ⟨j,hj,hb.unit*hg.unit,?_⟩
  rw [Units.val_mul,IsUnit.unit_spec,IsUnit.unit_spec,←mul_assoc,←Nat.cast_pow,←Nat.cast_mul,hfac]
  simp [a,Nat.cast_mul]

@[instance_reducible] noncomputable def selectedFintype (L : Symconf59.CycleLayout G) [Fintype G.ConnectedComponent] (d : ℕ) :
    Fintype (selectedCycles L d) := by
  classical
  unfold selectedCycles
  infer_instance

/-- The actual physical local norm necessity for each literal certified
trace witness. The doubled high-ring norm is used directly, including q=2. -/
theorem actual_trace_norm_even {k : ℕ} {A : IMat I}
    (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (hk : r.w.k=k) (hk0 : (k:ℤ)≠0)
    (hA : Incidence (k:ℤ) A) (hsize : (Fintype.card I : ℤ)=(k:ℤ)*((k:ℤ)-1)+3) :
    let L := originalRowLayout hA hsize
    let : Fintype (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
    (Finset.univ.filter (fun c=>r.w.d∣L.len c)).card%2=0 := by
  classical
  let L := originalRowLayout hA hsize
  let L' := originalRowLayout hA.transpose hsize
  let : Fintype (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (leaveGraph (rowLeave (k:ℤ) Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent := Fintype.ofFinite _
  let P := selectedCycles L r.w.d
  let P' := selectedCycles L' r.w.d
  let : Fintype P := selectedFintype L r.w.d
  let m := Fintype.card P
  have hmcard : m=(Finset.univ.filter (fun c=>r.w.d∣L.len c)).card := by
    exact Fintype.card_subtype (fun c=>r.w.d∣L.len c)
  change (Finset.univ.filter (fun c=>r.w.d∣L.len c)).card%2=0
  rw [←hmcard]
  by_contra! hodd
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨e,he⟩ := original_match_cycle_components hA hk0 hsize
  let S : P≃P' := selectedEquiv L L' r.w.d e he
  let E : P≃Fin m := Fintype.equivFin P
  let F : P'≃Fin m := S.symm.trans E
  have hEF (i : Fin m) : L.len (E.symm i).val=L'.len (F.symm i).val := by
    change L.len (E.symm i).val=L'.len (S (E.symm i)).val
    exact (selectedEquiv_length L L' r.w.d e he (E.symm i)).symm
  have hlen (i : Fin m) : 0<L.len (E.symm i).val ∧ L.len (E.symm i).val≤r.w.k*(r.w.k-1)+3 := by
    constructor
    · have := L.minLen (E.symm i).val
      omega
    · have hpos : 0<Symconf59.lengthCount L.len (L.len (E.symm i).val) := by
        unfold Symconf59.lengthCount
        apply Finset.card_pos.mpr
        exact ⟨(E.symm i).val,by simp⟩
      have hbound := lengthCount_bound L _ hpos
      have hcard : Fintype.card I=configOrder k := by
        exact_mod_cast (hsize.trans (natConfigOrder_cast k).symm)
      exact hbound.trans_eq (hcard.trans (congrArg configOrder hk.symm))
  let p := r.w.q
  let N := r.N+1
  let U := ZMod (p^N)
  let : NeZero (p^N) := ⟨pow_ne_zero _ hw.2.2.1.ne_zero⟩
  let a : U := traceAlpha r
  let c : Fin m→U := fun i=>2*(L.len (E.symm i).val:U)*(r.g:U)
  have hc0 (i : Fin m) : ∃ j≤traceT r+1, ∃ v : Uˣ,c i=(p:U)^j*v := trace_coefficient_factor r hv hw _ (hlen i).1 (hlen i).2
  choose j hj v hcv using hc0
  obtain ⟨u,hu⟩ := trace_alpha_factor r hv hw
  obtain ⟨B,B',hcomp,hsim⟩ := actual_common_coords r hv hw hA hsize m E F hEF
  have ha : (((((k:ℤ)-1:ℤ):U)-(r.l:U)))=a := by simp [a,traceAlpha,hk,Int.cast_sub]
  have hcomp' (x : Fin m→U×U) : B (B' x)=a • x := by
    have hh := hcomp x
    change B (B' x)=((((k:ℤ)-1:ℤ):U)-(r.l:U)) • x at hh
    rw [ha] at hh
    exact hh
  have hsim' (x : Fin m→U×U) : planePoly (p:=p) (N:=N) (r.l:U) c (B x)=a*planePoly (p:=p) (N:=N) (r.l:U) c x := by
    have hh := hsim x
    change planePoly (p:=p) (N:=N) (r.l:U) c (B x)=((((k:ℤ)-1:ℤ):U)-(r.l:U))*planePoly (p:=p) (N:=N) (r.l:U) c x at hh
    rw [ha] at hh
    exact hh
  have hN : 2*(r.w.e+(traceT r+1))+1≤N := by have := hv.2.1; dsimp [N]; omega
  have heodd : Odd r.w.e := Nat.odd_iff.mpr hw.2.2.2.2.1
  have hunit : IsUnit ((4:U)-(r.l:U)^2) := (trace_inverse_units r hv).1
  exact finite_norm_similarity_impossible r hr hv hw.2.2.1 N r.w.e (traceT r+1) m hN heodd hm
    (r.l:U) rfl hunit a u hu c j v hcv hj B B' hcomp' hsim'

/-- Complete kernel exclusion of the four new orders. No physical
norm premise remains: the finite trace witness selected by census is used. -/
theorem actual_four_case_exclusion {k : ℕ} {A : IMat I}
    (hA : Incidence (k:ℤ) A) (hk : k=15 ∨ k=18 ∨ k=24 ∨ k=34)
    (hsize : (Fintype.card I : ℤ)=(k:ℤ)*((k:ℤ)-1)+3) : False := by
  obtain ⟨w,hw,hwv,hkw,ho⟩ := actual_four_case_norm_witness hA hk hsize
  obtain ⟨r,hr,hrw,hrv⟩ := traceWitness_for w hw
  have hw' : inertWitnessValid r.w := hrw ▸ hwv
  have hk' : r.w.k=k := hrw ▸ hkw
  have hk0 : (k:ℤ)≠0 := by omega
  have he := actual_trace_norm_even r hr hrv hw' hk' hk0 hA hsize
  -- The literal cycle filter depends only on the identical inert witness.
  rw [hrw] at he
  omega

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.transferCoordsLin
#print axioms SymconfGeneral.FiniteTrace.selectedEquiv_length
#print axioms SymconfGeneral.FiniteTrace.reindex_norm
#print axioms SymconfGeneral.FiniteTrace.actual_common_coords
#print axioms SymconfGeneral.FiniteTrace.trace_inverse_units
#print axioms SymconfGeneral.FiniteTrace.trace_alpha_factor
#print axioms SymconfGeneral.FiniteTrace.trace_coefficient_factor
#print axioms SymconfGeneral.FiniteTrace.actual_trace_norm_even
#print axioms SymconfGeneral.FiniteTrace.actual_four_case_exclusion

