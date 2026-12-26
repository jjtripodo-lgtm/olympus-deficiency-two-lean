module
public import DeterminantParity
public import ParityInversion

@[expose] public section
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral
open Matrix Equiv Equiv.Perm SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual selected points are exactly the disjoint union of selected
cycle sites, with each selected cycle included whole. -/
noncomputable def selectedCycleSites {G : SimpleGraph I}
    (L : Symconf59.CycleLayout G) (a : ℕ) :
    (Σ c : {c : G.ConnectedComponent // L.len c∣a}, Fin (L.len c.val)) ≃
      (↥(pointsDividing L a)) := by
  classical
  let f (q : Σ c : {c : G.ConnectedComponent // L.len c∣a}, Fin (L.len c.val)) :
      pointsDividing L a :=
    ⟨L.allSites ⟨q.1.val,q.2⟩,(mem_pointsDividing L a _).mpr (by
      rw [pointLength_chart]
      exact q.1.property)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨c,i⟩ ⟨d,j⟩ h
    have hh : L.allSites ⟨c.val,i⟩=L.allSites ⟨d.val,j⟩ := congrArg Subtype.val h
    have he := L.allSites.injective hh
    have hcd : c=d := Subtype.ext (Sigma.mk.inj_iff.mp he).1
    subst d
    have hij : i=j := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    subst j
    rfl
  · intro y
    obtain ⟨⟨c,i⟩,he⟩ := L.allSites.surjective y.val
    have hp := (mem_pointsDividing L a y.val).mp y.property
    rw [←he,pointLength_chart] at hp
    exact ⟨⟨⟨c,hp⟩,i⟩,Subtype.ext he⟩

theorem selectedCycleSites_apply {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    (a : ℕ) (q : Σ c : {c : G.ConnectedComponent // L.len c∣a}, Fin (L.len c.val)) :
    (selectedCycleSites L a q).val=L.allSites ⟨q.1.val,q.2⟩ := rfl

/-- The literal selected order equals the sum of selected cycle sizes. -/
theorem selectedCycleSites_count {G : SimpleGraph I} (L : Symconf59.CycleLayout G) (a : ℕ)
    [Fintype G.ConnectedComponent] :
    let C := {c : G.ConnectedComponent // L.len c∣a}
    (pointsDividing L a).card=∑ c : C, L.len c.val := by
  classical
  simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe] using
    (Fintype.card_congr (selectedCycleSites L a)).symm

/-- Varying-size block diagonal determinant, with no common block width. -/
theorem det_variable_cycle_blocks {C : Type*} [Fintype C] [DecidableEq C]
    (n : C → ℕ) (hn : ∀ c, 3≤n c) (s : ℤ) :
    (Matrix.blockDiagonal' (fun c => cycleBlock s (n c) (hn c))).det =
      ∏ c, (cycleBlock s (n c) (hn c)).det := by
  classical
  let e := Fintype.equivFin C
  let : LinearOrder C := LinearOrder.lift' e e.injective
  rw [(Matrix.blockTriangular_blockDiagonal' (fun c => cycleBlock s (n c) (hn c))).det_fintype]
  apply Finset.prod_congr rfl
  intro c _
  let e' := Equiv.sigmaSubtype (β:=fun c : C => Fin (n c)) c
  rw [←Matrix.det_submatrix_equiv_self e'.symm]
  congr 1
  ext i j
  exact Matrix.blockDiagonal'_apply_eq (fun c => cycleBlock s (n c) (hn c)) c i j

/-- Off-component literal leave Gram blocks vanish. -/
theorem det_core_off_entry (M : IMat I) (hd : ∀i,M i i=0)
    (hs : Mᵀ=M) (hb : ∀i j,M i j=0 ∨ M i j=1)
    (L : Symconf59.CycleLayout (leaveGraph M hd hs)) (s : ℤ)
    (c d : (leaveGraph M hd hs).ConnectedComponent)
    (i : Fin (L.len c)) (j : Fin (L.len d)) (hcd : c≠d) :
    (s • (1:IMat I)-M) (L.allSites ⟨c,i⟩) (L.allSites ⟨d,j⟩)=0 := by
  have hne : L.allSites ⟨c,i⟩≠L.allSites ⟨d,j⟩ :=
    fun e => hcd (Sigma.mk.inj_iff.mp (L.allSites.injective e)).1
  have h1 : L.allSites ⟨d,j⟩≠L.rotation (L.allSites ⟨c,i⟩) := by
    rw [L.rotation_forward]
    exact fun e => hcd (Sigma.mk.inj_iff.mp (L.allSites.injective e)).1.symm
  have h2 : L.allSites ⟨d,j⟩≠L.rotation⁻¹ (L.allSites ⟨c,i⟩) := by
    rw [L.rotation_backward]
    exact fun e => hcd (Sigma.mk.inj_iff.mp (L.allSites.injective e)).1.symm
  have hm := leave_matrix_from_rotation M hd hs hb L
  have hme := congrArg (fun B : IMat I => B (L.allSites ⟨c,i⟩) (L.allSites ⟨d,j⟩)) hm
  simp only [Matrix.sub_apply]
  rw [hme]
  simp [symmetricStep,permMat,hne,h1]
  exact h2

/-- Same-component literal leave block equals the checked cyclic block. -/
theorem det_core_same_entry (M : IMat I) (hd : ∀i,M i i=0)
    (hs : Mᵀ=M) (hb : ∀i j,M i j=0 ∨ M i j=1)
    (L : Symconf59.CycleLayout (leaveGraph M hd hs)) (s : ℤ)
    (c : (leaveGraph M hd hs).ConnectedComponent) (i j : Fin (L.len c)) :
    (s • (1:IMat I)-M) (L.allSites ⟨c,i⟩) (L.allSites ⟨c,j⟩)=
      cycleBlock s (L.len c) (L.minLen c) i j := by
  have hm := leave_matrix_from_rotation M hd hs hb L
  have hme := congrArg (fun B : IMat I => B (L.allSites ⟨c,i⟩) (L.allSites ⟨c,j⟩)) hm
  simp only [Matrix.sub_apply]
  rw [hme]
  have hdiag : L.allSites ⟨c,i⟩=L.allSites ⟨c,j⟩ ↔ i=j := ⟨fun h => eq_of_heq
    (Sigma.mk.inj_iff.mp (L.allSites.injective h)).2,fun h => by rw [h]⟩
  have hnext : L.allSites ⟨c,j⟩=L.rotation (L.allSites ⟨c,i⟩) ↔
      j=finCycle (L.len c) (L.minLen c) i := by
    rw [L.rotation_forward,finCycle_apply]
    exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp (L.allSites.injective h)).2,fun h => by rw [h]⟩
  have hprev : L.allSites ⟨c,j⟩=L.rotation⁻¹ (L.allSites ⟨c,i⟩) ↔
      j=(finCycle (L.len c) (L.minLen c))⁻¹ i := by
    rw [L.rotation_backward,finCycle_inv]
    exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp (L.allSites.injective h)).2,fun h => by rw [h]⟩
  simp only [symmetricStep,pow_one,Matrix.add_apply,permMat,Matrix.of_apply,
    Matrix.smul_apply,Matrix.one_apply,hdiag,hnext,hprev]
  unfold cycleBlock
  rw [show (s • (1:Matrix (Fin (L.len c)) (Fin (L.len c)) ℤ) -
      cycleShift (finCycle (L.len c) (L.minLen c)) - cycleShift (finCycle (L.len c) (L.minLen c))⁻¹) =
        s • 1-(cycleShift (finCycle (L.len c) (L.minLen c))+cycleShift (finCycle (L.len c) (L.minLen c))⁻¹) by abel]
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,cycleShift_sum_row]

/-- Restricting to a divisor-selected core gives exactly the determinant
product over the original selected cycles (not a new arbitrary layout). -/
theorem selected_leave_det_product (M : IMat I) (hd : ∀i,M i i=0)
    (hs : Mᵀ=M) (hb : ∀i j,M i j=0 ∨ M i j=1)
    (L : Symconf59.CycleLayout (leaveGraph M hd hs))
    [Fintype (leaveGraph M hd hs).ConnectedComponent]
    (a : ℕ) (s : ℤ) :
    let S := pointsDividing L a
    let C := {c : (leaveGraph M hd hs).ConnectedComponent // L.len c∣a}
    (s • (1:Matrix (↥S) (↥S) ℤ)-restrictMat M S S).det =
      ∏ c : C, (cycleBlock s (L.len c.val) (L.minLen c.val)).det := by
  classical
  let S := pointsDividing L a
  let C := {c : (leaveGraph M hd hs).ConnectedComponent // L.len c∣a}
  let E := selectedCycleSites L a
  let H := s • (1:Matrix (↥S) (↥S) ℤ)-restrictMat M S S
  change H.det=∏ c : C, (cycleBlock s (L.len c.val) (L.minLen c.val)).det
  rw [←Matrix.det_submatrix_equiv_self E H]
  have hSub : H.submatrix E E = Matrix.blockDiagonal' (fun c : C => cycleBlock s (L.len c.val) (L.minLen c.val)) := by
    ext i j
    obtain ⟨c,i⟩ := i
    obtain ⟨d,j⟩ := j
    have hentry : (H.submatrix E E) ⟨c,i⟩ ⟨d,j⟩ =
        (s • (1:IMat I)-M) (L.allSites ⟨c.val,i⟩) (L.allSites ⟨d.val,j⟩) := by
      simp only [H,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,
        Matrix.one_apply,restrictMat,Matrix.of_apply,E,selectedCycleSites_apply,Subtype.ext_iff]
    rw [hentry]
    by_cases h : c=d
    · subst d
      rw [Matrix.blockDiagonal'_apply_eq]
      exact det_core_same_entry M hd hs hb L s c.val i j
    · rw [Matrix.blockDiagonal'_apply_ne (fun c : C => cycleBlock s (L.len c.val) (L.minLen c.val)) i j h]
      exact det_core_off_entry M hd hs hb L s c.val d.val i j (fun he => h (Subtype.ext he))
  rw [hSub,det_variable_cycle_blocks]

end SymconfGeneral
#print axioms SymconfGeneral.selectedCycleSites_count
#print axioms SymconfGeneral.selected_leave_det_product

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- A literal reindexed selected incidence with the very same row-leave
matrix restricted from the original physical leave. -/
theorem actual_core_incidence_leave {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a) :
    let S := pointsDividing (originalRowLayout hA hsize) a
    ∃ (t : ℤ) (B : Matrix (↥S) (↥S) ℤ),
      Incidence t B ∧ (S.card : ℤ)=t*(t-1)+3 ∧ 0≤t ∧
      rowLeave t B=restrictMat (rowLeave k A) S S := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let S := pointsDividing L a
  let T := pointsDividing R a
  let X := restrictMat A S T
  obtain ⟨t,e,hB,hS,ht0,_htk,_hgap⟩ := actual_core_incidence hA hk hsize a hfound
  let B : Matrix (↥S) (↥S) ℤ := Matrix.of (fun i j : S => A i.val (e j).val)
  obtain ⟨u,hr,_hc,hgR,_hgC,_hS,_hT⟩ := actual_regular_core hA hk hsize a hfound
  obtain ⟨x,hx⟩ := hfound
  let i0 : S := ⟨x,(mem_pointsDividing L a x).mpr hx⟩
  have htu : t=u := by
    have h := hB.rows i0
    change (∑ j : S, A i0.val (e j).val)=t at h
    rw [Equiv.sum_comp e (fun j : T => A i0.val j.val)] at h
    exact h.symm.trans (hr i0)
  have hprod : B*Bᵀ=X*Xᵀ := by
    ext i j
    simp only [B,X,Matrix.mul_apply,Matrix.transpose_apply,restrictMat,Matrix.of_apply]
    exact Equiv.sum_comp e (fun b : T => A i.val b.val*A j.val b.val)
  have hD : (u-1) • (1:Matrix (↥S) (↥S) ℤ)=diagonal (fun _=>u-1) := by
    ext i j
    by_cases h : i=j <;> simp [h]
  refine ⟨t,B,hB,hS,ht0,?_⟩
  change (t-1) • (1:Matrix (↥S) (↥S) ℤ)+onesMat-B*Bᵀ=restrictMat (rowLeave k A) S S
  rw [hprod,htu,hD]
  rw [hgR]
  change diagonal (fun _ : S=>u-1)+(Matrix.of (fun _ _ => (1:ℤ))) -
    (diagonal (fun _ : S=>u-1)+(Matrix.of (fun _ _ => (1:ℤ))) -
      restrictMat (rowLeave k A) S S)=_
  abel

/-- Universal mod-two relation between total order and even-component count. -/
theorem cycle_count_mod2 {C : Type*} [Fintype C] (len : C → ℕ) (t : ℤ)
    (hsize : (∑ b : C, (len b:ℤ))=t*(t-1)+3) :
    (Fintype.card C : ZMod 2)=((Finset.univ.filter (fun b => Even (len b))).card:ZMod 2)+1 := by
  classical
  let e := (Finset.univ.filter (fun b : C => Even (len b))).card
  have hlen : (∑ b : C, (len b:ZMod 2))=1 := by
    have h := congrArg (fun j : ℤ => (j:ZMod 2)) hsize
    push_cast at h
    have hz : ∀ x : ZMod 2, x*(x-1)=0 := by decide
    rw [hz,zero_add,show (3:ZMod 2)=1 by decide] at h
    exact h
  have heven : (∑ b : C, (if Even (len b) then 1 else 0 : ZMod 2))=(e:ZMod 2) := by
    rw [←Finset.sum_filter]
    simp [e]
  calc
    (Fintype.card C:ZMod 2) = ∑ _b : C, (1:ZMod 2) := by simp
    _ = ∑ b : C, ((len b:ZMod 2)+(if Even (len b) then 1 else 0)) :=
      Finset.sum_congr rfl (fun b _ => (nat_cast_plus_even_indicator (len b)).symm)
    _ = (e:ZMod 2)+1 := by rw [Finset.sum_add_distrib,hlen,heven,add_comm]

/-- Every nonempty selected core of degree ≥4 obeys the *original selected
cycles* determinant parity, no independent choice of new cycle layout. -/
theorem actual_selected_core_count_parity {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a) :
    let L := originalRowLayout hA hsize
    let S := pointsDividing L a
    let C := (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent
    letI : Fintype C := Fintype.ofFinite _
    let D := {c : C // L.len c∣a}
    ∃ t : ℤ, 0≤t ∧ (S.card : ℤ)=t*(t-1)+3 ∧
      (4≤t → Even ((Finset.univ.filter (fun c : D => Even (L.len c.val))).card) ∧
        Odd (Fintype.card D)) := by
  classical
  let L := originalRowLayout hA hsize
  let S := pointsDividing L a
  let C := (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent
  let : Fintype C := Fintype.ofFinite _
  let D := {b : C // L.len b∣a}
  let c := Fintype.card D
  let e := (Finset.univ.filter (fun b : D => Even (L.len b.val))).card
  obtain ⟨t,B,hB,hS,ht0,hR⟩ := actual_core_incidence_leave hA hk hsize a hfound
  refine ⟨t,ht0,hS,?_⟩
  intro ht
  let z := ∏ b : D, cycleSquareFactor (t-1) (L.len b.val)
  have hz : z≠0 := Finset.prod_ne_zero_iff.mpr (fun b _ =>
    ne_of_gt (cycleSquareFactor_pos _ (by omega) _ (L.minLen b.val)))
  have hBS : (Fintype.card (↥S):ℤ)=t*(t-1)+3 := by simpa only [Fintype.card_coe] using hS
  have hdet := actual_gram_det_correction hB hBS ht
  rw [hR,selected_leave_det_product (rowLeave k A) (rowLeave_diag hA)
      (rowLeave_symm A) (rowLeave_binary hA) L a (t-1)] at hdet
  have hprod : (∏ b : D, (cycleBlock (t-1) (L.len b.val) (L.minLen b.val)).det) =
      (t-3)^c*(t+1)^e*z^2 := by
    simp_rw [actual_cycle_block_det (t-1) (by omega) _,show t-1-2=t-3 by ring,
      show t-1+2=t+1 by ring]
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      ←Finset.prod_filter,Finset.prod_const,Finset.prod_pow]
  rw [hprod] at hdet
  have heq : (t-3)*B.det^2=t^2*(t-3)^c*(t+1)^e*z^2 := by linear_combination hdet
  have hcountSize := selectedCycleSites_count L a
  have hsum : (∑ b : D, (L.len b.val:ℤ))=t*(t-1)+3 := by
    have hh : ((S.card:ℤ))=(∑ b : D, (L.len b.val:ℤ)) := by exact_mod_cast hcountSize
    exact hh.symm.trans hS
  have hcount : (c:ZMod 2)=(e:ZMod 2)+1 := cycle_count_mod2 (fun b : D=>L.len b.val) t hsum
  have hce : e≤c := Finset.card_filter_le _ _
  have he := parity_from_det_squareclass t B.det z c e ht hz hce hcount heq
  refine ⟨he,?_⟩
  apply Nat.not_even_iff_odd.mp
  intro hc
  have h1 := nat_cast_plus_even_indicator e
  have h2 := nat_cast_plus_even_indicator c
  rw [ite_eq_left he] at h1
  rw [ite_eq_left hc] at h2
  rw [hcount,h1] at h2
  exact (by decide : (0:ZMod 2)≠1) h2

end SymconfGeneral
#print axioms SymconfGeneral.actual_core_incidence_leave
#print axioms SymconfGeneral.actual_selected_core_count_parity

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped BigOperators Matrix

theorem small_core_pair_arithmetic (a b : ℕ) (ha : 3≤a) (hb : 3≤b)
    (hs : a+b=9) (hd : b∣a) : a=6 ∧ b=3 := by
  have ha' : a≤6 := by omega
  have hb' : b≤6 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at *

/-- The only possible even-count low-degree principal core consists of
the actual period a=6 and one 3-cycle. Merely selecting arbitrary a is
not enough; a must itself occur. -/
theorem low_core_even_count {C : Type*} [Fintype C] (len : C → ℕ) (a : ℕ) (t : ℤ)
    (hmin : ∀ b, 3≤len b) (hdiv : ∀ b, len b∣a)
    (hfound : ∃ b, len b=a)
    (ht0 : 0≤t) (ht : t<4)
    (hsize : (∑ b : C, (len b:ℤ))=t*(t-1)+3)
    (he : Even (Fintype.card C)) :
    a=6 ∧ ∃ p q : C, p≠q ∧ len p=6 ∧ len q=3 ∧ ∀ b : C, b=p ∨ b=q := by
  classical
  have hbound : (3:ℤ)*Fintype.card C≤∑ b : C, (len b:ℤ) := by
    calc
      (3:ℤ)*Fintype.card C = ∑ _b : C, (3:ℤ) := by simp [mul_comm]
      _ ≤ ∑ b : C, (len b:ℤ) := Finset.sum_le_sum (fun b _ => by exact_mod_cast hmin b)
  have htCases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  have hsmall : t*(t-1)+3≤9 := by rcases htCases with h|h|h|h <;> simp [h]
  obtain ⟨p,hp⟩ := hfound
  have hpositive : 0<Fintype.card C := Fintype.card_pos_iff.mpr ⟨p⟩
  have hc : Fintype.card C=2 := by
    obtain ⟨u,hu⟩ := he
    omega
  obtain ⟨q,hqp⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1<Fintype.card C) p
  have hu : ({p,q}:Finset C)=Finset.univ := ({p,q}:Finset C).eq_univ_of_card (by simp [hqp.symm,hc])
  rw [←hu,Finset.sum_insert (by simpa using hqp.symm),Finset.sum_singleton] at hsize
  have h3 : t=3 := by
    have hlow : (6:ℤ)≤(len p:ℤ)+(len q:ℤ) := by exact_mod_cast Nat.add_le_add (hmin p) (hmin q)
    rcases htCases with h|h|h|h <;> norm_num [h] at hsize ⊢ <;> omega
  rw [h3] at hsize
  have hsum : len p+len q=9 := by exact_mod_cast (show (len p:ℤ)+(len q:ℤ)=9 by linarith)
  obtain ⟨ha,hb⟩ := small_core_pair_arithmetic a (len q) (hp ▸ hmin p) (hmin q)
    (hp ▸ hsum) (hdiv q)
  refine ⟨ha,p,q,hqp.symm,hp.trans ha,hb,?_⟩
  intro b
  have hmem : b∈({p,q}:Finset C) := by rw [hu]; exact Finset.mem_univ b
  simpa using hmem

end SymconfGeneral
#print axioms SymconfGeneral.low_core_even_count

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

noncomputable def presentPeriods {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) : Finset ℕ := Finset.univ.image L.len

noncomputable def selectedComponentCount {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun b => L.len b∣a)).card

noncomputable def periodMultiplicityParity {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) : ZMod 2 :=
  (Symconf59.lengthCount L.len a : ZMod 2)

noncomputable def exceptionalSixParity {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) : ZMod 2 := by
  classical
  exact if 6∈presentPeriods L ∧ Even (selectedComponentCount L 6) then 1 else 0

theorem presentPeriods_iff_length {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) :
    a∈presentPeriods L ↔ ∃ c, L.len c=a := by
  simp [presentPeriods]

theorem presentPeriods_iff_point {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) :
    a∈presentPeriods L ↔ ∃ x, pointLength L x=a := by
  rw [presentPeriods_iff_length]
  constructor
  · rintro ⟨c,hc⟩
    let i : Fin (L.len c) := ⟨0,by have := L.minLen c; omega⟩
    exact ⟨L.allSites ⟨c,i⟩,(pointLength_chart L c i).trans hc⟩
  · rintro ⟨x,hx⟩
    obtain ⟨⟨c,i⟩,he⟩ := L.allSites.surjective x
    rw [←he,pointLength_chart] at hx
    exact ⟨c,hx⟩

theorem presentPeriods_positive {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) : ∀ a∈presentPeriods L, 0<a := by
  intro a ha
  obtain ⟨c,hc⟩ := (presentPeriods_iff_length L a).mp ha
  have h := L.minLen c
  omega

theorem actual_presentPeriods_lcm {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent] :
    ∀ a∈presentPeriods (originalRowLayout hA hsize), ∀ b∈presentPeriods (originalRowLayout hA hsize),
      Nat.lcm a b∈presentPeriods (originalRowLayout hA hsize) := by
  intro a ha b hb
  exact (presentPeriods_iff_point _ _).mpr (actual_lengths_lcm hA hk hsize a b
    ((presentPeriods_iff_point _ _).mp ha) ((presentPeriods_iff_point _ _).mp hb))

/-- Cumulative multiplicity count is exactly original selected-component
count, via finite fibers; the bridge uses no new layout. -/
theorem periodMultiplicity_cumulative {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) :
    parityCum (presentPeriods L) (periodMultiplicityParity L) a =
      (selectedComponentCount L a:ZMod 2) := by
  classical
  have he : periodMultiplicityParity L=parityFiber Finset.univ L.len := by
    funext b
    unfold periodMultiplicityParity parityFiber Symconf59.lengthCount
    rw [←Finset.sum_filter]
    simp
  rw [he,parityFiber_cumulative Finset.univ L.len (presentPeriods L)
    (fun c _ => (presentPeriods_iff_length L _).mpr ⟨c,rfl⟩)]
  rfl

/-- Among principal nonempty present cores, even cycle count forces the
single exceptional profile 3+6 at a=6. -/
theorem actual_even_principal_exception {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent]
    (a : ℕ) (ha : a∈presentPeriods (originalRowLayout hA hsize))
    (he : Even (selectedComponentCount (originalRowLayout hA hsize) a)) :
    let L := originalRowLayout hA hsize
    let D := {c : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent //
      L.len c∣a}
    a=6 ∧ ∃ p q : D, p≠q ∧ L.len p.val=6 ∧ L.len q.val=3 ∧ ∀ b : D, b=p ∨ b=q := by
  classical
  let L := originalRowLayout hA hsize
  let S := pointsDividing L a
  let D := {c : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent //
      L.len c∣a}
  obtain ⟨x,hx⟩ := (presentPeriods_iff_point L a).mp ha
  obtain ⟨t,ht0,hS,hpar⟩ := actual_selected_core_count_parity hA hk hsize a
    ⟨x,by rw [hx]⟩
  have hD : Fintype.card D=selectedComponentCount L a := Fintype.card_subtype _
  have heD : Even (Fintype.card D) := by rw [hD]; exact he
  have ht : t<4 := by
    by_contra! h
    have hodd : Odd (Fintype.card D) := by
      have h' := (hpar h).2
      convert h' using 1
      exact congrArg (fun fi : Fintype D => @Fintype.card D fi) (Subsingleton.elim _ _)
    exact (Nat.not_even_iff_odd.mpr hodd) heD
  have hsizeD : (∑ b : D, (L.len b.val:ℤ))=t*(t-1)+3 := by
    have hc := selectedCycleSites_count L a
    have hc' : (S.card:ℤ)=∑ b : D, (L.len b.val:ℤ) := by exact_mod_cast hc
    exact hc'.symm.trans hS
  obtain ⟨c,hc⟩ := (presentPeriods_iff_length L a).mp ha
  exact low_core_even_count (fun b : D => L.len b.val) a t
    (fun b => L.minLen b.val) (fun b => b.property) ⟨⟨c,by rw [hc]⟩,hc⟩
    ht0 ht hsizeD heD

/-- The exceptional flag is one precisely when the selected six-core
is the actual 3+6 profile (and six occurs). -/
theorem exceptionalSix_iff_profile {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent] :
    let L := originalRowLayout hA hsize
    let D := {c : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent //
      L.len c∣6}
    exceptionalSixParity L=1 ↔
      ∃ p q : D, p≠q ∧ L.len p.val=6 ∧ L.len q.val=3 ∧ ∀ b : D, b=p ∨ b=q := by
  classical
  let L := originalRowLayout hA hsize
  let D := {c : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent //
      L.len c∣6}
  change exceptionalSixParity L=1 ↔ _
  unfold exceptionalSixParity
  constructor
  · intro h
    split_ifs at h with he
    · exact (actual_even_principal_exception hA hk hsize 6 he.1 he.2).2
    · exact False.elim ((by decide : (0:ZMod 2)≠1) h)
  · rintro ⟨p,q,hne,hp,hq,hcover⟩
    have hu : (Finset.univ : Finset D)={p,q} := by
      ext b
      simp [hcover b]
    have hcard : Fintype.card D=2 := by rw [←Finset.card_univ,hu]; simp [hne]
    have he : selectedComponentCount L 6=2 :=
      (Fintype.card_subtype (fun c => L.len c∣6)).symm.trans hcard
    rw [ite_eq_left ⟨(presentPeriods_iff_length L 6).mpr ⟨p.val,hp⟩,by rw [he]; decide⟩]

/-- Complete actual cumulative parity law from the denominator-free
incidence lattice and the determinant parity proof. -/
theorem actual_principal_cumulative_parity {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent] :
    let L := originalRowLayout hA hsize
    ∀ a∈presentPeriods L,
      parityCum (presentPeriods L) (periodMultiplicityParity L) a=
        1+exceptionalSixParity L*(if a=6 then 1 else 0) := by
  classical
  let L := originalRowLayout hA hsize
  change ∀ a∈presentPeriods L, parityCum (presentPeriods L) (periodMultiplicityParity L) a =
    1+exceptionalSixParity L*(if a=6 then 1 else 0)
  intro a ha
  rw [periodMultiplicity_cumulative]
  by_cases he : Even (selectedComponentCount L a)
  · have h6 := (actual_even_principal_exception hA hk hsize a ha he).1
    have hE : exceptionalSixParity L=1 := by
      unfold exceptionalSixParity
      rw [ite_eq_left]
      exact ⟨h6 ▸ ha,h6 ▸ he⟩
    have hcast := nat_cast_plus_even_indicator (selectedComponentCount L a)
    rw [ite_eq_left he] at hcast
    have hz : (selectedComponentCount L a:ZMod 2)=0 :=
      add_right_cancel (hcast.trans (zero_add (1:ZMod 2)).symm)
    rw [hz,hE,ite_eq_left h6]
    decide
  · have hcast := nat_cast_plus_even_indicator (selectedComponentCount L a)
    rw [ite_eq_right he,add_zero] at hcast
    rw [hcast]
    by_cases h6 : a=6
    · have hE : exceptionalSixParity L=0 := by
        unfold exceptionalSixParity
        rw [ite_eq_right]
        exact fun h => he (h6.symm ▸ h.2)
      rw [hE,ite_eq_left h6,zero_mul,add_zero]
    · rw [ite_eq_right h6,mul_zero,add_zero]

/-- The entire actual divisor-poset parity inversion identity, now with no
external cumulative parity or cycle-count assumption. -/
theorem actual_full_parity_inversion {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent] :
    let L := originalRowLayout hA hsize
    let S := presentPeriods L
    ∀ a∈S, periodMultiplicityParity L a =
      parityFiber ((divisorMinima S).powerset.erase ∅) (fun U => U.lcm id) a+
      exceptionalSixParity L * parityFiber (sixCovers S).powerset (fun U => Nat.lcm 6 (U.lcm id)) a := by
  classical
  let L := originalRowLayout hA hsize
  let S := presentPeriods L
  apply parity_inversion_of_cumulative S (periodMultiplicityParity L) (exceptionalSixParity L)
    (presentPeriods_positive L) (actual_presentPeriods_lcm hA hk hsize)
  · intro h
    by_contra h6
    exact h (by simp [exceptionalSixParity,h6,S])
  · exact actual_principal_cumulative_parity hA hk hsize

end SymconfGeneral
#print axioms SymconfGeneral.exceptionalSix_iff_profile
#print axioms SymconfGeneral.actual_principal_cumulative_parity
#print axioms SymconfGeneral.actual_full_parity_inversion

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- All actual divisor-minimal cycle periods are odd, from the exact
minimal core order, not from a parity hypothesis. -/
theorem actual_divisor_minima_odd {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent] :
    let L := originalRowLayout hA hsize
    ∀ a∈divisorMinima (presentPeriods L), Odd a := by
  classical
  let L := originalRowLayout hA hsize
  change ∀ a∈divisorMinima (presentPeriods L), Odd a
  intro a ha
  have ham : a∈presentPeriods L ∧ ∀ b∈presentPeriods L, b∣a → b=a := Finset.mem_filter.mp ha
  have hfound := (presentPeriods_iff_point L a).mp ham.1
  have hmin : ∀ x, pointLength L x∣a → a≤pointLength L x := by
    intro x hx
    have hh := ham.2 (pointLength L x) ((presentPeriods_iff_point L _).mpr ⟨x,rfl⟩) hx
    omega
  obtain ⟨t,_hr,_hc,_hG,_hC,hS,_hT⟩ := actual_regular_stratum hA hk hsize a hfound hmin
  have hMul : ((pointsOfLength L a).card:ℤ) =
      (a:ℤ)*(Symconf59.lengthCount L.len a:ℤ) := by exact_mod_cast points_multiplicity L a
  have heq : (a:ℤ)*(Symconf59.lengthCount L.len a:ℤ)=t*(t-1)+3 := hMul.symm.trans hS
  have hp := congrArg (fun j : ℤ => (j:ZMod 2)) heq
  push_cast at hp
  have hzero : ∀ x : ZMod 2, x*(x-1)=0 := by decide
  rw [hzero,zero_add,show (3:ZMod 2)=1 by decide] at hp
  apply Nat.not_even_iff_odd.mp
  intro he
  have hcast := nat_cast_plus_even_indicator a
  rw [ite_eq_left he] at hcast
  have hz : (a:ZMod 2)=0 := add_right_cancel (hcast.trans (zero_add (1:ZMod 2)).symm)
  rw [hz,zero_mul] at hp
  exact (by decide : (0:ZMod 2)≠1) hp

end SymconfGeneral
#print axioms SymconfGeneral.actual_divisor_minima_odd
