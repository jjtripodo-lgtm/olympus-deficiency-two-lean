module
public import Solution

@[expose] public section
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

noncomputable def pointsDividing {G : SimpleGraph I}
    (L : Symconf59.CycleLayout G) (a : ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun x => pointLength L x∣a)

theorem mem_pointsDividing {G : SimpleGraph I}
    (L : Symconf59.CycleLayout G) (a : ℕ) (x : I) :
    x∈pointsDividing L a ↔ pointLength L x∣a := by
  classical
  simp [pointsDividing]

theorem actual_core_outside_single {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3)
    (a : ℕ) (x x' y : I) (hne : x≠x')
    (hx : pointLength (originalRowLayout hA hsize) x∣a)
    (hx' : pointLength (originalRowLayout hA hsize) x'∣a)
    (hy : ¬ pointLength (originalRowLayout hA.transpose hsize) y∣a) :
    ¬ (A x y=1 ∧ A x' y=1) := by
  intro h
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  have s := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
  have t := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
  have f : (L.rotation^a) x=x := (pointLength_fixed L x a).mpr hx
  have f' : (L.rotation^a) x'=x' := (pointLength_fixed L x' a).mpr hx'
  have g : (R.rotation^a) y≠y := fun he => hy ((pointLength_fixed R y a).mp he)
  have p := row_period_implies_column_period hA L.rotation R.rotation s t a x y f
  have p' := row_period_implies_column_period hA L.rotation R.rotation s t a x' y f'
  exact hA.no_rectangle hne g.symm h.1 (p.trans h.1) h.2 (p'.trans h.2)

theorem core_degree_rotate {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ) (x : I) :
    (∑ y : pointsDividing (originalRowLayout hA.transpose hsize) a,
      A ((originalRowLayout hA hsize).rotation x) y.val) =
    ∑ y : pointsDividing (originalRowLayout hA.transpose hsize) a, A x y.val := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let T := pointsDividing R a
  let p : Equiv.Perm (↥T) := R.rotation.subtypePerm (fun y => by
    simp only [T,mem_pointsDividing,pointLength_rotate])
  let g (x : I) : ℤ := ∑ y : T, A x y.val
  have hs := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
  have ht := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
  have hg (z : I) : g (L.rotation z)+g (L.rotation⁻¹ z)=2*g z := by
    have hw (y : T) := original_power_wave hA L.rotation R.rotation hs ht 1 z y.val
    simp only [pow_one] at hw
    unfold g
    rw [←Finset.sum_add_distrib]
    trans (∑ y : T, (A z ((p y).val)+A z ((p⁻¹ y).val)))
    · exact Finset.sum_congr rfl (fun y _ => hw y)
    rw [Finset.sum_add_distrib]
    rw [Equiv.sum_comp p (fun y : T => A z y.val), Equiv.sum_comp p⁻¹ (fun y : T => A z y.val),two_mul]
  exact harmonic_perm_step L.rotation g hg x (pointLength L x)
    (by have := pointLength_ge_three L x; omega) ((pointLength_fixed L x _).mpr (dvd_refl _))

theorem core_leave_closed (M : IMat I) (hd : ∀i,M i i=0) (hs : Mᵀ=M)
    (hb : ∀ i j,M i j=0 ∨ M i j=1)
    (L : Symconf59.CycleLayout (leaveGraph M hd hs)) (a : ℕ) :
    ∀ x y, x∈pointsDividing L a → y∉pointsDividing L a → M x y=0 := by
  intro x y hx hy
  rcases hb x y with h|h
  · exact h
  have hl := length_of_leave_edge M hd hs L x y h
  have hax := (mem_pointsDividing L a x).mp hx
  exact False.elim (hy ((mem_pointsDividing L a y).mpr (hl ▸ hax)))

theorem core_degree_partner {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ)
    (i : pointsDividing (originalRowLayout hA hsize) a) :
    ∃ i' : pointsDividing (originalRowLayout hA hsize) a,
      i'≠i ∧ (∑ j : pointsDividing (originalRowLayout hA.transpose hsize) a, A i'.val j.val) =
      ∑ j : pointsDividing (originalRowLayout hA.transpose hsize) a, A i.val j.val := by
  let L := originalRowLayout hA hsize
  let z := L.rotation i.val
  have hlen : pointLength L i.val∣a := (mem_pointsDividing L a i.val).mp i.property
  have hz : z∈pointsDividing L a := (mem_pointsDividing _ _ _).mpr (by rw [show z=L.rotation i.val from rfl,pointLength_rotate]; exact hlen)
  refine ⟨⟨z,hz⟩,?_, core_degree_rotate hA hsize a i.val⟩
  intro he
  have he' : L.rotation i.val=i.val := congrArg Subtype.val he
  have hd := (pointLength_fixed L i.val 1).mp (by simpa only [pow_one] using he')
  have h3 := pointLength_ge_three L i.val
  have hle := Nat.le_of_dvd (by decide : 0<1) hd
  omega

theorem core_col_degree_rotate {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ) (y : I) :
    (∑ x : pointsDividing (originalRowLayout hA hsize) a,
      A x.val ((originalRowLayout hA.transpose hsize).rotation y)) =
    ∑ x : pointsDividing (originalRowLayout hA hsize) a, A x.val y := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let S := pointsDividing L a
  let p : Equiv.Perm (↥S) := L.rotation.subtypePerm (fun x => by
    simp only [S,mem_pointsDividing,pointLength_rotate])
  let g (y : I) : ℤ := ∑ x : S, A x.val y
  have hs := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
  have ht := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
  have hg (z : I) : g (R.rotation z)+g (R.rotation⁻¹ z)=2*g z := by
    have hw (x : S) := (original_power_wave hA L.rotation R.rotation hs ht 1 x.val z).symm
    simp only [pow_one] at hw
    unfold g
    rw [←Finset.sum_add_distrib]
    trans (∑ x : S, (A ((p x).val) z + A ((p⁻¹ x).val) z))
    · exact Finset.sum_congr rfl (fun x _ => hw x)
    rw [Finset.sum_add_distrib]
    rw [Equiv.sum_comp p (fun x : S => A x.val z),Equiv.sum_comp p⁻¹ (fun x : S => A x.val z),two_mul]
  exact harmonic_perm_step R.rotation g hg y (pointLength R y)
    (by have := pointLength_ge_three R y; omega) ((pointLength_fixed R y _).mpr (dvd_refl _))

theorem actual_regular_core {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a) :
    let S := pointsDividing (originalRowLayout hA hsize) a
    let T := pointsDividing (originalRowLayout hA.transpose hsize) a
    let X := restrictMat A S T
    ∃ t : ℤ, (∀ i, ∑ j, X i j=t) ∧ (∀ j, ∑ i, X i j=t) ∧
      X*Xᵀ = diagonal (fun _ => t-1)+(Matrix.of (fun _ _ => (1:ℤ)) : Matrix (↥S) (↥S) ℤ) -
        restrictMat (rowLeave k A) S S ∧
      Xᵀ*X = diagonal (fun _ => t-1)+(Matrix.of (fun _ _ => (1:ℤ)) : Matrix (↥T) (↥T) ℤ) -
        restrictMat (colLeave k A) T T ∧
      (S.card : ℤ)=t*(t-1)+3 ∧ (T.card : ℤ)=t*(t-1)+3 := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let S := pointsDividing L a
  let T := pointsDividing R a
  let X := restrictMat A S T
  let r (i : S) := ∑ j : T, A i.val j.val
  let c (j : T) := ∑ i : S, A i.val j.val
  let RR := restrictMat (rowLeave k A) S S
  let CC := restrictMat (colLeave k A) T T
  obtain ⟨x,hx⟩ := hfound
  let : Nonempty (↥S) := ⟨⟨x,(mem_pointsDividing L a x).mpr hx⟩⟩
  obtain ⟨e,he⟩ := original_match_cycle_components hA hk hsize
  obtain ⟨⟨u,i⟩,hxchart⟩ := L.allSites.surjective x
  let d := e u
  let j0 : Fin (R.len d) := ⟨0,by have := R.minLen d; omega⟩
  let y := R.allSites ⟨d,j0⟩
  have hy : pointLength R y∣a := by
    change pointLength R (R.allSites ⟨d,j0⟩)∣a
    rw [pointLength_chart]
    change R.len (e u)∣a
    rw [he u]
    change pointLength L x∣a at hx
    rw [←hxchart,pointLength_chart] at hx
    exact hx
  let : Nonempty (↥T) := ⟨⟨y,(mem_pointsDividing R a y).mpr hy⟩⟩
  have hcloseR := core_leave_closed (rowLeave k A) _ _ (rowLeave_binary hA) L a
  have hcloseC := core_leave_closed (colLeave k A) _ _ (rowLeave_binary hA.transpose) R a
  have hcloseCt : ∀ i j, i∈T → j∉T → colLeave k A j i=0 := by
    intro i j hi hj
    have he := congrArg (fun M : IMat I => M i j) (rowLeave_symm (k:=k) Aᵀ)
    exact he.trans (hcloseC i j hi hj)
  have hOutR : ∀ x x' y : I, x∈S → x'∈S → x≠x' → y∉T → ¬ (A x y=1 ∧ A x' y=1) := by
    intro x x' y h1 h2 hn h3
    exact actual_core_outside_single hA hsize a x x' y hn
      ((mem_pointsDividing L a x).mp h1) ((mem_pointsDividing L a x').mp h2) (fun hh => h3 ((mem_pointsDividing R a y).mpr hh))
  have hOutC : ∀ y y' x : I, y∈T → y'∈T → y≠y' → x∉S → ¬ (Aᵀ y x=1 ∧ Aᵀ y' x=1) := by
    intro y y' x h1 h2 hn h3 hh
    have hs := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
    have ht := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
    have hy1 : (R.rotation^a) y=y := (pointLength_fixed R y a).mpr ((mem_pointsDividing R a y).mp h1)
    have hy2 : (R.rotation^a) y'=y' := (pointLength_fixed R y' a).mpr ((mem_pointsDividing R a y').mp h2)
    have hx' : (L.rotation^a) x≠x := fun he => h3 ((mem_pointsDividing L a x).mpr ((pointLength_fixed L x a).mp he))
    have q1 := column_period_implies_row_period hA L.rotation R.rotation hs ht a x y hy1
    have q2 := column_period_implies_row_period hA L.rotation R.rotation hs ht a x y' hy2
    exact hA.no_rectangle hx'.symm hn hh.1 hh.2 (q1.trans hh.1) (q2.trans hh.2)
  have hGR := restrict_gram_actual hA S T hOutR
  have hGC := restrict_gram_actual hA.transpose T S hOutC
  have hGC' : Xᵀ*X=diagonal (fun j => c j-1)+(Matrix.of (fun _ _ => (1:ℤ)) : Matrix (↥T) (↥T) ℤ)-CC := by
    rw [show Xᵀ=restrictMat Aᵀ T S from rfl, ← Matrix.transpose_transpose X]
    exact hGC
  have hInt := restrict_intertwines_actual hA S T hcloseR hcloseCt
  have hRd := restrict_leave_sum S hcloseR (rowLeave_sum hA hsize)
  have hCd := restrict_leave_sum T hcloseC (rowLeave_sum hA.transpose hsize)
  have hrepR (i : S) : ∃ i', i'≠i ∧ r i'=r i := core_degree_partner hA hsize a i
  have hrepC (j : T) : ∃ j', j'≠j ∧ c j'=c j := by
    let z := R.rotation j.val
    have hlen : pointLength R j.val∣a := (mem_pointsDividing R a j.val).mp j.property
    have hz : z∈T := (mem_pointsDividing _ _ _).mpr (by rw [show z=R.rotation j.val from rfl,pointLength_rotate]; exact hlen)
    refine ⟨⟨z,hz⟩,?_,core_col_degree_rotate hA hsize a j.val⟩
    intro he
    have he' : R.rotation j.val=j.val := congrArg Subtype.val he
    have hh := (pointLength_fixed R j.val 1).mp (by simpa only [pow_one] using he')
    have h3 := pointLength_ge_three R j.val
    have hle := Nat.le_of_dvd (by decide : 0<1) hh
    omega
  have hbin (i : S) (j : T) : X i j=0 ∨ X i j=1 := hA.binary i.val j.val
  have hrect : ∀ (i i' : S) (j j' : T), i'≠i → j'≠j →
      ¬(X i j=1 ∧ X i j'=1 ∧ X i' j=1 ∧ X i' j'=1) := by
    intro i i' j j' hn hm h
    exact hA.no_rectangle (fun he => hn (Subtype.ext he.symm))
      (fun he => hm (Subtype.ext he.symm)) h.1 h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨t,hr,hc,hgR,hgC,hcs,hct⟩ := regular_stratum X RR CC r c
    (fun _ => rfl) (fun _ => rfl) hGR hGC' hInt hRd hCd hbin hrepR hrepC hrect
  exact ⟨t,hr,hc,hgR,hgC,by simpa only [Fintype.card_coe] using hcs,
    by simpa only [Fintype.card_coe] using hct⟩

end SymconfGeneral
#print axioms SymconfGeneral.actual_regular_core

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- Dual exterior exclusivity for arbitrary divisor-selected cores. -/
theorem actual_core_outside_single_dual {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (y y' x : I) (hne : y≠y')
    (hy : pointLength (originalRowLayout hA.transpose hsize) y∣a)
    (hy' : pointLength (originalRowLayout hA.transpose hsize) y'∣a)
    (hx : ¬ pointLength (originalRowLayout hA hsize) x∣a) :
    ¬ (A x y=1 ∧ A x y'=1) := by
  intro hh
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  have hs := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
  have ht := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
  have hy1 : (R.rotation^a) y=y := (pointLength_fixed R y a).mpr hy
  have hy2 : (R.rotation^a) y'=y' := (pointLength_fixed R y' a).mpr hy'
  have hx' : (L.rotation^a) x≠x := fun he => hx ((pointLength_fixed L x a).mp he)
  have q1 := column_period_implies_row_period hA L.rotation R.rotation hs ht a x y hy1
  have q2 := column_period_implies_row_period hA L.rotation R.rotation hs ht a x y' hy2
  exact hA.no_rectangle hx'.symm hne hh.1 hh.2 (q1.trans hh.1) (q2.trans hh.2)

/-- Degree increase is bounded by the literal number of columns added to a
larger core. This lemma only needs nested column sets and exterior exclusivity. -/
theorem subset_capacity_budget {A : IMat I} (hA : Incidence k A)
    (S T U : Finset I) (hTU : T⊆U) (t u : ℤ)
    (hr : ∀ i : S, ∑ j : T, A i.val j.val=t)
    (hru : ∀ i : S, ∑ j : U, A i.val j.val=u)
    (hout : ∀ (i i' : S) (y : I), i≠i' → y∉T →
      ¬(A i.val y=1 ∧ A i'.val y=1)) :
    (∀ _i : S, 0≤t ∧ t≤u) ∧
    (S.card : ℤ)*(u-t)≤ (U.card : ℤ)-(T.card : ℤ) := by
  classical
  let V := U \ T
  have hT (i : S) : (∑ y ∈ T, A i.val y)=t := by
    rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
    exact hr i
  have hU (i : S) : (∑ y ∈ U, A i.val y)=u := by
    rw [Finset.sum_subtype U (fun _ => Iff.rfl)]
    exact hru i
  have hV (i : S) : (∑ y ∈ V, A i.val y)=u-t := by
    have h := Finset.sum_sdiff hTU (f:=fun y => A i.val y)
    change (∑ y ∈ V, A i.val y) + (∑ y ∈ T, A i.val y) = ∑ y ∈ U, A i.val y at h
    rw [hT i,hU i] at h
    omega
  have hn (i : S) : 0≤t ∧ t≤u := by
    constructor
    · rw [←hr i]
      apply Finset.sum_nonneg
      intro y _
      rcases hA.binary i.val y.val with h|h <;> omega
    · have h : 0≤∑ y ∈ V, A i.val y := by
        apply Finset.sum_nonneg
        intro y _
        rcases hA.binary i.val y with h|h <;> omega
      rw [hV i] at h
      omega
  have hc (y : I) (hy : y∈V) : (∑ i : S, A i.val y)≤1 :=
    outside_count_le_one (fun i : S => A i.val y) (fun i => hA.binary i.val y)
      (fun i j h => hout i j y h (Finset.mem_sdiff.mp hy).2)
  have hv : (S.card : ℤ)*(u-t)≤(V.card : ℤ) := by
    calc
      (S.card : ℤ)*(u-t) = ∑ i : S, ∑ y ∈ V, A i.val y := by
        simp only [hV,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      _ = ∑ y ∈ V, ∑ i : S, A i.val y := Finset.sum_comm
      _ ≤ ∑ _y ∈ V, (1:ℤ) := Finset.sum_le_sum hc
      _ = (V.card : ℤ) := by simp
  have hcard : V.card = U.card-T.card := Finset.card_sdiff_of_subset hTU
  refine ⟨hn,?_⟩
  rw [hcard, Nat.cast_sub (Finset.card_le_card hTU)] at hv
  exact hv

/-- Common neighbor existence for rows of different cycle lengths. -/
theorem different_lengths_common {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (x z : I)
    (hne : pointLength (originalRowLayout hA hsize) x ≠ pointLength (originalRowLayout hA hsize) z) :
    ∃ y, A x y=1 ∧ A z y=1 := by
  have hxz : x≠z := fun h => hne (congrArg _ h)
  have hleave : rowLeave k A x z=0 := by
    rcases rowLeave_binary hA x z with h|h
    · exact h
    exact False.elim (hne (length_of_leave_edge (rowLeave k A) _ _ (originalRowLayout hA hsize) x z h))
  rw [rowLeave_offdiag (k:=k) (A:=A) hxz] at hleave
  have hc : (∑ y, A x y*A z y)=1 := by omega
  by_contra h
  have hz : (∑ y, A x y*A z y)=0 := by
    apply Finset.sum_eq_zero
    intro y _
    rcases hA.binary x y with h1|h1 <;> rcases hA.binary z y with h2|h2
    · simp [h1]
    · simp [h1]
    · simp [h2]
    · exact False.elim (h ⟨y,h1,h2⟩)
  omega

/-- For incomparable row periods, a common column has length dividing
their gcd or exactly their lcm. -/
theorem incomparable_common_gcd_or_lcm {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a b : ℕ)
    (hab : ¬ a∣b) (hba : ¬ b∣a)
    (x z y : I) (hx : pointLength (originalRowLayout hA hsize) x=a)
    (hz : pointLength (originalRowLayout hA hsize) z=b)
    (hxy : A x y=1) (hzy : A z y=1) :
    pointLength (originalRowLayout hA.transpose hsize) y∣Nat.gcd a b ∨
      pointLength (originalRowLayout hA.transpose hsize) y=Nat.lcm a b := by
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let c := pointLength R y
  have hne : x≠z := by
    intro h
    rw [h,hz] at hx
    exact hab (by rw [←hx])
  have hac : a∣c ∨ c∣a := by
    by_contra h
    push Not at h
    have h0 := actual_incomparable_zero hA hsize x y (by rw [hx]; exact h.1) (by rw [hx]; exact h.2)
    omega
  have hbc : b∣c ∨ c∣b := by
    by_contra h
    push Not at h
    have h0 := actual_incomparable_zero hA hsize z y (by rw [hz]; exact h.1) (by rw [hz]; exact h.2)
    omega
  rcases hac with ha|ha <;> rcases hbc with hb|hb
  · right
    have hcn : c∣Nat.lcm a b := by
      by_contra hd
      exact actual_core_outside_single hA hsize (Nat.lcm a b) x z y hne
        (by rw [hx]; exact Nat.dvd_lcm_left a b) (by rw [hz]; exact Nat.dvd_lcm_right a b) hd ⟨hxy,hzy⟩
    exact Nat.dvd_antisymm hcn (Nat.lcm_dvd ha hb)
  · exact False.elim (hab (dvd_trans ha hb))
  · exact False.elim (hba (dvd_trans hb ha))
  · exact Or.inl (Nat.dvd_gcd ha hb)

/-- The actual cycle periods are closed under lcm. -/
theorem actual_lengths_lcm {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a b : ℕ)
    (ha : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hb : ∃ z, pointLength (originalRowLayout hA hsize) z=b) :
    ∃ u, pointLength (originalRowLayout hA hsize) u=Nat.lcm a b := by
  classical
  by_cases hab : a∣b
  · simpa only [Nat.lcm_eq_right hab] using hb
  by_cases hba : b∣a
  · simpa only [Nat.lcm_eq_left hba] using ha
  obtain ⟨x,hx⟩ := ha
  obtain ⟨z,hz⟩ := hb
  let L := originalRowLayout hA hsize
  let z' := L.rotation z
  have hz' : pointLength L z'=b := (pointLength_rotate L z).trans hz
  have hne : a≠b := fun h => hab (h ▸ dvd_refl a)
  obtain ⟨y,hy,hzy⟩ := different_lengths_common hA hsize x z (by rw [hx,hz]; exact hne)
  obtain ⟨y',hy',hzy'⟩ := different_lengths_common hA hsize x z' (by rw [hx,hz']; exact hne)
  rcases incomparable_common_gcd_or_lcm hA hsize a b hab hba x z y hx hz hy hzy with h1|h1
  · rcases incomparable_common_gcd_or_lcm hA hsize a b hab hba x z' y' hx hz' hy' hzy' with h2|h2
    · have hxnot : ¬ pointLength L x∣Nat.gcd a b := by
        rw [hx]
        exact fun h => hab (dvd_trans h (Nat.gcd_dvd_right a b))
      have hyy' : y=y' := by
        by_contra h
        exact actual_core_outside_single_dual hA hsize (Nat.gcd a b) y y' x h h1 h2 hxnot ⟨hy,hy'⟩
      have hzz' : z≠z' := by
        intro h
        have hfix := (pointLength_fixed L z 1).mp (by simpa only [pow_one] using h.symm)
        have hge := pointLength_ge_three L z
        have hle := Nat.le_of_dvd (by decide : 0<1) hfix
        omega
      have hadj : rowLeave k A z z'=1 := (L.adj_iff_rotation z z').mpr (Or.inl rfl)
      rw [rowLeave_offdiag (k:=k) (A:=A) hzz'] at hadj
      have hsum : (∑ v, A z v*A z' v) ≥ A z y*A z' y := by
        exact Finset.single_le_sum (f:=fun v : I => A z v*A z' v) (fun v _ => by
          rcases hA.binary z v with h|h <;> rcases hA.binary z' v with h'|h' <;> simp [h,h']) (Finset.mem_univ y)
      rw [←hyy'] at hzy'
      rw [hzy,hzy'] at hsum
      omega
    · obtain ⟨u,hu⟩ := other_shore_point_length hA hk hsize y'
      exact ⟨u,hu.trans h2⟩
  · obtain ⟨u,hu⟩ := other_shore_point_length hA hk hsize y
    exact ⟨u,hu.trans h1⟩

end SymconfGeneral
#print axioms SymconfGeneral.subset_capacity_budget
#print axioms SymconfGeneral.actual_lengths_lcm

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

theorem pointsDividing_mono {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    {a b : ℕ} (h : a∣b) : pointsDividing L a ⊆ pointsDividing L b := by
  intro x hx
  exact (mem_pointsDividing L b x).mpr (dvd_trans ((mem_pointsDividing L a x).mp hx) h)

/-- Closure size increases and a proper nested pair incurs the degree gap. -/
theorem actual_nested_core_budget {A : IMat I} (hA : Incidence k A) (_hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) {a b : ℕ} (hab : a∣b)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a)
    (t u : ℤ)
    (hr : ∀ i : pointsDividing (originalRowLayout hA hsize) a,
      ∑ j : pointsDividing (originalRowLayout hA.transpose hsize) a, A i.val j.val=t)
    (hu : ∀ i : pointsDividing (originalRowLayout hA hsize) b,
      ∑ j : pointsDividing (originalRowLayout hA.transpose hsize) b, A i.val j.val=u)
    (htS : ((pointsDividing (originalRowLayout hA hsize) a).card : ℤ)=t*(t-1)+3)
    (htT : ((pointsDividing (originalRowLayout hA.transpose hsize) a).card : ℤ)=t*(t-1)+3)
    (huT : ((pointsDividing (originalRowLayout hA.transpose hsize) b).card : ℤ)=u*(u-1)+3) :
    0≤t ∧ t≤u ∧
    ((pointsDividing (originalRowLayout hA hsize) a).card : ℤ)*(u-t) ≤
      ((pointsDividing (originalRowLayout hA.transpose hsize) b).card : ℤ)-
      ((pointsDividing (originalRowLayout hA.transpose hsize) a).card : ℤ) ∧
    (t<u → (t-1)^2≤u-3) := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let S := pointsDividing L a
  let T := pointsDividing R a
  let U := pointsDividing R b
  have hST := pointsDividing_mono L hab
  have hTU := pointsDividing_mono R hab
  obtain ⟨x,hx⟩ := hfound
  let i0 : S := ⟨x,(mem_pointsDividing L a x).mpr hx⟩
  have hru (i : S) : (∑ j : U, A i.val j.val)=u :=
    hu ⟨i.val,hST i.property⟩
  have hout (i i' : S) (y : I) (hne : i≠i') (hy : y∉T) :
      ¬(A i.val y=1 ∧ A i'.val y=1) :=
    actual_core_outside_single hA hsize a i.val i'.val y
      (fun h => hne (Subtype.ext h)) ((mem_pointsDividing L a i.val).mp i.property)
      ((mem_pointsDividing L a i'.val).mp i'.property)
      (fun h => hy ((mem_pointsDividing R a y).mpr h))
  obtain ⟨hdeg,hcap⟩ := subset_capacity_budget hA S T U hTU t u hr hru hout
  refine ⟨(hdeg i0).1,(hdeg i0).2,hcap,?_⟩
  intro hlt
  apply capacity_gap u t (U.card : ℤ) (S.card : ℤ) huT htS hlt
  rw [mul_add,mul_one]
  change (S.card : ℤ)=t*(t-1)+3 at htS
  change (T.card : ℤ)=t*(t-1)+3 at htT
  omega

/-- Global exterior capacity and proper degree gap for any nonempty
divisor-selected core. -/
theorem actual_core_capacity {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a)
    (t : ℤ)
    (hr : ∀ i : pointsDividing (originalRowLayout hA hsize) a,
      ∑ j : pointsDividing (originalRowLayout hA.transpose hsize) a, A i.val j.val=t)
    (htS : ((pointsDividing (originalRowLayout hA hsize) a).card : ℤ)=t*(t-1)+3)
    (htT : ((pointsDividing (originalRowLayout hA.transpose hsize) a).card : ℤ)=t*(t-1)+3) :
    0≤t ∧ t≤k ∧
    ((pointsDividing (originalRowLayout hA hsize) a).card : ℤ)*(k-t) ≤
      (Fintype.card I : ℤ)-((pointsDividing (originalRowLayout hA.transpose hsize) a).card : ℤ) ∧
    (t=k ∨ (t-1)^2≤k-3) ∧
    (t=k ↔ ∀ x, pointLength (originalRowLayout hA hsize) x∣a) := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let S := pointsDividing L a
  let T := pointsDividing R a
  have h0 : pointsDividing R 0 = Finset.univ := by
    ext y
    simp [mem_pointsDividing]
  have hu : ∀ i : pointsDividing L 0, ∑ j : pointsDividing R 0, A i.val j.val=k := by
    intro i
    apply (sum_selected_eq (pointsDividing R 0) (fun y => A i.val y) (by
      intro y hy
      exact False.elim (hy ((mem_pointsDividing R 0 y).mpr (dvd_zero _))))).trans
    exact hA.rows i.val
  have huT : ((pointsDividing R 0).card : ℤ)=k*(k-1)+3 := by
    rw [h0,Finset.card_univ,hsize]
  obtain ⟨ht0,htk,hcap,hgap⟩ :=
    actual_nested_core_budget hA hk hsize (dvd_zero a) hfound t k hr hu htS htT huT
  change (S.card : ℤ)*(k-t) ≤ ((pointsDividing R 0).card : ℤ)-(T.card : ℤ) at hcap
  rw [h0,Finset.card_univ] at hcap
  refine ⟨ht0,htk,hcap,?_,?_⟩
  · by_cases h : t=k
    · exact Or.inl h
    · exact Or.inr (hgap (by omega))
  constructor
  · intro he z
    have hh : (S.card : ℤ)=(Fintype.card I : ℤ) := by rw [hsize,←he]; exact htS
    have hS : S=Finset.univ := S.eq_univ_of_card (by exact_mod_cast hh)
    exact (mem_pointsDividing L a z).mp (by rw [←show S=pointsDividing L a from rfl,hS]; simp)
  · intro h
    have hT : T=Finset.univ := by
      ext y
      refine ⟨fun _ => Finset.mem_univ _,fun _ => ?_⟩
      obtain ⟨x,hx⟩ := other_shore_point_length hA hk hsize y
      exact (mem_pointsDividing R a y).mpr (hx ▸ h x)
    obtain ⟨x,hx⟩ := hfound
    let i : S := ⟨x,(mem_pointsDividing L a x).mpr hx⟩
    have hsum := (sum_selected_eq T (fun y => A i.val y) (by
      intro y hy
      rw [hT] at hy
      exact False.elim (hy (Finset.mem_univ _)))).trans (hA.rows i.val)
    exact (hr i).symm.trans hsum

end SymconfGeneral
#print axioms SymconfGeneral.actual_nested_core_budget
#print axioms SymconfGeneral.actual_core_capacity

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- Literal square incidence after identifying the two selected shores.
Both Gram/leave identities are already given by actual_regular_core. -/
theorem actual_core_incidence {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a) :
    let S := pointsDividing (originalRowLayout hA hsize) a
    let T := pointsDividing (originalRowLayout hA.transpose hsize) a
    ∃ (t : ℤ) (e : (↥S) ≃ (↥T)),
      Incidence t (Matrix.of (fun i j : S => A i.val (e j).val)) ∧
      (S.card : ℤ)=t*(t-1)+3 ∧
      0≤t ∧ t≤k ∧ (t=k ∨ (t-1)^2≤k-3) := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let S := pointsDividing L a
  let T := pointsDividing R a
  obtain ⟨t,hr,hc,_hgR,_hgC,hS,hT⟩ := actual_regular_core hA hk hsize a hfound
  obtain ⟨ht0,htk,_hcap,hgap,_hfull⟩ := actual_core_capacity hA hk hsize a hfound t hr hS hT
  have hcard : Fintype.card (↥S)=Fintype.card (↥T) := by
    simp only [Fintype.card_coe]
    have h : (S.card : ℤ)=(T.card : ℤ) := hS.trans hT.symm
    exact_mod_cast h
  let e := Fintype.equivOfCardEq hcard
  refine ⟨t,e,?_,hS,ht0,htk,hgap⟩
  constructor
  · intro i j
    exact hA.binary i.val (e j).val
  · intro i
    change (∑ j : S, A i.val (e j).val)=t
    rw [Equiv.sum_comp e (fun j : T => A i.val j.val)]
    exact hr i
  · intro j
    exact hc (e j)
  · intro i i' hne
    change (∑ j : S, A i.val (e j).val * A i'.val (e j).val)≤1
    rw [Equiv.sum_comp e (fun j : T => A i.val j.val * A i'.val j.val)]
    change (∑ j : T, A i.val j.val * A i'.val j.val)≤1
    calc
      (∑ j : T, A i.val j.val * A i'.val j.val) =
          ∑ y ∈ T, A i.val y * A i'.val y := by
        rw [Finset.sum_subtype T (fun _ => Iff.rfl)]
      _ ≤ ∑ y : I, A i.val y * A i'.val y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        intro y _ _
        rcases hA.binary i.val y with h|h <;> rcases hA.binary i'.val y with h'|h' <;> simp [h,h']
      _ ≤ 1 := hA.overlap i.val i'.val (fun he => hne (Subtype.ext he))

/-- A proper nested pair has strict degree growth, even when the smallest
core has degree 0 or 1. -/
theorem actual_strict_core_nesting {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) {a b : ℕ} (hab : a∣b)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a)
    (hstrict : ∃ x, pointLength (originalRowLayout hA hsize) x∣b ∧
      ¬ pointLength (originalRowLayout hA hsize) x∣a) :
    let S := pointsDividing (originalRowLayout hA hsize) a
    let U := pointsDividing (originalRowLayout hA hsize) b
    ∃ t u : ℤ,
      (∀ i : S, ∑ j : pointsDividing (originalRowLayout hA.transpose hsize) a, A i.val j.val=t) ∧
      (∀ i : U, ∑ j : pointsDividing (originalRowLayout hA.transpose hsize) b, A i.val j.val=u) ∧
      (S.card : ℤ)=t*(t-1)+3 ∧ (U.card : ℤ)=u*(u-1)+3 ∧
      0≤t ∧ t<u ∧ (t-1)^2+2≤u-1 := by
  let L := originalRowLayout hA hsize
  let S := pointsDividing L a
  let U := pointsDividing L b
  obtain ⟨x,hx⟩ := hfound
  have hfound' : ∃ y, pointLength L y∣b := ⟨x,dvd_trans hx hab⟩
  obtain ⟨t,hr,_hc,_hgR,_hgC,hS,hT⟩ := actual_regular_core hA hk hsize a ⟨x,hx⟩
  obtain ⟨u,hu,_hcu,_hgRu,_hgCu,hU,hV⟩ := actual_regular_core hA hk hsize b hfound'
  obtain ⟨ht0,htu,_hcap,hgap⟩ := actual_nested_core_budget hA hk hsize hab ⟨x,hx⟩ t u hr hu hS hT hV
  obtain ⟨y,hy,hy'⟩ := hstrict
  have hss : S ⊂ U := Finset.ssubset_iff_subset_ne.mpr
    ⟨pointsDividing_mono L hab, fun h => hy' ((mem_pointsDividing L a y).mp (by
      change y∈S
      rw [h]
      exact (mem_pointsDividing L b y).mpr hy))⟩
  have hc : (S.card : ℤ)<(U.card : ℤ) := by exact_mod_cast Finset.card_lt_card hss
  have hlt : t<u := by
    by_contra h
    have he : t=u := by omega
    change (S.card : ℤ)=t*(t-1)+3 at hS
    change (U.card : ℤ)=u*(u-1)+3 at hU
    rw [he] at hS
    omega
  exact ⟨t,u,hr,hu,hS,hU,ht0,hlt,by have := hgap hlt; omega⟩

/-- Any nonempty divisor-selected ideal has a largest actual cycle period,
and that period divides the selected parameter. -/
theorem actual_core_maximum {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a) :
    ∃ x, pointLength (originalRowLayout hA hsize) x∣a ∧
      ∀ y, pointLength (originalRowLayout hA hsize) y∣a →
        pointLength (originalRowLayout hA hsize) y∣pointLength (originalRowLayout hA hsize) x := by
  classical
  let L := originalRowLayout hA hsize
  have aux (T : Finset I) : (∀ y∈T, pointLength L y∣a) →
      ∃ x, pointLength L x∣a ∧ ∀ y∈T, pointLength L y∣pointLength L x := by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨x,hx⟩ := hfound
      exact ⟨x,hx,by simp⟩
    | @insert z T hz ih =>
      intro h
      obtain ⟨x,hx,hmax⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      have hz' := h z (Finset.mem_insert_self z T)
      obtain ⟨w,hw⟩ := actual_lengths_lcm hA hk hsize (pointLength L x) (pointLength L z)
        ⟨x,rfl⟩ ⟨z,rfl⟩
      refine ⟨w,?_ ,?_⟩
      · rw [hw]
        exact Nat.lcm_dvd hx hz'
      · intro y hy
        rcases Finset.mem_insert.mp hy with he|he
        · rw [he,hw]
          exact Nat.dvd_lcm_right _ _
        · rw [hw]
          exact dvd_trans (hmax y he) (Nat.dvd_lcm_left _ _)
  obtain ⟨x,hx,hmax⟩ := aux (pointsDividing L a) (fun y hy => (mem_pointsDividing L a y).mp hy)
  exact ⟨x,hx,fun y hy => hmax y ((mem_pointsDividing L a y).mpr hy)⟩

/-- The set of actual periods has a maximum divisible by every period. -/
theorem actual_lengths_maximum {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) [Nonempty I] :
    ∃ x, ∀ y, pointLength (originalRowLayout hA hsize) y∣pointLength (originalRowLayout hA hsize) x := by
  obtain ⟨x,hx,hmax⟩ := actual_core_maximum hA hk hsize 0
    ⟨Classical.choice inferInstance,dvd_zero _⟩
  exact ⟨x,fun y => hmax y (dvd_zero _)⟩

/-- A nonempty ideal is precisely the ideal of its largest present period. -/
theorem actual_core_is_principal {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a) :
    ∃ x, pointLength (originalRowLayout hA hsize) x∣a ∧
      pointsDividing (originalRowLayout hA hsize) a =
        pointsDividing (originalRowLayout hA hsize) (pointLength (originalRowLayout hA hsize) x) := by
  classical
  let L := originalRowLayout hA hsize
  obtain ⟨x,hx,hmax⟩ := actual_core_maximum hA hk hsize a hfound
  refine ⟨x,hx,Finset.Subset.antisymm ?_ (pointsDividing_mono L hx)⟩
  intro y hy
  exact (mem_pointsDividing L _ y).mpr (hmax y ((mem_pointsDividing L a y).mp hy))

/-- Exact meet of divisor ideals, possibly empty. -/
theorem pointsDividing_gcd {G : SimpleGraph I} (L : Symconf59.CycleLayout G) (a b : ℕ) :
    pointsDividing L (Nat.gcd a b)=pointsDividing L a ∩ pointsDividing L b := by
  classical
  ext x
  rw [mem_pointsDividing,Finset.mem_inter,mem_pointsDividing,mem_pointsDividing]
  exact ⟨fun h => ⟨dvd_trans h (Nat.gcd_dvd_left a b),dvd_trans h (Nat.gcd_dvd_right a b)⟩,
    fun h => Nat.dvd_gcd h.1 h.2⟩

/-- For present parameters the lcm-ideal is exactly the least divisor ideal
containing the two input ideals. -/
theorem actual_core_join {G : SimpleGraph I} (L : Symconf59.CycleLayout G) (a b d : ℕ)
    (ha : ∃ x, pointLength L x=a) (hb : ∃ y, pointLength L y=b) :
    (pointsDividing L a⊆pointsDividing L d ∧ pointsDividing L b⊆pointsDividing L d)
      ↔ pointsDividing L (Nat.lcm a b)⊆pointsDividing L d := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    have h1 := (mem_pointsDividing L d x).mp (h.1 ((mem_pointsDividing L a x).mpr (by rw [hx])))
    have h2 := (mem_pointsDividing L d y).mp (h.2 ((mem_pointsDividing L b y).mpr (by rw [hy])))
    rw [hx] at h1
    rw [hy] at h2
    exact pointsDividing_mono L (Nat.lcm_dvd h1 h2)
  · intro h
    exact ⟨Finset.Subset.trans (pointsDividing_mono L (Nat.dvd_lcm_left a b)) h,
      Finset.Subset.trans (pointsDividing_mono L (Nat.dvd_lcm_right a b)) h⟩

end SymconfGeneral
#print axioms SymconfGeneral.actual_core_incidence
#print axioms SymconfGeneral.actual_strict_core_nesting
#print axioms SymconfGeneral.actual_core_maximum
#print axioms SymconfGeneral.actual_lengths_maximum
#print axioms SymconfGeneral.actual_core_is_principal
#print axioms SymconfGeneral.pointsDividing_gcd
#print axioms SymconfGeneral.actual_core_join

namespace SymconfGeneral
open scoped BigOperators

/-- Abstract double-exponential growth from the proved strict nested degree
inequality. s(i) is degree minus one. -/
theorem nested_chain_double_exponential (s : ℕ → ℤ) (r : ℕ)
    (hstep : ∀ i≤r, (s i)^2+2≤s (i+1)) :
    (2:ℤ)^(2^r : ℕ)≤s (r+1) := by
  induction r with
  | zero =>
    have h := hstep 0 (by omega)
    simp
    nlinarith [sq_nonneg (s 0)]
  | succ r ih =>
    have h := ih (fun i hi => hstep i (by omega))
    have hpos : 0≤(2:ℤ)^(2^r : ℕ) := by positivity
    have hsq : ((2:ℤ)^(2^r : ℕ))^2≤(s (r+1))^2 := by
      exact pow_le_pow_left₀ hpos h 2
    have hn := hstep (r+1) (by omega)
    rw [Nat.pow_succ, pow_mul]
    omega

end SymconfGeneral
#print axioms SymconfGeneral.nested_chain_double_exponential

namespace SymconfGeneral
open Matrix SimpleGraph
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- The global maximum is literally the lcm of all cycle periods, with
repeated vertices not affecting the finite lcm. -/
theorem actual_lengths_maximum_eq_lcm {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) [Nonempty I] :
    ∃ x, pointLength (originalRowLayout hA hsize) x =
      (Finset.univ : Finset I).lcm (pointLength (originalRowLayout hA hsize)) := by
  let L := originalRowLayout hA hsize
  obtain ⟨x,hx⟩ := actual_lengths_maximum hA hk hsize
  refine ⟨x,Nat.dvd_antisymm ?_ ?_⟩
  · exact Finset.dvd_lcm (Finset.mem_univ x)
  · exact Finset.lcm_dvd (fun y _ => hx y)

end SymconfGeneral
#print axioms SymconfGeneral.actual_lengths_maximum_eq_lcm
