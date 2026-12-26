module
public import ActualCoreParity
public import StrongCross

@[expose] public section
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- The degree of a nonempty actual divisor core, as a canonical function
of the parameter. Empty cores are assigned zero (never used as margin
constraints for a present parameter). -/
noncomputable def actualCoreDegree {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ) : ℤ := by
  classical
  exact if h : ∃ x, pointLength (originalRowLayout hA hsize) x∣a then
    Classical.choose (actual_regular_core hA hk hsize a h) else 0

theorem actualCoreDegree_row {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (x : I) (hx : pointLength (originalRowLayout hA hsize) x∣a) :
    (∑ y : pointsDividing (originalRowLayout hA.transpose hsize) a, A x y.val)=
      actualCoreDegree hA hk hsize a := by
  classical
  let h : ∃ x, pointLength (originalRowLayout hA hsize) x∣a := ⟨x,hx⟩
  unfold actualCoreDegree
  rw [dite_eq_left h]
  exact (Classical.choose_spec (actual_regular_core hA hk hsize a h)).1
    ⟨x,(mem_pointsDividing _ _ _).mpr hx⟩

/-- Literal row count into one column-length stratum. -/
noncomputable def rowLengthDegree {G : SimpleGraph I} (A : IMat I) (R : Symconf59.CycleLayout G)
    (x : I) (b : ℕ) : ℤ := ∑ y : I, if pointLength R y=b then A x y else 0

theorem rowLengthDegree_nonneg {G : SimpleGraph I} {A : IMat I} (hA : Incidence k A)
    (R : Symconf59.CycleLayout G) (x : I) (b : ℕ) :
    0≤rowLengthDegree A R x b := by
  unfold rowLengthDegree
  apply Finset.sum_nonneg
  intro y _
  split_ifs
  · rcases hA.binary x y with h|h <;> omega
  · omega

/-- Integer divisor zeta transform (same triangular uniqueness as the
parity version, but no characteristic-two restriction). -/
def degreeCum (P : Finset ℕ) (f : ℕ→ℤ) (b : ℕ) : ℤ :=
  ∑ a ∈ P, if a∣b then f a else 0

theorem degreeCum_unique (P : Finset ℕ) (f g : ℕ→ℤ)
    (hpos : ∀ a∈P, 0<a) (h : ∀ a∈P, degreeCum P f a=degreeCum P g a) :
    ∀ a∈P, f a=g a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    have he : (∑ b ∈ P.erase a, if b∣a then f b else 0)=
        ∑ b ∈ P.erase a, if b∣a then g b else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hd : b∣a
      · simp only [hd,ite_true]
        exact ih b (lt_of_le_of_ne (Nat.le_of_dvd (hpos a ha) hd) (Finset.mem_erase.mp hb).1)
          (Finset.mem_erase.mp hb).2
      · simp [hd]
    have hf := Finset.sum_erase_add P (fun b => if b∣a then f b else 0) ha
    have hg := Finset.sum_erase_add P (fun b => if b∣a then g b else 0) ha
    simp only [dvd_refl,ite_true] at hf hg
    have hh := h a ha
    unfold degreeCum at hh
    rw [←hf,←hg,he] at hh
    exact add_left_cancel hh

/-- Exact row-degree decomposition by the actual present periods. -/
theorem rowLengthDegree_cumulative {G : SimpleGraph I} (A : IMat I)
    (R : Symconf59.CycleLayout G) [Fintype G.ConnectedComponent] (x : I) (b : ℕ) :
    degreeCum (presentPeriods R) (rowLengthDegree A R x) b =
      ∑ y : pointsDividing R b, A x y.val := by
  classical
  unfold degreeCum rowLengthDegree
  calc
    (∑ a ∈ presentPeriods R, if a∣b then ∑ y : I, if pointLength R y=a then A x y else 0 else 0) =
        ∑ a ∈ presentPeriods R, ∑ y : I, (if a∣b ∧ pointLength R y=a then A x y else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a∣b <;> simp [h]
    _ = ∑ y : I, ∑ a ∈ presentPeriods R, (if a∣b ∧ pointLength R y=a then A x y else 0) :=
      Finset.sum_comm
    _ = ∑ y : I, (if pointLength R y∣b then A x y else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      have hh (a : ℕ) : (if a∣b ∧ pointLength R y=a then A x y else 0) =
          if pointLength R y=a then (if pointLength R y∣b then A x y else 0) else 0 := by
        by_cases h : pointLength R y=a
        · subst a; simp
        · simp [h]
      simp_rw [hh]
      rw [Finset.sum_ite_eq _ _ _,ite_eq_left ((presentPeriods_iff_point R _).mpr ⟨y,rfl⟩)]
    _ = ∑ y : pointsDividing R b, A x y.val := by
      let T := pointsDividing R b
      have hh := sum_selected_eq T (fun y => if pointLength R y∣b then A x y else 0)
        (fun y hy => by simp [show ¬ pointLength R y∣b from fun h => hy ((mem_pointsDividing R b y).mpr h)])
      rw [←hh]
      apply Finset.sum_congr rfl
      intro y _
      rw [ite_eq_left ((mem_pointsDividing R b y.val).mp y.property)]

/-- Actual incomparable row/column periods contribute zero to a stratum. -/
theorem rowLengthDegree_incomparable {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (x : I) (a b : ℕ)
    (hx : pointLength (originalRowLayout hA hsize) x=a)
    (hab : ¬a∣b) (hba : ¬b∣a) :
    rowLengthDegree A (originalRowLayout hA.transpose hsize) x b=0 := by
  unfold rowLengthDegree
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with hy
  · exact actual_incomparable_zero hA hsize x y (by rw [hx,hy]; exact hab) (by rw [hx,hy]; exact hba)
  · rfl

/-- The strict upper-divisor counts are the difference between the two
actual core margins. Their cumulative sums are independent of the chosen
row vertex even before any cycle-link count is introduced. -/
theorem actual_transition_cumulative {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent]
    (x : I) (a b : ℕ) (hx : pointLength (originalRowLayout hA hsize) x=a) :
    let R := originalRowLayout hA.transpose hsize
    degreeCum (presentPeriods R) (fun c => if a<c ∧ a∣c then rowLengthDegree A R x c else 0) b =
      if a∣b then actualCoreDegree hA hk hsize b-actualCoreDegree hA hk hsize a else 0 := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let P := presentPeriods R
  let f := rowLengthDegree A R x
  change degreeCum P (fun c => if a<c ∧ a∣c then f c else 0) b=_
  by_cases hab : a∣b
  · rw [ite_eq_left hab]
    have hcumB := rowLengthDegree_cumulative A R x b
    have hcumA := rowLengthDegree_cumulative A R x a
    rw [actualCoreDegree_row hA hk hsize b x (hx ▸ hab)] at hcumB
    rw [actualCoreDegree_row hA hk hsize a x (by rw [hx])] at hcumA
    rw [←hcumB,←hcumA]
    unfold degreeCum
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    have hpos : 0<a := by
      have hh := pointLength_ge_three L x
      change pointLength L x=a at hx
      omega
    by_cases hca : c∣a
    · have hcb : c∣b := dvd_trans hca hab
      have hna : ¬ a<c := by have := Nat.le_of_dvd hpos hca; omega
      simp [hca,hcb,hna]
    · by_cases hac : a∣c
      · have hlt : a<c := by
          have hpc := presentPeriods_positive R c hc
          have hle := Nat.le_of_dvd hpc hac
          have hne : a≠c := fun e => hca (e ▸ dvd_refl a)
          omega
        by_cases hcb : c∣b <;> simp [hca,hac,hlt,hcb,f]
      · have hz := rowLengthDegree_incomparable hA hsize x a c hx hac hca
        change rowLengthDegree A R x c=0 at hz
        by_cases hcb : c∣b <;> simp [f,hz,hac,hca,hcb]
  · rw [ite_eq_right hab]
    unfold degreeCum
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c∣b
    · have hn : ¬a∣c := fun h => hab (dvd_trans h hc)
      simp [hc,hn]
    · simp [hc]

/-- Transition weights are independent of any chosen actual row of the
same period, for every present strictly larger divisible column period. -/
theorem actual_transition_independent {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent]
    (x x' : I) (a b : ℕ)
    (hx : pointLength (originalRowLayout hA hsize) x=a)
    (hx' : pointLength (originalRowLayout hA hsize) x'=a)
    (hb : b∈presentPeriods (originalRowLayout hA.transpose hsize))
    (hlt : a<b) (hd : a∣b) :
    rowLengthDegree A (originalRowLayout hA.transpose hsize) x b =
      rowLengthDegree A (originalRowLayout hA.transpose hsize) x' b := by
  classical
  let R := originalRowLayout hA.transpose hsize
  let f := fun c => if a<c ∧ a∣c then rowLengthDegree A R x c else 0
  let g := fun c => if a<c ∧ a∣c then rowLengthDegree A R x' c else 0
  have h := degreeCum_unique (presentPeriods R) f g (presentPeriods_positive R) (by
    intro c _
    exact (actual_transition_cumulative hA hk hsize x a c hx).trans
      (actual_transition_cumulative hA hk hsize x' a c hx').symm) b hb
  simpa only [f,g,hlt,hd,and_self,ite_true] using h

/-- Canonical transition weight from any actual row of length a. -/
noncomputable def transitionWeight {G H : SimpleGraph I} (A : IMat I)
    (L : Symconf59.CycleLayout G) (R : Symconf59.CycleLayout H) (a b : ℕ) : ℤ := by
  classical
  exact if h : ∃ x, pointLength L x=a then rowLengthDegree A R (Classical.choose h) b else 0

theorem actual_transition_weight {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent]
    (x : I) (a b : ℕ) (hx : pointLength (originalRowLayout hA hsize) x=a)
    (hb : b∈presentPeriods (originalRowLayout hA.transpose hsize)) (hlt : a<b) (hd : a∣b) :
    rowLengthDegree A (originalRowLayout hA.transpose hsize) x b =
      transitionWeight A (originalRowLayout hA hsize) (originalRowLayout hA.transpose hsize) a b := by
  classical
  let h : ∃ x, pointLength (originalRowLayout hA hsize) x=a := ⟨x,hx⟩
  unfold transitionWeight
  rw [dite_eq_left h]
  exact actual_transition_independent hA hk hsize x (Classical.choose h) a b hx
    (Classical.choose_spec h) hb hlt hd

/-- The paper's exact transition recursion, before normalizing cycle loads. -/
theorem actual_transition_recursion {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent]
    (a b : ℕ) (ha : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hb : b∈presentPeriods (originalRowLayout hA.transpose hsize)) (hlt : a<b) (hd : a∣b) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    transitionWeight A L R a b = actualCoreDegree hA hk hsize b-actualCoreDegree hA hk hsize a-
      ∑ c ∈ (presentPeriods R).filter (fun c => a<c ∧ c<b ∧ a∣c ∧ c∣b),
        transitionWeight A L R a c := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let P := presentPeriods R
  obtain ⟨x,hx⟩ := ha
  let f (c : ℕ) := if c∣b then (if a<c ∧ a∣c then rowLengthDegree A R x c else 0) else 0
  have h := actual_transition_cumulative hA hk hsize x a b hx
  change (∑ c∈P,f c)=(if a∣b then _ else 0) at h
  rw [ite_eq_left hd] at h
  have hf := Finset.sum_erase_add P f hb
  rw [←hf] at h
  have hfb : f b=transitionWeight A L R a b := by
    simp only [f,dvd_refl,ite_true,hlt,hd,and_self]
    exact actual_transition_weight hA hk hsize x a b hx hb hlt hd
  rw [hfb] at h
  have hs : (∑ c∈P.erase b,f c) =
      ∑ c∈P.filter (fun c => a<c ∧ c<b ∧ a∣c ∧ c∣b),transitionWeight A L R a c := by
    rw [Finset.sum_filter]
    rw [←Finset.sum_erase_add P (fun c=>if a<c ∧ c<b ∧ a∣c ∧ c∣b then transitionWeight A L R a c else 0) hb]
    simp only [lt_irrefl,false_and,and_false,ite_false,add_zero]
    apply Finset.sum_congr rfl
    intro c hc
    by_cases hcb : c∣b
    · have hclt : c<b := lt_of_le_of_ne (Nat.le_of_dvd (presentPeriods_positive R b hb) hcb)
        (Finset.mem_erase.mp hc).1
      by_cases hca : a<c ∧ a∣c
      · have hw := actual_transition_weight hA hk hsize x a c hx (Finset.mem_erase.mp hc).2 hca.1 hca.2
        change rowLengthDegree A R x c=transitionWeight A L R a c at hw
        simp [f,hcb,hclt,hca.1,hca.2,hw]
      · simp [f,hcb,hclt,hca]
    · simp [f,hcb]
  rw [hs] at h
  exact eq_sub_of_add_eq (by simpa only [add_comm] using h)

/-- A literal whole-cycle link relation. -/
def cycleLinked {G H : SimpleGraph I} (A : IMat I)
    (L : Symconf59.CycleLayout G) (R : Symconf59.CycleLayout H)
    (c : G.ConnectedComponent) (d : H.ConnectedComponent) : Prop :=
  ∃ i : Fin (L.len c), ∃ j : Fin (R.len d), A (L.allSites ⟨c,i⟩) (R.allSites ⟨d,j⟩)=1

noncomputable local instance {G H : SimpleGraph I} (A : IMat I)
    (L : Symconf59.CycleLayout G) (R : Symconf59.CycleLayout H)
    (c : G.ConnectedComponent) (d : H.ConnectedComponent) : Decidable (cycleLinked A L R c d) :=
  Classical.propDecidable _

/-- Each column of a strictly longer cycle is either linked once or not
linked, and the binary indicator is constant along that cycle. -/
theorem actual_component_link_indicator {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (c : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (d : (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent)
    (hlt : (originalRowLayout hA hsize).len c < (originalRowLayout hA.transpose hsize).len d)
    (j : Fin ((originalRowLayout hA.transpose hsize).len d)) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    (∑ i : Fin (L.len c), A (L.allSites ⟨c,i⟩) (R.allSites ⟨d,j⟩)) =
      if cycleLinked A L R c d then 1 else 0 := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let g (y : I) : ℤ := ∑ i : Fin (L.len c), A (L.allSites ⟨c,i⟩) y
  have hpow (y : I) (m : ℕ) : g ((R.rotation^m) y)=g y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact (component_degree_rotate hA hsize c _).trans ih
  let z : Fin (R.len d) := ⟨0, Nat.lt_of_lt_of_le (by decide : 0<3) (R.minLen d)⟩
  have hz (j' : Fin (R.len d)) : g (R.allSites ⟨d,j'⟩)=g (R.allSites ⟨d,z⟩) := by
    let : NeZero (R.len d) := ⟨by have := R.minLen d; omega⟩
    have h := hpow (R.allSites ⟨d,z⟩) j'.val
    rw [R.rotation_pow] at h
    have hz0 : z=0 := rfl
    rw [hz0,zero_add] at h
    have hc : Fin.ofNat (R.len d) j'.val=j' := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt j'.isLt
    change g (R.allSites ⟨d,Fin.ofNat (R.len d) j'.val⟩)=g (R.allSites ⟨d,0⟩) at h
    rw [hc] at h
    simpa only [hz0] using h
  change g (R.allSites ⟨d,j⟩) = if cycleLinked A L R c d then 1 else 0
  by_cases hlink : cycleLinked A L R c d
  · rw [ite_eq_left hlink]
    obtain ⟨i0,j0,h0⟩ := hlink
    rw [hz j,←hz j0]
    have hu : g (R.allSites ⟨d,j0⟩)≤1 := by
      apply outside_count_le_one
      · intro i; exact hA.binary _ _
      · intro i i' hne
        apply actual_core_outside_single hA hsize (L.len c) _ _ _
        · intro he
          exact hne (eq_of_heq (Sigma.mk.inj_iff.mp (L.allSites.injective he)).2)
        · rw [pointLength_chart]
        · rw [pointLength_chart]
        · rw [pointLength_chart]
          intro hd
          change R.len d∣L.len c at hd
          have hle := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0<3) (L.minLen c)) hd
          change L.len c<R.len d at hlt
          omega
    have hl := Finset.single_le_sum (s:=Finset.univ) (f:=fun i : Fin (L.len c) =>
        A (L.allSites ⟨c,i⟩) (R.allSites ⟨d,j0⟩))
        (fun i _ => by rcases hA.binary (L.allSites ⟨c,i⟩) (R.allSites ⟨d,j0⟩) with e|e <;> omega)
        (Finset.mem_univ i0)
    change _≤g (R.allSites ⟨d,j0⟩) at hl
    omega
  · rw [ite_eq_right hlink]
    unfold g
    apply Finset.sum_eq_zero
    intro i _
    rcases hA.binary (L.allSites ⟨c,i⟩) (R.allSites ⟨d,j⟩) with h|h
    · exact h
    · exact False.elim (hlink ⟨i,j,h⟩)


/-- Integer count of length-b column components linked to c. -/
noncomputable def cycleLinkCount {G H : SimpleGraph I} [Fintype H.ConnectedComponent]
    (A : IMat I) (L : Symconf59.CycleLayout G) (R : Symconf59.CycleLayout H)
    (c : G.ConnectedComponent) (b : ℕ) : ℤ :=
  ∑ d : H.ConnectedComponent, if R.len d=b ∧ cycleLinked A L R c d then 1 else 0

theorem cycleLinkCount_nonneg {G H : SimpleGraph I} [Fintype H.ConnectedComponent]
    (A : IMat I) (L : Symconf59.CycleLayout G) (R : Symconf59.CycleLayout H)
    (c : G.ConnectedComponent) (b : ℕ) : 0≤cycleLinkCount A L R c b := by
  unfold cycleLinkCount
  apply Finset.sum_nonneg
  intro d _
  split_ifs <;> omega

/-- Exact literal edge double count from any row component into length b. -/
theorem actual_transition_edge_count {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent]
    (c : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (b : ℕ)
    (hb : b∈presentPeriods (originalRowLayout hA.transpose hsize))
    (hlt : (originalRowLayout hA hsize).len c < b) (hd : (originalRowLayout hA hsize).len c∣b) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    (L.len c:ℤ)*transitionWeight A L R (L.len c) b = (b:ℤ)*cycleLinkCount A L R c b := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let a := L.len c
  change (a:ℤ)*transitionWeight A L R a b = (b:ℤ)*cycleLinkCount A L R c b
  calc
    _ = ∑ i : Fin a, rowLengthDegree A R (L.allSites ⟨c,i⟩) b := by
      have h (i : Fin a) : rowLengthDegree A R (L.allSites ⟨c,i⟩) b =
          transitionWeight A L R a b :=
        actual_transition_weight hA hk hsize _ a b (pointLength_chart L c i) hb hlt hd
      simp [h]
    _ = ∑ y : I, ∑ i : Fin a, if pointLength R y=b then A (L.allSites ⟨c,i⟩) y else 0 := by
      unfold rowLengthDegree
      exact Finset.sum_comm
    _ = ∑ d, ∑ j : Fin (R.len d), ∑ i : Fin a,
          if R.len d=b then A (L.allSites ⟨c,i⟩) (R.allSites ⟨d,j⟩) else 0 := by
      let f (y : I) : ℤ := ∑ i : Fin a, if pointLength R y=b then A (L.allSites ⟨c,i⟩) y else 0
      change (∑ y,f y)=_
      rw [←Equiv.sum_comp R.allSites f,Fintype.sum_sigma]
      simp only [f,pointLength_chart]
    _ = ∑ d, if R.len d=b ∧ cycleLinked A L R c d then (b:ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hh : R.len d=b
      · have ht : L.len c<R.len d := hh.symm ▸ hlt
        simp only [hh,ite_true,true_and]
        have h (j : Fin (R.len d)) := actual_component_link_indicator hA hsize c d ht j
        -- Retain the dependent Fin index while rewriting the constant.
        change (∑ j : Fin (R.len d), ∑ i : Fin a, A (L.allSites ⟨c,i⟩) (R.allSites ⟨d,j⟩))=_
        rw [show (∑ j : Fin (R.len d), ∑ i : Fin a, A (L.allSites ⟨c,i⟩) (R.allSites ⟨d,j⟩)) =
          ∑ _j : Fin (R.len d), if cycleLinked A L R c d then (1:ℤ) else 0 from
            Finset.sum_congr rfl (fun j _ => h j)]
        split_ifs <;> simp [hh]
      · simp [hh]
    _ = _ := by
      unfold cycleLinkCount
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp

/-- Canonical normalized link count. The exact equation above proves no
rounding is involved. -/
noncomputable def transitionLinks {G H : SimpleGraph I} (A : IMat I)
    (L : Symconf59.CycleLayout G) (R : Symconf59.CycleLayout H) (a b : ℕ) : ℤ :=
  (a:ℤ)*transitionWeight A L R a b / (b:ℤ)

theorem actual_transition_links {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent]
    (c : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (b : ℕ)
    (hb : b∈presentPeriods (originalRowLayout hA.transpose hsize))
    (hlt : (originalRowLayout hA hsize).len c < b) (hd : (originalRowLayout hA hsize).len c∣b) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    transitionLinks A L R (L.len c) b=cycleLinkCount A L R c b := by
  classical
  dsimp only
  unfold transitionLinks
  rw [actual_transition_edge_count hA hk hsize c b hb hlt hd]
  have hn : (b:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt
    (presentPeriods_positive (originalRowLayout hA.transpose hsize) b hb))
  exact Int.mul_ediv_cancel_left _ hn


/-- Exterior occupancy: sum over actual row components. No column cycle
outside the divisor-selected core may be counted twice. -/
theorem actual_transition_component_occupancy {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent]
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent]
    (D b : ℕ) (hb : b∈presentPeriods (originalRowLayout hA.transpose hsize))
    (hout : ¬b∣D) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    (∑ c, if L.len c∣D ∧ L.len c<b ∧ L.len c∣b then
        transitionLinks A L R (L.len c) b else 0) ≤ (Symconf59.lengthCount R.len b:ℤ) := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let sel (c : _) := L.len c∣D ∧ L.len c<b ∧ L.len c∣b
  let f (c : _) (d : _) : ℤ := if sel c ∧ R.len d=b ∧ cycleLinked A L R c d then 1 else 0
  have hs : (∑ c, if sel c then transitionLinks A L R (L.len c) b else 0) =
      ∑ c, ∑ d, f c d := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : sel c
    · rw [ite_eq_left hc,actual_transition_links hA hk hsize c b hb hc.2.1 hc.2.2]
      unfold cycleLinkCount f
      simp only [hc,true_and]
      rfl
    · simp [hc,f]
  change (∑ c, if sel c then transitionLinks A L R (L.len c) b else 0)≤_
  rw [hs,Finset.sum_comm]
  have hu (d : _) : (∑ c,f c d) ≤ if R.len d=b then 1 else 0 := by
    by_cases hdb : R.len d=b
    · rw [ite_eq_left hdb]
      apply outside_count_le_one
      · intro c
        unfold f
        split_ifs <;> simp
      · intro c c' hne hh
        have h1 : sel c ∧ R.len d=b ∧ cycleLinked A L R c d := by
          simpa [f] using hh.1
        have h2 : sel c' ∧ R.len d=b ∧ cycleLinked A L R c' d := by
          simpa [f] using hh.2
        let j : Fin (R.len d) := ⟨0, Nat.lt_of_lt_of_le (by decide : 0<3) (R.minLen d)⟩
        let y := R.allSites ⟨d,j⟩
        have hy : ¬pointLength R y∣D := by
          change ¬pointLength R (R.allSites ⟨d,j⟩)∣D
          rw [pointLength_chart,hdb]
          exact hout
        have find (e : _) (he : sel e) (he' : cycleLinked A L R e d) :
            ∃ i : Fin (L.len e), A (L.allSites ⟨e,i⟩) y=1 := by
          have hlt : L.len e<R.len d := by rw [hdb]; exact he.2.1
          have hind := actual_component_link_indicator hA hsize e d hlt j
          change (∑ i : Fin (L.len e),A (L.allSites ⟨e,i⟩) y)=_ at hind
          rw [ite_eq_left he'] at hind
          by_contra hnone
          have hz : (∑ i : Fin (L.len e),A (L.allSites ⟨e,i⟩) y)=0 := by
            apply Finset.sum_eq_zero
            intro i _
            rcases hA.binary (L.allSites ⟨e,i⟩) y with h|h
            · exact h
            · exact False.elim (hnone ⟨i,h⟩)
          omega
        obtain ⟨i,hi⟩ := find c h1.1 h1.2.2
        obtain ⟨i',hi'⟩ := find c' h2.1 h2.2.2
        let x := L.allSites ⟨c,i⟩
        let x' := L.allSites ⟨c',i'⟩
        have hxx : x≠x' := fun he => hne (Sigma.mk.inj_iff.mp (L.allSites.injective he)).1
        have hx : pointLength L x∣D := by change pointLength L (L.allSites ⟨c,i⟩)∣D; rw [pointLength_chart]; exact h1.1.1
        have hx' : pointLength L x'∣D := by change pointLength L (L.allSites ⟨c',i'⟩)∣D; rw [pointLength_chart]; exact h2.1.1
        exact actual_core_outside_single hA hsize D x x' y hxx hx hx' hy ⟨hi,hi'⟩
    · simp [f,hdb]
  refine le_trans (Finset.sum_le_sum (fun d _ => hu d)) ?_
  change _≤(Symconf59.lengthCount R.len b:ℤ)
  unfold Symconf59.lengthCount
  rw [←Finset.sum_filter]
  simp

/-- Exact grouping of a function of the literal cycle lengths by
their actual multiplicities (no enumeration). -/
theorem sum_by_period {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (f : ℕ→ℤ) :
    (∑ c, f (L.len c)) =
      ∑ a∈presentPeriods L, (Symconf59.lengthCount L.len a:ℤ)*f a := by
  classical
  have he (a : ℕ) : (Symconf59.lengthCount L.len a:ℤ)*f a =
      ∑ c : G.ConnectedComponent, if L.len c=a then f a else 0 := by
    unfold Symconf59.lengthCount
    rw [←Finset.sum_filter]
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have hf (a : ℕ) : (if L.len c=a then f a else 0) =
      if L.len c=a then f (L.len c) else 0 := by split_ifs with hh <;> simp [hh]
  simp_rw [hf]
  rw [Finset.sum_ite_eq _ _ _,ite_eq_left ((presentPeriods_iff_length L _).mpr ⟨c,rfl⟩)]

/-- Normalized exterior occupancy exactly in the paper's multiplicities. -/
theorem actual_transition_occupancy {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent]
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent]
    (D b : ℕ) (hb : b∈presentPeriods (originalRowLayout hA.transpose hsize))
    (hout : ¬b∣D) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    (∑ a∈(presentPeriods L).filter (fun a => a∣D ∧ a<b ∧ a∣b),
        (Symconf59.lengthCount L.len a:ℤ)*transitionLinks A L R a b) ≤
      (Symconf59.lengthCount R.len b:ℤ) := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let f (a : ℕ) : ℤ := if a∣D ∧ a<b ∧ a∣b then transitionLinks A L R a b else 0
  have h := sum_by_period L f
  change (∑ c,f (L.len c))=_
    at h
  have hc := actual_transition_component_occupancy hA hk hsize D b hb hout
  change (∑ c,f (L.len c))≤_ at hc
  rw [h] at hc
  rw [Finset.sum_filter]
  convert hc using 1
  apply Finset.sum_congr rfl
  intro a _
  unfold f
  split_ifs
  · rfl
  · simp only [mul_zero]


/-- Present lengths coincide on both shores, since the literal leave
component matching preserves their full multiplicities. -/
theorem actual_transition_common_periods {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent]
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent] :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    presentPeriods L=presentPeriods R ∧ ∀ a, Symconf59.lengthCount L.len a=Symconf59.lengthCount R.len a := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  obtain ⟨e,he⟩ := original_match_cycle_components hA hk hsize
  change presentPeriods L=presentPeriods R ∧ _
  constructor
  · ext a
    rw [presentPeriods_iff_length,presentPeriods_iff_length]
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨e c,(he c).trans hc⟩
    · rintro ⟨d,hd⟩
      obtain ⟨c,hc⟩ := e.surjective d
      exact ⟨c,(he c).symm.trans (hc ▸ hd)⟩
  · intro a
    change Symconf59.lengthCount L.len a=Symconf59.lengthCount R.len a
    have h : (∑ c, if L.len c=a then (1:ℕ) else 0) =
        ∑ d, if R.len d=a then (1:ℕ) else 0 := by
      rw [←Equiv.sum_comp e (fun d => if R.len d=a then (1:ℕ) else 0)]
      apply Finset.sum_congr rfl
      intro c _
      rw [he c]
    simpa [←Finset.sum_filter,Symconf59.lengthCount] using h

/-- The actual present-pair normalization gives a nonnegative integer
s and exact equation a*w=b*s, not just a rounded quotient. -/
theorem actual_transition_normalization {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent]
    [Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent]
    (a b : ℕ) (ha : a∈presentPeriods (originalRowLayout hA hsize))
    (hb : b∈presentPeriods (originalRowLayout hA.transpose hsize))
    (hlt : a<b) (hd : a∣b) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    0≤transitionLinks A L R a b ∧
      (a:ℤ)*transitionWeight A L R a b=(b:ℤ)*transitionLinks A L R a b := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  obtain ⟨c,hc⟩ := (presentPeriods_iff_length L a).mp ha
  have hlt' : L.len c<b := hc ▸ hlt
  have hd' : L.len c∣b := hc ▸ hd
  have hl := actual_transition_links hA hk hsize c b hb hlt' hd'
  have he := actual_transition_edge_count hA hk hsize c b hb hlt' hd'
  change transitionLinks A L R (L.len c) b=cycleLinkCount A L R c b at hl
  change (L.len c:ℤ)*transitionWeight A L R (L.len c) b=(b:ℤ)*cycleLinkCount A L R c b at he
  rw [hc] at hl he
  rw [hl]
  exact ⟨cycleLinkCount_nonneg A L R c b,he⟩

end SymconfGeneral
#print axioms SymconfGeneral.actualCoreDegree_row
#print axioms SymconfGeneral.rowLengthDegree_cumulative
#print axioms SymconfGeneral.actual_transition_cumulative
#print axioms SymconfGeneral.actual_transition_independent
#print axioms SymconfGeneral.actual_transition_weight
#print axioms SymconfGeneral.actual_transition_recursion
#print axioms SymconfGeneral.actual_component_link_indicator
#print axioms SymconfGeneral.actual_transition_edge_count
#print axioms SymconfGeneral.actual_transition_links
#print axioms SymconfGeneral.actual_transition_component_occupancy
#print axioms SymconfGeneral.actual_transition_occupancy
#print axioms SymconfGeneral.actual_transition_common_periods
#print axioms SymconfGeneral.actual_transition_normalization

