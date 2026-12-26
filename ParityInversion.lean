module
public import DivisorLattice
public import Mathlib.Data.Finset.Powerset

@[expose] public section
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral
open scoped BigOperators

/-- The finite divisor-poset zeta transform over parity. -/
def parityCum (S : Finset ℕ) (f : ℕ → ZMod 2) (a : ℕ) : ZMod 2 :=
  ∑ b ∈ S, if b∣a then f b else 0

theorem parityCum_injective (S : Finset ℕ) (f g : ℕ → ZMod 2)
    (hpos : ∀ a∈S, 0<a) (h : ∀ a∈S, parityCum S f a = parityCum S g a) :
    ∀ a∈S, f a=g a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    have hs : (∑ b ∈ S.erase a, if b∣a then f b else 0) =
        ∑ b ∈ S.erase a, if b∣a then g b else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hd : b∣a
      · have hlt : b<a := lt_of_le_of_ne (Nat.le_of_dvd (hpos a ha) hd) (Finset.mem_erase.mp hb).1
        simp only [hd,ite_true]
        exact ih b hlt (Finset.mem_erase.mp hb).2
      · simp [hd]
    have hf := Finset.sum_erase_add S (fun b => if b∣a then f b else 0) ha
    have hg := Finset.sum_erase_add S (fun b => if b∣a then g b else 0) ha
    simp only [dvd_refl,ite_true] at hf hg
    have hh := h a ha
    unfold parityCum at hh
    rw [←hf,←hg,hs] at hh
    exact add_left_cancel hh

/-- Count labels with a given image, modulo two. -/
def parityFiber.{u_2} {X : Type u_2} (T : Finset X) (w : X → ℕ) (b : ℕ) : ZMod 2 :=
  ∑ u ∈ T, if w u=b then 1 else 0

/-- Cumulative parity of an image count equals the parity of labels whose
image divides the selected parameter. All images must be present. -/
theorem parityFiber_cumulative {X : Type*} (T : Finset X) (w : X → ℕ)
    (S : Finset ℕ) (hw : ∀ u∈T, w u∈S) (a : ℕ) :
    parityCum S (parityFiber T w) a =
      ((T.filter (fun u => w u∣a)).card : ZMod 2) := by
  classical
  unfold parityCum parityFiber
  calc
    (∑ b ∈ S, if b∣a then ∑ u ∈ T, (if w u=b then 1 else 0 : ZMod 2) else 0) =
      ∑ b ∈ S, ∑ u ∈ T, (if b∣a ∧ w u=b then 1 else 0 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : b∣a
        · simp [h]
        · simp [h]
    _ = ∑ u ∈ T, ∑ b ∈ S, (if b∣a ∧ w u=b then 1 else 0 : ZMod 2) := Finset.sum_comm
    _ = ∑ u ∈ T, (if w u∣a then 1 else 0 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hh (b : ℕ) : (if b∣a ∧ w u=b then 1 else 0 : ZMod 2) =
          if w u=b then (if w u∣a then 1 else 0) else 0 := by
        by_cases h : w u=b
        · subst b
          simp
        · simp [h]
      simp_rw [hh]
      rw [Finset.sum_ite_eq _ _ _,ite_eq_left (hw u hu)]
    _ = ((T.filter (fun u => w u∣a)).card : ZMod 2) := by
      rw [← Finset.sum_filter]
      simp

/-- The all-subsets lcm is present whenever S is closed under pairwise lcm
and the nonempty chosen set lies in S. -/
theorem finite_nonempty_lcm_mem (S U : Finset ℕ)
    (hjoin : ∀ a∈S, ∀ b∈S, Nat.lcm a b∈S)
    (hU : U⊆S) (hne : U.Nonempty) : U.lcm id∈S := by
  induction U using Finset.induction_on with
  | empty => simp at hne
  | @insert a U ha ih =>
    have haS := hU (Finset.mem_insert_self a U)
    have hUS : U⊆S := fun b hb => hU (Finset.mem_insert_of_mem hb)
    rw [Finset.lcm_insert]
    change Nat.lcm a (U.lcm id)∈S
    by_cases h : U.Nonempty
    · exact hjoin a haS _ (ih hUS h)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.lcm_empty,Nat.lcm_one_right]
      exact haS

/-- Restricting the lcm to divisors of a filters precisely the power set of
the original labels dividing a. -/
theorem powerset_lcm_filter (M : Finset ℕ) (a : ℕ) :
    (M.powerset.filter (fun U => U.lcm id∣a)) =
      (M.filter (fun b => b∣a)).powerset := by
  classical
  ext U
  simp only [Finset.mem_filter,Finset.mem_powerset,Finset.lcm_dvd_iff,id_eq]
  constructor
  · rintro ⟨h1,h2⟩ b hb
    exact Finset.mem_filter.mpr ⟨h1 hb,h2 b hb⟩
  · intro h
    exact ⟨fun b hb => (Finset.mem_filter.mp (h hb)).1,
      fun b hb => (Finset.mem_filter.mp (h hb)).2⟩

/-- Nonempty subsets have odd cardinality modulo two when at least one
label is available. -/
theorem parity_nonempty_powerset (M : Finset ℕ) (hM : M.Nonempty) :
    ((M.powerset.erase ∅).card : ZMod 2)=1 := by
  classical
  have h := Finset.card_erase_of_mem (Finset.empty_mem_powerset M)
  have hpos : 0<M.card := Finset.card_pos.mpr hM
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M.card≠0)
  rw [Finset.card_powerset,hn] at h
  have hpow : 1≤2^n.succ := Nat.one_le_pow _ _ (by decide)
  rw [h,Nat.cast_sub hpow,Nat.cast_pow]
  change (2:ZMod 2)^n.succ-1=1
  rw [pow_succ,show (2:ZMod 2)=0 by decide,mul_zero]
  decide

/-- The minimal-length subset correction has cumulative parity one. -/
theorem minimal_subset_parity_cumulative (S M : Finset ℕ)
    (hjoin : ∀ a∈S, ∀ b∈S, Nat.lcm a b∈S) (hMS : M⊆S)
    (a : ℕ) (hbelow : (M.filter (fun b => b∣a)).Nonempty) :
    parityCum S (parityFiber (M.powerset.erase ∅) (fun U => U.lcm id)) a=1 := by
  classical
  rw [parityFiber_cumulative (M.powerset.erase ∅) (fun U => U.lcm id) S
      (fun U hU => finite_nonempty_lcm_mem S U hjoin
        (fun b hb => hMS ((Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2) hb))
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1))]
  have h := powerset_lcm_filter M a
  have he : (M.powerset.erase ∅).filter (fun U => U.lcm id∣a) =
      (M.filter (fun b => b∣a)).powerset.erase ∅ := by
    ext U
    rw [←h]
    simp only [Finset.mem_filter,Finset.mem_erase]
    tauto
  rw [he]
  exact parity_nonempty_powerset _ hbelow

/-- All subsets of the immediate covers of the exceptional six-core:
cumulative parity is one at 6, zero at strict multiples and nonmultiples. -/
theorem six_cover_parity_cumulative (S C : Finset ℕ)
    (hjoin : ∀ a∈S, ∀ b∈S, Nat.lcm a b∈S) (hCS : C⊆S) (h6 : 6∈S)
    (hstrict : ∀ c∈C, 6∣c ∧ 6<c)
    (a : ℕ) (ha_pos : 0<a) (hcover : 6∣a → 6<a → (C.filter (fun b => b∣a)).Nonempty) :
    parityCum S (parityFiber C.powerset (fun U => Nat.lcm 6 (U.lcm id))) a=
      if a=6 then 1 else 0 := by
  classical
  have himg (U : Finset ℕ) (hU : U∈C.powerset) : Nat.lcm 6 (U.lcm id)∈S := by
    by_cases h : U.Nonempty
    · exact hjoin 6 h6 _ (finite_nonempty_lcm_mem S U hjoin
        (fun b hb => hCS ((Finset.mem_powerset.mp hU) hb)) h)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.lcm_empty,Nat.lcm_one_right]
      exact h6
  rw [parityFiber_cumulative C.powerset _ S himg]
  by_cases h : 6∣a
  · have hfilter : (C.powerset.filter (fun U => Nat.lcm 6 (U.lcm id)∣a)) =
        (C.filter (fun b => b∣a)).powerset := by
      rw [←powerset_lcm_filter C a]
      ext U
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => ⟨fun hh => dvd_trans (Nat.dvd_lcm_right _ _) hh,
        fun hh => Nat.lcm_dvd h hh⟩)
    rw [hfilter,Finset.card_powerset,Nat.cast_pow]
    by_cases ha : a=6
    · have he : C.filter (fun b => b∣a) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨hbC,hba⟩ := Finset.mem_filter.mp hb
        have hgt := (hstrict b hbC).2
        have hle := Nat.le_of_dvd (by omega : 0<a) hba
        omega
      rw [he,Finset.card_empty,ite_eq_left ha,pow_zero]
    · have hp := Finset.card_pos.mpr (hcover h (by
        have hle := Nat.le_of_dvd ha_pos h
        omega))
      rw [ite_eq_right ha]
      change (2:ZMod 2)^(C.filter (fun b => b∣a)).card=0
      rw [show (2:ZMod 2)=0 by decide,zero_pow (by omega : (C.filter (fun b => b∣a)).card≠0)]
  · have he : (C.powerset.filter (fun U => Nat.lcm 6 (U.lcm id)∣a)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro U hU
      exact h (dvd_trans (Nat.dvd_lcm_left _ _) (Finset.mem_filter.mp hU).2)
    have hne : a≠6 := by intro ha; exact h (by rw [ha])
    rw [he,Finset.card_empty,ite_eq_right hne]
    simp

end SymconfGeneral
#print axioms SymconfGeneral.parityCum_injective
#print axioms SymconfGeneral.parityFiber_cumulative
#print axioms SymconfGeneral.minimal_subset_parity_cumulative
#print axioms SymconfGeneral.six_cover_parity_cumulative

namespace SymconfGeneral
open scoped BigOperators

noncomputable def divisorMinima (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun m => ∀ b∈S, b∣m → b=m)

noncomputable def sixCovers (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun c => (6∣c ∧ 6<c) ∧ ∀ b∈S, (6∣b ∧ 6<b) → b∣c → b=c)

theorem divisorMinima_below_nonempty (S : Finset ℕ) (a : ℕ)
    (hpos : ∀ b∈S, 0<b) (ha : a∈S) :
    ((divisorMinima S).filter (fun b => b∣a)).Nonempty := by
  classical
  let T := S.filter (fun b => b∣a)
  have hT : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,dvd_refl a⟩⟩
  let m := T.min' hT
  have hm := Finset.mem_filter.mp (Finset.min'_mem T hT)
  refine ⟨m,Finset.mem_filter.mpr ⟨?_,hm.2⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨hm.1,?_⟩
  intro b hb hbm
  have hbt : b∈T := Finset.mem_filter.mpr ⟨hb,dvd_trans hbm hm.2⟩
  exact Nat.le_antisymm (Nat.le_of_dvd (hpos m hm.1) hbm) (Finset.min'_le T b hbt)

theorem sixCovers_below_nonempty (S : Finset ℕ) (a : ℕ)
    (hpos : ∀ b∈S, 0<b) (ha : a∈S) (h6 : 6∣a) (hlt : 6<a) :
    ((sixCovers S).filter (fun b => b∣a)).Nonempty := by
  classical
  let T := S.filter (fun b => (6∣b ∧ 6<b) ∧ b∣a)
  have hT : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,⟨h6,hlt⟩,dvd_refl a⟩⟩
  let m := T.min' hT
  have hm := Finset.mem_filter.mp (Finset.min'_mem T hT)
  refine ⟨m,Finset.mem_filter.mpr ⟨?_,hm.2.2⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨hm.1,hm.2.1,?_⟩
  intro b hb hbb hbm
  have hbt : b∈T := Finset.mem_filter.mpr ⟨hb,hbb,dvd_trans hbm hm.2.2⟩
  exact Nat.le_antisymm (Nat.le_of_dvd (hpos m hm.1) hbm) (Finset.min'_le T b hbt)

/-- Exact parity inversion on every finite lcm-closed positive period set,
conditionally on the cumulative parity law (the determinant step).
There is no assumed independence of minima or immediate covers. -/
theorem parity_inversion_of_cumulative (S : Finset ℕ) (n : ℕ → ZMod 2) (E : ZMod 2)
    (hpos : ∀ a∈S, 0<a)
    (hjoin : ∀ a∈S, ∀ b∈S, Nat.lcm a b∈S)
    (h6 : E≠0 → 6∈S)
    (hpar : ∀ a∈S, parityCum S n a=1+E*(if a=6 then 1 else 0)) :
    ∀ a∈S, n a =
      parityFiber ((divisorMinima S).powerset.erase ∅) (fun U => U.lcm id) a +
      E * parityFiber (sixCovers S).powerset (fun U => Nat.lcm 6 (U.lcm id)) a := by
  classical
  let f := parityFiber ((divisorMinima S).powerset.erase ∅) (fun U => U.lcm id)
  let g := parityFiber (sixCovers S).powerset (fun U => Nat.lcm 6 (U.lcm id))
  let h := fun a => f a+E*g a
  have hM : divisorMinima S⊆S := fun b hb => (Finset.mem_filter.mp hb).1
  have hC : sixCovers S⊆S := fun b hb => (Finset.mem_filter.mp hb).1
  have hCs : ∀ c∈sixCovers S, 6∣c ∧ 6<c := fun c hc => (Finset.mem_filter.mp hc).2.1
  apply parityCum_injective S n h hpos
  intro a ha
  have hf : parityCum S f a=1 :=
    minimal_subset_parity_cumulative S (divisorMinima S) hjoin hM a
      (divisorMinima_below_nonempty S a hpos ha)
  have hh : parityCum S h a=parityCum S f a + E*parityCum S g a := by
    unfold parityCum
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b∣a <;> simp [h,hb]
  rw [hpar a ha,hh,hf]
  by_cases hE : E=0
  · simp [hE]
  · rw [show parityCum S g a=if a=6 then 1 else 0 from
      six_cover_parity_cumulative S (sixCovers S) hjoin hC (h6 hE) hCs a (hpos a ha)
        (sixCovers_below_nonempty S a hpos ha)]

end SymconfGeneral
#print axioms SymconfGeneral.divisorMinima_below_nonempty
#print axioms SymconfGeneral.sixCovers_below_nonempty
#print axioms SymconfGeneral.parity_inversion_of_cumulative

namespace SymconfGeneral
open scoped BigOperators

theorem parityFiber_vanish {X : Type*} (T : Finset X) (w : X → ℕ) (a : ℕ)
    (h : ∀ u∈T, w u≠a) : parityFiber T w a=0 := by
  unfold parityFiber
  apply Finset.sum_eq_zero
  intro u hu
  simp [h u hu]

theorem finite_odd_lcm (U : Finset ℕ) (h : ∀ b∈U, Odd b) : Odd (U.lcm id) := by
  have hp : Odd (∏ b ∈ U, b) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a U)).mul (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))
  have hd : U.lcm id ∣ ∏ b ∈ U, b := Finset.lcm_dvd (fun b hb => Finset.dvd_prod_of_mem id hb)
  apply Nat.not_even_iff_odd.mp
  intro he
  exact (Nat.not_even_iff_odd.mpr hp) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hd))

/-- If the minima are odd, their parity contribution is supported on odd
periods. -/
theorem minima_parity_even_zero (S : Finset ℕ)
    (hodd : ∀ b∈divisorMinima S, Odd b) (a : ℕ) (ha : Even a) :
    parityFiber ((divisorMinima S).powerset.erase ∅) (fun U => U.lcm id) a=0 := by
  apply parityFiber_vanish
  intro U hU hEq
  have ho := finite_odd_lcm U (fun b hb => hodd b ((Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2) hb))
  rw [hEq] at ho
  exact (Nat.not_even_iff_odd.mpr ho) ha

/-- The exceptional-six contribution is supported on even periods. -/
theorem sixCovers_parity_odd_zero (S : Finset ℕ) (a : ℕ) (ha : Odd a) :
    parityFiber (sixCovers S).powerset (fun U => Nat.lcm 6 (U.lcm id)) a=0 := by
  apply parityFiber_vanish
  intro U _ hEq
  have h : 2∣a := by
    rw [←hEq]
    exact dvd_trans (by decide : 2∣6) (Nat.dvd_lcm_left _ _)
  exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr h)

end SymconfGeneral
#print axioms SymconfGeneral.minima_parity_even_zero
#print axioms SymconfGeneral.sixCovers_parity_odd_zero
