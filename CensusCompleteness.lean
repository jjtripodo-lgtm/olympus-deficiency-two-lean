module

public import CensusDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
set_option maxHeartbeats 0
section
open scoped BigOperators
namespace SymconfGeneral

def rowsBefore (n t : ℕ→ℕ) (m : ℕ) : List CensusRow :=
  (List.range m).filterMap (fun a => if 0<n a then some ⟨a,n a,t a⟩ else none)

theorem rowsBefore_succ (n t : ℕ→ℕ) (m : ℕ) :
    rowsBefore n t (m+1) =
      if 0<n m then rowsBefore n t m ++ [⟨m,n m,t m⟩] else rowsBefore n t m := by
  unfold rowsBefore
  rw [List.range_succ,List.filterMap_append]
  by_cases h : 0<n m <;> simp [h]

theorem rowBelow_rowsBefore (n t : ℕ→ℕ) (m b : ℕ) :
    rowBelow (rowsBefore n t m) b =
      ∑ a ∈ Finset.range m, if a∣b then a*n a else 0 := by
  induction m with
  | zero => simp [rowsBefore,rowBelow]
  | succ m ih =>
    rw [rowsBefore_succ,Finset.sum_range_succ]
    by_cases h : 0<n m
    · rw [ite_eq_left h]
      simp [rowBelow,List.map_append,List.sum_append] at ih ⊢
      rw [ih]
    · have hn : n m=0 := by omega
      rw [ite_eq_right h,ih]
      simp [hn]

theorem rowOrder_rowsBefore (n t : ℕ→ℕ) (m : ℕ) :
    rowOrder (rowsBefore n t m) = ∑ a ∈ Finset.range m,a*n a := by
  induction m with
  | zero => simp [rowsBefore,rowOrder]
  | succ m ih =>
    rw [rowsBefore_succ,Finset.sum_range_succ]
    by_cases h : 0<n m
    · rw [ite_eq_left h]
      simp [rowOrder,List.map_append,List.sum_append] at ih ⊢
      rw [ih]
    · have hn : n m=0 := by omega
      rw [ite_eq_right h,ih]
      simp [hn]

/-- Any positive actual strict period has its unique computable row
available from its cumulative size equation, with the prefix fixed. -/
theorem enumPrefix_complete (k L : ℕ) (n t : ℕ→ℕ) (m : ℕ)
    (h : ∀ a<m, 0<n a → 3≤a ∧ a<L ∧ a∣L ∧ t a≤6 ∧ (t a-1)^2≤k-3 ∧
      (∑ c∈Finset.range (a+1), if c∣a then c*n c else 0)=configOrder (t a)) :
    rowsBefore n t m∈enumPrefix k L m := by
  induction m with
  | zero => simp [rowsBefore,enumPrefix]
  | succ m ih =>
    have hp := ih (fun a ha hn => h a (by omega) hn)
    rw [enumPrefix,List.mem_flatMap]
    refine ⟨rowsBefore n t m,hp,?_⟩
    rw [rowsBefore_succ]
    by_cases hn : 0<n m
    · rw [ite_eq_left hn]
      obtain ⟨ha,hL,hd,ht,hgap,hsize⟩ := h m (by omega) hn
      unfold stepRow
      rw [ite_eq_left ⟨ha,hL,hd⟩]
      apply List.mem_cons_of_mem
      apply List.mem_filterMap.mpr
      refine ⟨t m,List.mem_range.mpr (by omega),?_⟩
      have he := rowBelow_rowsBefore n t m m
      rw [Finset.sum_range_succ] at hsize
      simp only [dvd_refl,ite_true] at hsize
      rw [←he] at hsize
      have hex : configOrder (t m)-rowBelow (rowsBefore n t m) m=m*n m := by omega
      have hmul : 0<m*n m := Nat.mul_pos (by omega) hn
      have hdiv : (configOrder (t m)-rowBelow (rowsBefore n t m) m)/m=n m := by
        rw [hex,Nat.mul_div_cancel_left _ (by omega : 0<m)]
      have hd' : m∣configOrder (t m)-rowBelow (rowsBefore n t m) m := by
        rw [hex]; exact dvd_mul_right _ _
      have hlt : rowBelow (rowsBefore n t m) m<configOrder (t m) := by omega
      dsimp only
      rw [ite_eq_left ⟨hgap,hlt,hd',by rw [hdiv]; exact hn⟩,hdiv]
    · rw [ite_eq_right hn]
      exact List.mem_cons_self

theorem candidateRows_complete (k L : ℕ) (n t : ℕ→ℕ) (nL : ℕ)
    (hL : 3≤L ∧ L≤configOrder k) (hpos : 0<nL)
    (h : ∀ a<34, 0<n a → 3≤a ∧ a<L ∧ a∣L ∧ t a≤6 ∧ (t a-1)^2≤k-3 ∧
      (∑ c∈Finset.range (a+1), if c∣a then c*n c else 0)=configOrder (t a))
    (horder : rowOrder (rowsBefore n t 34)+L*nL=configOrder k)
    (hpar : cumulativeParityOK (rowsBefore n t 34++[⟨L,nL,k⟩])=true)
    (htrans : shortTransitionOK (rowsBefore n t 34++[⟨L,nL,k⟩])=true) :
    rowsBefore n t 34++[⟨L,nL,k⟩]∈candidateRows k L := by
  unfold candidateRows
  rw [ite_eq_left hL,List.mem_filter]
  refine ⟨?_,by simp [hpar,htrans]⟩
  apply List.mem_filterMap.mpr
  refine ⟨rowsBefore n t 34,enumPrefix_complete k L n t 34 h,?_⟩
  unfold finishRows
  have hmul : 0<L*nL := Nat.mul_pos (by omega) hpos
  have he : configOrder k-rowOrder (rowsBefore n t 34)=L*nL := by omega
  rw [ite_eq_left ⟨by omega,by rw [he]; exact dvd_mul_right _ _⟩,he,Nat.mul_div_cancel_left _ (by omega : 0<L)]

theorem rowsBefore_mem (n t : ℕ→ℕ) (m : ℕ) (r : CensusRow) :
    r∈rowsBefore n t m ↔ r.a<m ∧ 0<n r.a ∧ r.n=n r.a ∧ r.t=t r.a := by
  unfold rowsBefore
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,he⟩
    have hlt := List.mem_range.mp ha
    split_ifs at he with h
    · have hr := Option.some.inj he
      subst r
      exact ⟨hlt,h,rfl,rfl⟩
  · rintro ⟨ha,hn,hcount,ht⟩
    refine ⟨r.a,List.mem_range.mpr ha,?_⟩
    rw [ite_eq_left hn]
    congr 1
    cases r
    simp_all

theorem countBelow_rowsBefore (n t : ℕ→ℕ) (m b : ℕ) :
    (((rowsBefore n t m).filter (fun r=>r.a∣b)).map (·.n)).sum =
      ∑ a∈Finset.range m, if a∣b then n a else 0 := by
  induction m with
  | zero => simp [rowsBefore]
  | succ m ih =>
    rw [rowsBefore_succ,Finset.sum_range_succ]
    by_cases h : 0<n m
    · rw [ite_eq_left h,List.filter_append,List.map_append,List.sum_append,ih]
      by_cases hd : m∣b <;> simp [hd]
    · have hn : n m=0 := by omega
      rw [ite_eq_right h,ih]
      simp [hn]

theorem countRowsBefore (n t : ℕ→ℕ) (m : ℕ) (p : ℕ→Prop) [DecidablePred p] :
    (((rowsBefore n t m).filter (fun r=>p r.a)).map (·.n)).sum =
      ∑ a∈Finset.range m, if p a then n a else 0 := by
  induction m with
  | zero => simp [rowsBefore]
  | succ m ih =>
    rw [rowsBefore_succ,Finset.sum_range_succ]
    by_cases h : 0<n m
    · rw [ite_eq_left h,List.filter_append,List.map_append,List.sum_append,ih]
      by_cases hd : p m <;> simp [hd]
    · have hn : n m=0 := by omega
      rw [ite_eq_right h,ih]
      simp [hn]

end SymconfGeneral

