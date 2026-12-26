module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Symconf59.CycleOrientation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Finset.Card

@[expose] public section
set_option linter.unusedSectionVars false

section
namespace SymconfGeneral
open Matrix
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev IMat (I : Type*) := Matrix I I ℤ

def onesMat : IMat I := Matrix.of (fun _ _ => 1)

/-- Only the real cycle step identities are needed; there is no invertibility
or spectral assumption on the incidence. -/
structure StepRegister (R : IMat I) where
  step : ℕ → IMat I
  zero : step 0 = (2:ℤ) • (1:IMat I)
  one : step 1 = R
  stepRec : ∀ n, step (n+2) = R * step (n+1) - step n

theorem step_intertwines {R C A : IMat I} (P : StepRegister R) (Q : StepRegister C)
    (h : R*A=A*C) : ∀ n, P.step n*A=A*Q.step n := by
  let D : ℕ → Prop := fun n => P.step n*A=A*Q.step n
  have h₀ : D 0 := by
    change P.step 0*A=A*Q.step 0
    rw [P.zero,Q.zero,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have h₁ : D 1 := by
    change P.step 1*A=A*Q.step 1
    rw [P.one,Q.one,h]
  have hstep : ∀ n, D n → D (n+1) → D (n+2) := by
    intro n hn hprev
    change P.step n*A=A*Q.step n at hn
    change P.step (n+1)*A=A*Q.step (n+1) at hprev
    change P.step (n+2)*A=A*Q.step (n+2)
    rw [P.stepRec,Q.stepRec,sub_mul,mul_sub,mul_assoc,hprev,← mul_assoc,h,mul_assoc,hn]
  have happ (n : ℕ) : D n ∧ D (n+1) := by
    induction n with
    | zero => exact ⟨h₀,h₁⟩
    | succ n ih => exact ⟨ih.2,hstep n ih.1 ih.2⟩
  exact fun n => (happ n).1

/-- General all-degree exact trace transport from literal integer Grams,
margins and leave intertwiner. The auxiliary B=kAᵀ−J removes the need
for any step-on-ones premise. -/
theorem trace_step_agrees (A R C : IMat I) (k : ℤ) (hk : k ≠ 0)
    (hr : ∀ i, ∑ j, A i j = k) (hc : ∀ j, ∑ i, A i j = k)
    (hR : A*Aᵀ = (k-1) • (1:IMat I) + onesMat - R)
    (hC : Aᵀ*A = (k-1) • (1:IMat I) + onesMat - C)
    (hInt : R*A=A*C)
    (P : StepRegister R) (Q : StepRegister C) :
    ∀ n, Matrix.trace (P.step n) = Matrix.trace (Q.step n) := by
  let B : IMat I := k • Aᵀ - onesMat
  have hAJ : A*onesMat=k•onesMat := by
    ext i j
    simp [Matrix.mul_apply,onesMat,hr]
  have hJA : onesMat*A=k•onesMat := by
    ext i j
    simp [Matrix.mul_apply,onesMat,hc]
  have hAB : A*B=k•((k-1)•(1:IMat I)-R) := by
    dsimp [B]
    rw [Matrix.mul_sub,mul_smul_comm,hAJ,hR,smul_sub,smul_add,smul_sub]
    abel
  have hBA : B*A=k•((k-1)•(1:IMat I)-C) := by
    dsimp [B]
    rw [Matrix.sub_mul,smul_mul_assoc,hJA,hC,smul_sub,smul_add,smul_sub]
    abel
  have htr : ∀ n, Matrix.trace (P.step n*(A*B))=Matrix.trace (Q.step n*(B*A)) := by
    intro n
    rw [←mul_assoc,step_intertwines P Q hInt n,mul_assoc,Matrix.trace_mul_comm A,mul_assoc]
  have he (n : ℕ) :
      (k-1)*Matrix.trace (P.step n)-Matrix.trace (P.step n*R)=
        (k-1)*Matrix.trace (Q.step n)-Matrix.trace (Q.step n*C) := by
    have h := htr n
    rw [hAB,hBA,mul_smul_comm,mul_smul_comm,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,mul_one] at h
    simp only [Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul] at h
    exact mul_left_cancel₀ hk h
  have htP (n : ℕ) : Matrix.trace (P.step (n+2))+Matrix.trace (P.step n)=
      Matrix.trace (P.step (n+1)*R) := by
    rw [P.stepRec,Matrix.trace_sub,Matrix.trace_mul_comm R,sub_add_cancel]
  have htQ (n : ℕ) : Matrix.trace (Q.step (n+2))+Matrix.trace (Q.step n)=
      Matrix.trace (Q.step (n+1)*C) := by
    rw [Q.stepRec,Matrix.trace_sub,Matrix.trace_mul_comm C,sub_add_cancel]
  let D : ℕ → Prop := fun n => Matrix.trace (P.step n)=Matrix.trace (Q.step n)
  have d₀ : D 0 := by
    change Matrix.trace (P.step 0)=Matrix.trace (Q.step 0)
    rw [P.zero,Q.zero]
  have d₁ : D 1 := by
    change Matrix.trace (P.step 1)=Matrix.trace (Q.step 1)
    rw [P.one,Q.one]
    rw [← P.one, ← Q.one]
    have hh := he 0
    rw [P.zero,Q.zero,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul] at hh
    simp only [Matrix.trace_smul,smul_eq_mul] at hh
    rw [P.one,Q.one]
    omega
  have hstep : ∀ n, D n → D (n+1) → D (n+2) := by
    intro n hd hp
    change Matrix.trace (P.step n)=Matrix.trace (Q.step n) at hd
    change Matrix.trace (P.step (n+1))=Matrix.trace (Q.step (n+1)) at hp
    change Matrix.trace (P.step (n+2))=Matrix.trace (Q.step (n+2))
    have hh := he (n+1)
    linear_combination (-hh)+(k-1)*hp+htP n-htQ n-hd
  have hs (n : ℕ) : D n ∧ D (n+1) := by
    induction n with
    | zero => exact ⟨d₀,d₁⟩
    | succ n ih => exact ⟨ih.2,hstep n ih.1 ih.2⟩
  exact fun n => (hs n).1

variable {k : ℤ}

structure Incidence (k : ℤ) (A : IMat I) : Prop where
  binary : ∀ i j, A i j=0 ∨ A i j=1
  rows : ∀ i, (∑ j, A i j)=k
  cols : ∀ j, (∑ i, A i j)=k
  overlap : ∀ i i', i≠i' → (∑ j,A i j*A i' j)≤1

def common (f g : I → ℤ) : Finset I :=
  Finset.univ.filter (fun t => f t=1 ∧ g t=1)

theorem product_eq_indicator (f g : I → ℤ)
    (hf : ∀ t, f t=0 ∨ f t=1) (hg : ∀ t,g t=0 ∨ g t=1) (t : I) :
    f t*g t=(if f t=1 ∧ g t=1 then 1 else 0 : ℤ) := by
  rcases hf t with h|h <;> rcases hg t with h'|h' <;> simp [h,h']

theorem overlap_card (f g : I → ℤ)
    (hf : ∀ t, f t=0 ∨ f t=1) (hg : ∀ t,g t=0 ∨ g t=1) :
    (∑ t,f t*g t)=((common f g).card:ℤ) := by
  simp only [product_eq_indicator f g hf hg, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, common]

/-- Literal row-overlap excludes every actual 2×2 all-one submatrix. -/
theorem Incidence.no_rectangle {A : IMat I} (h : Incidence k A)
    {i i' j j' : I} (hi : i≠i') (hj : j≠j')
    (hij : A i j=1) (hij' : A i j'=1) (hi'j : A i' j=1) (hi'j' : A i' j'=1) : False := by
  have hsub : ({j,j'}:Finset I) ⊆ common (A i) (A i') := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · simp [common,hij,hi'j]
    · simp [common,hij',hi'j']
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hj),Finset.card_singleton] at hc
  have hb := h.overlap i i' hi
  rw [overlap_card _ _ (h.binary i) (h.binary i')] at hb
  omega

/-- The column-overlap condition follows from the given row-overlap
condition; it is not an extra incidence hypothesis. -/
theorem Incidence.transpose {A : IMat I} (h : Incidence k A) : Incidence k Aᵀ := by
  refine ⟨fun i j => h.binary j i,h.cols,h.rows,?_⟩
  intro j j' hj
  change (∑ i,A i j*A i j')≤1
  rw [overlap_card _ _ (fun i => h.binary i j) (fun i => h.binary i j')]
  by_contra hh
  have hc : 1 < (common (fun i => A i j) (fun i => A i j')).card := by omega
  obtain ⟨i,hi,i',hi',hne⟩ := Finset.one_lt_card.mp hc
  simp only [common,Finset.mem_filter,Finset.mem_univ,true_and] at hi hi'
  exact h.no_rectangle hne hj hi.1 hi.2 hi'.1 hi'.2

def rowLeave (k : ℤ) (A : IMat I) : IMat I := (k-1) • (1 : IMat I)+onesMat-A*Aᵀ

def colLeave (k : ℤ) (A : IMat I) : IMat I := rowLeave k Aᵀ

/-- Literal Gram identities on the row and column sets. -/
theorem row_gram_eq (A : IMat I) : A*Aᵀ=(k-1) • (1 : IMat I)+onesMat-rowLeave k A := by
  unfold rowLeave
  abel

theorem col_gram_eq (A : IMat I) : Aᵀ*A=(k-1) • (1 : IMat I)+onesMat-colLeave k A := by
  simpa only [colLeave,Matrix.transpose_transpose] using (row_gram_eq (k:=k) Aᵀ)

theorem row_gram_entry (A : IMat I) (i j : I) : (A*Aᵀ) i j=∑ q,A i q*A j q := rfl

theorem row_gram_diag {A : IMat I} (h : Incidence k A) (i : I) : (A*Aᵀ) i i=k := by
  rw [row_gram_entry,← h.rows i]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases h.binary i j with h0|h1
  · simp [h0]
  · simp [h1]

theorem rowLeave_diag {A : IMat I} (h : Incidence k A) (i : I) : rowLeave k A i i=0 := by
  change (k-1) * (1 : IMat I) i i+onesMat i i-(A*Aᵀ) i i=0
  rw [Matrix.one_apply_eq, row_gram_diag h]
  simp [onesMat]

theorem rowLeave_offdiag {A : IMat I} {i j : I} (hij : i≠j) :
    rowLeave k A i j=1-∑ q,A i q*A j q := by
  change (k-1) * (1 : IMat I) i j+onesMat i j-(A*Aᵀ) i j=_
  rw [Matrix.one_apply_ne hij,mul_zero,zero_add,row_gram_entry]
  rfl

theorem rowLeave_binary {A : IMat I} (h : Incidence k A) (i j : I) :
    rowLeave k A i j=0 ∨ rowLeave k A i j=1 := by
  by_cases he : i=j
  · subst j
    exact Or.inl (rowLeave_diag h i)
  rw [rowLeave_offdiag he]
  have hn : 0≤∑ q,A i q*A j q := by
    rw [overlap_card _ _ (h.binary i) (h.binary j)]
    exact_mod_cast Nat.zero_le _
  have ho := h.overlap i j he
  omega

theorem rowLeave_symm (A : IMat I) : (rowLeave k A)ᵀ=rowLeave k A := by
  rw [rowLeave,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_one,Matrix.transpose_mul,Matrix.transpose_transpose]
  rfl

theorem row_gram_sum {A : IMat I} (h : Incidence k A) (i : I) : (∑ j,(A*Aᵀ) i j)=k*k := by
  simp only [row_gram_entry]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,h.cols]
  rw [← Finset.sum_mul,h.rows]

theorem rowLeave_sum {A : IMat I} (h : Incidence k A) (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (i : I) : (∑ j,rowLeave k A i j)=2 := by
  change (∑ j,((k-1) * (1 : IMat I) i j+onesMat i j-(A*Aᵀ) i j))=2
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,row_gram_sum h]
  have hI : (∑ j,(1 : IMat I) i j)=1 := by simp [Matrix.one_apply]
  have hJ : (∑ j,onesMat i j)=(Fintype.card I : ℤ) := by simp [onesMat,Finset.sum_const]
  rw [hI,hJ,hsize]
  ring

/-- The complete original leave conditions on both sides. -/
theorem binary_simple_two_regular_leave {A : IMat I} (h : Incidence k A) (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) :
    (∀ i j, rowLeave k A i j=0 ∨ rowLeave k A i j=1) ∧
    (∀ i j, colLeave k A i j=0 ∨ colLeave k A i j=1) ∧
    (∀ i, rowLeave k A i i=0 ∧ colLeave k A i i=0) ∧
    (rowLeave k A)ᵀ=rowLeave k A ∧ (colLeave k A)ᵀ=colLeave k A ∧
    ∀ i, (∑ j,rowLeave k A i j)=2 ∧ (∑ j,colLeave k A i j)=2 :=
  ⟨rowLeave_binary h,rowLeave_binary h.transpose,fun i => ⟨rowLeave_diag h i,rowLeave_diag h.transpose i⟩,
    rowLeave_symm A,rowLeave_symm Aᵀ,fun i => ⟨rowLeave_sum h hsize i,rowLeave_sum h.transpose hsize i⟩⟩

/-- Associativity gives the exact original intertwining, without assuming
either invertibility or conjugacy of the two leave graphs. -/
theorem leave_intertwines {A : IMat I} (h : Incidence k A) :
    rowLeave k A*A=A*colLeave k A := by
  have hJ : onesMat*A=A*onesMat := by
    ext i j
    simp only [Matrix.mul_apply,onesMat,Matrix.of_apply,one_mul,mul_one,h.cols,h.rows]
  have hM : (A*Aᵀ)*A=A*(Aᵀ*A) := mul_assoc _ _ _
  unfold colLeave
  rw [rowLeave,rowLeave,Matrix.transpose_transpose,sub_mul,add_mul,mul_sub,mul_add,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hJ,hM]


/-- The general trace endpoint from original incidence rather than supplied
Gram identities. Only actual cycle-step registers need to be built. -/
theorem incidence_trace_step_agrees {A : IMat I} (h : Incidence k A) (hk : k ≠ 0)
    (P : StepRegister (rowLeave k A)) (Q : StepRegister (colLeave k A)) :
    ∀ n, Matrix.trace (P.step n) = Matrix.trace (Q.step n) :=
  trace_step_agrees A (rowLeave k A) (colLeave k A) k hk h.rows h.cols
    (row_gram_eq A) (col_gram_eq A) (leave_intertwines h) P Q

end SymconfGeneral
#print axioms SymconfGeneral.step_intertwines
#print axioms SymconfGeneral.trace_step_agrees
#print axioms SymconfGeneral.binary_simple_two_regular_leave
#print axioms SymconfGeneral.leave_intertwines
#print axioms SymconfGeneral.incidence_trace_step_agrees
#print axioms SymconfGeneral.Incidence.no_rectangle
#print axioms SymconfGeneral.Incidence.transpose
#print axioms SymconfGeneral.row_gram_eq
#print axioms SymconfGeneral.col_gram_eq
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
def leaveGraph (M : IMat I) (hdiag : ∀i,M i i=0) (hs : Mᵀ=M) : SimpleGraph I where
  Adj i j := M i j=1
  symm := by
    constructor
    intro i j h
    have he := congrArg (fun (B : IMat I) => B i j) hs
    exact he.trans h
  loopless := ⟨by
    intro i h
    change M i i=1 at h
    rw [hdiag] at h
    contradiction⟩

theorem int_count_ones (f : I → ℤ) (h : ∀ i, f i=0 ∨ f i=1) :
    (∑ i,f i)=((Finset.univ.filter (fun i=>f i=1)).card:ℤ) := by
  have h' (i : I) : f i=(if f i=1 then 1 else 0 : ℤ) := by
    rcases h i with h | h <;> simp [h]
  calc
    _ = ∑ i, (if f i=1 then 1 else 0 : ℤ) := Finset.sum_congr rfl (fun i _ => h' i)
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem binary_leave_graph_two_regular (M : IMat I)
    (hdiag : ∀i,M i i=0) (hs : Mᵀ=M) (hb : ∀i j,M i j=0 ∨ M i j=1)
    (hm : ∀i,(∑ j,M i j)=2) :
    ∀ i, ((leaveGraph M hdiag hs).neighborSet i).ncard=2 := by
  intro i
  let S := (leaveGraph M hdiag hs).neighborSet i
  have he : S.toFinite.toFinset=Finset.univ.filter (fun j => M i j=1) := by
    ext j
    simp [S,leaveGraph,SimpleGraph.mem_neighborSet]
  calc
    S.ncard = S.toFinite.toFinset.card := Set.ncard_eq_toFinset_card _ _
    _ = (Finset.univ.filter (fun j => M i j=1)).card := by rw [he]
    _ = 2 := by
      have h := int_count_ones (M i) (hb i)
      rw [hm] at h
      omega

theorem both_cycle_conditions (M : IMat I)
    (hd : ∀i,M i i=0) (hs : Mᵀ=M) (hb : ∀ i j,M i j=0 ∨ M i j=1)
    (hR : ∀i,(∑j,M i j)=2) :
    (leaveGraph M hd hs).IsCycles ∧ ∀v, ((leaveGraph M hd hs).neighborSet v).Nonempty := by
  have hk := binary_leave_graph_two_regular M hd hs hb hR
  exact ⟨fun {_} _ => hk _,fun v => Set.nonempty_of_ncard_ne_zero (by rw [hk]; decide)⟩


def permMat (s : Equiv.Perm I) : IMat I :=
  Matrix.of (fun i j => if j=s i then 1 else 0)

theorem permMat_left (s : Equiv.Perm I) (B : IMat I) (i j : I) :
    (permMat s*B) i j=B (s i) j := by
  simp [Matrix.mul_apply,permMat,ite_mul]

theorem permMat_right (s : Equiv.Perm I) (B : IMat I) (i j : I) :
    (B*permMat s) i j=B i (s⁻¹ j) := by
  have h (q : I) : (j=s q) ↔ q=s⁻¹ j := by
    change (j=s q) ↔ q=s.symm j
    constructor
    · intro e
      rw [e,s.symm_apply_apply]
    · intro e
      rw [e,s.apply_symm_apply]
  simp [Matrix.mul_apply,permMat,mul_ite,h]

theorem permMat_mul (s t : Equiv.Perm I) :
    permMat s*permMat t=permMat (t*s) := by
  ext i j
  rw [permMat_left]
  rfl

theorem permMat_one : permMat (1 : Equiv.Perm I)=1 := by
  ext i j
  simp [permMat,Matrix.one_apply,eq_comm]

def symmetricStep (s : Equiv.Perm I) (n : ℕ) : IMat I :=
  permMat (s^n)+permMat ((s⁻¹)^n)

theorem symmetricStep_succ (s : Equiv.Perm I) (n : ℕ) :
    symmetricStep s (n+2) = symmetricStep s 1*symmetricStep s (n+1)-symmetricStep s n := by
  unfold symmetricStep
  rw [pow_one,pow_one,add_mul,mul_add,mul_add,permMat_mul,permMat_mul,permMat_mul,permMat_mul]
  rw [← pow_succ s (n+1),← pow_succ s⁻¹ (n+1),
    show (s⁻¹)^(n+1)*s=(s⁻¹)^n by rw [pow_succ,mul_assoc,inv_mul_cancel,mul_one],
    show s^(n+1)*s⁻¹=s^n by rw [pow_succ,mul_assoc,mul_inv_cancel,mul_one]]
  abel

/-- The whole original symmetric-step register is produced from the
literal successor permutation, not granted in the spectral calculation. -/
def stepRegisterOfPerm (s : Equiv.Perm I) : StepRegister (symmetricStep s 1) where
  step := symmetricStep s
  zero := by
    unfold symmetricStep
    rw [pow_zero,pow_zero,permMat_one,two_smul]
  one := rfl
  stepRec := symmetricStep_succ s
theorem fixed_inverse (v : Equiv.Perm I) (i : I) :
    v⁻¹ i=i ↔ v i=i := by
  change v.symm i=i ↔ v i=i
  constructor
  · intro he
    have h := congrArg v he
    rw [v.apply_symm_apply] at h
    exact h.symm
  · intro he
    have h := congrArg v.symm he
    rw [v.symm_apply_apply] at h
    exact h.symm

theorem trace_symmetricStep (s : Equiv.Perm I) (n : ℕ) :
    Matrix.trace (symmetricStep s n)=2*(∑ i : I,if (s^n) i=i then (1:ℤ) else 0) := by
  rw [symmetricStep,Matrix.trace_add,inv_pow]
  have h : Matrix.trace (permMat ((s^n)⁻¹))=Matrix.trace (permMat (s^n)) := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply,permMat,Matrix.of_apply]
    have hf : (i=(s^n)⁻¹ i) ↔ i=(s^n) i :=
      eq_comm.trans ((fixed_inverse (s^n) i).trans eq_comm)
    by_cases h : i=(s^n) i
    · simp only [ite_eq_left h,ite_eq_left (hf.mpr h)]
    · simp only [ite_eq_right h,ite_eq_right (hf.not.mpr h)]
  rw [h,two_mul]
  have he : Matrix.trace (permMat (s^n)) = ∑ i : I, if (s^n) i=i then (1:ℤ) else 0 := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply,permMat,Matrix.of_apply]
    by_cases h : (s^n) i=i
    · simp only [ite_eq_left h,ite_eq_left h.symm]
    · simp only [ite_eq_right h,ite_eq_right (fun he : i=(s^n) i => h he.symm)]
  rw [he]


theorem leave_matrix_from_rotation (M : IMat I) (hd : ∀i,M i i=0)
    (hs : Mᵀ=M) (hb : ∀i j,M i j=0 ∨ M i j=1)
    (L : Symconf59.CycleLayout (leaveGraph M hd hs)) : M=symmetricStep L.rotation 1 := by
  ext i j
  have h := L.adj_iff_rotation i j
  change M i j=1 ↔ j=L.rotation i ∨ j=L.rotation⁻¹ i at h
  simp only [symmetricStep,pow_one,Matrix.add_apply,permMat,Matrix.of_apply]
  rcases hb i j with he|he
  · have hn : ¬(j=L.rotation i ∨ j=L.rotation⁻¹ i) := by
      intro hf
      have hh := h.mpr hf
      omega
    rw [he,ite_eq_right (not_or.mp hn).1,ite_eq_right (not_or.mp hn).2,add_zero]
  · rcases h.mp he with hf|hf
    · have hg : j≠L.rotation⁻¹ i := hf.symm ▸ L.forward_ne_backward i
      rw [he,ite_eq_left hf,ite_eq_right hg,add_zero]
    · have hg : j≠L.rotation i := hf.symm ▸ (L.forward_ne_backward i).symm
      rw [he,ite_eq_right hg,ite_eq_left hf,zero_add]


variable {k : ℤ}

/-- Actual graph charts for arbitrary degree and finite incidence size. -/
noncomputable def originalRowLayout {A : IMat I} (h : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) :
    Symconf59.CycleLayout (leaveGraph (rowLeave k A) (rowLeave_diag h) (rowLeave_symm A)) := by
  have hc := both_cycle_conditions (rowLeave k A) (rowLeave_diag h) (rowLeave_symm A)
    (rowLeave_binary h) (rowLeave_sum h hsize)
  exact Symconf59.cycleLayout_of_two_regular _ hc.1 hc.2

/-- The actual two successor permutations satisfy equality of all fixed counts. -/
theorem original_power_fixed_counts {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (s t : Equiv.Perm I)
    (hs : rowLeave k A=symmetricStep s 1) (ht : colLeave k A=symmetricStep t 1) :
    ∀ n, (∑ i : I,if (s^n) i=i then (1:ℤ) else 0)=
      ∑ i : I,if (t^n) i=i then (1:ℤ) else 0 := by
  let P : StepRegister (rowLeave k A) :=
    ⟨symmetricStep s,(stepRegisterOfPerm s).zero,hs.symm,
      fun n => hs.symm ▸ symmetricStep_succ s n⟩
  let Q : StepRegister (colLeave k A) :=
    ⟨symmetricStep t,(stepRegisterOfPerm t).zero,ht.symm,
      fun n => ht.symm ▸ symmetricStep_succ t n⟩
  intro n
  have h := incidence_trace_step_agrees hA hk P Q n
  change Matrix.trace (symmetricStep s n)=Matrix.trace (symmetricStep t n) at h
  rw [trace_symmetricStep,trace_symmetricStep] at h
  omega

/-- Both genuine leave profiles coincide, for every degree.
There is no assumed cycle count or isomorphism. -/
theorem original_match_cycle_components {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) :
    ∃ e : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent ≃
        (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent,
      ∀ c, (originalRowLayout hA.transpose hsize).len (e c)=(originalRowLayout hA hsize).len c := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let : Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent :=
    Fintype.ofFinite _
  let : Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent :=
    Fintype.ofFinite _
  have h1 := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
  have h2 := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
  have hf := original_power_fixed_counts hA hk L.rotation R.rotation h1 h2
  apply Symconf59.match_cycle_lengths L.len R.len
  intro n
  by_cases hn : 0<n
  · apply Symconf59.divisorScore_injective_off_zero _ _ _ n hn
    intro m hm
    rw [Symconf59.cycle_weighted_divisor_score L.len m hm,Symconf59.cycle_weighted_divisor_score R.len m hm]
    have hcast := hf m
    rw [L.fixed_signal,R.fixed_signal] at hcast
    exact_mod_cast hcast
  · have hz : n=0 := by omega
    subst n
    have hL : (Finset.univ.filter (fun c => L.len c=0))=∅ := by
      ext c
      have hv : L.len c≠0 := by have := L.minLen c; omega
      simp [hv]
    have hR : (Finset.univ.filter (fun c => R.len c=0))=∅ := by
      ext c
      have hv : R.len c≠0 := by have := R.minLen c; omega
      simp [hv]
    simp [Symconf59.lengthCount,hL,hR]

end SymconfGeneral
#print axioms SymconfGeneral.original_match_cycle_components
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

noncomputable def pointLength {G : SimpleGraph I} (L : Symconf59.CycleLayout G) (x : I) : ℕ :=
  L.len (L.allSites.symm x).1

theorem pointLength_chart {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    (c : G.ConnectedComponent) (i : Fin (L.len c)) :
    pointLength L (L.allSites ⟨c,i⟩) = L.len c := by
  simp [pointLength]

theorem pointLength_fixed {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    (x : I) (n : ℕ) : (L.rotation^n) x=x ↔ pointLength L x∣n := by
  obtain ⟨⟨c,i⟩,rfl⟩ := L.allSites.surjective x
  rw [pointLength_chart]
  exact L.rotation_pow_fixed_iff c i n

theorem pointLength_rotate {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    (x : I) : pointLength L (L.rotation x)=pointLength L x := by
  obtain ⟨⟨c,i⟩,rfl⟩ := L.allSites.surjective x
  rw [L.rotation_forward,pointLength_chart,pointLength_chart]

theorem pointLength_rotate_inv {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    (x : I) : pointLength L (L.rotation⁻¹ x)=pointLength L x := by
  have hh := pointLength_rotate L (L.rotation⁻¹ x)
  rw [show L.rotation (L.rotation⁻¹ x)=x from L.rotation.apply_symm_apply x] at hh
  exact hh.symm

theorem pointLength_ge_three {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    (x : I) : 3≤pointLength L x := L.minLen _

/-- All actual row/column successor powers obey the literal matrix wave. -/
theorem original_power_wave {A : IMat I} (hA : Incidence k A)
    (s t : Equiv.Perm I)
    (hs : rowLeave k A=symmetricStep s 1) (ht : colLeave k A=symmetricStep t 1)
    (n : ℕ) (x y : I) :
    A ((s^n) x) y + A (((s⁻¹)^n) x) y =
    A x ((t^n) y) + A x (((t⁻¹)^n) y) := by
  let P : StepRegister (rowLeave k A) :=
    ⟨symmetricStep s,(stepRegisterOfPerm s).zero,hs.symm,fun n => hs.symm ▸ symmetricStep_succ s n⟩
  let Q : StepRegister (colLeave k A) :=
    ⟨symmetricStep t,(stepRegisterOfPerm t).zero,ht.symm,fun n => ht.symm ▸ symmetricStep_succ t n⟩
  have h := step_intertwines P Q (leave_intertwines hA) n
  change symmetricStep s n*A=A*symmetricStep t n at h
  have hh := congrArg (fun M : IMat I => M x y) h
  simp only [symmetricStep,add_mul,mul_add,Matrix.add_apply,permMat_left,permMat_right,inv_pow,inv_inv] at hh
  exact hh.trans (add_comm _ _)

/-- Moving a column by a full turn of a fixed row's cycle preserves its
literal incidence, without a block-orientation or coordinate hypothesis. -/
theorem row_period_implies_column_period {A : IMat I} (hA : Incidence k A)
    (s t : Equiv.Perm I)
    (hs : rowLeave k A=symmetricStep s 1) (ht : colLeave k A=symmetricStep t 1)
    (n : ℕ) (x y : I) (hx : (s^n) x=x) : A x ((t^n) y)=A x y := by
  have hi : ((s⁻¹)^n) x=x := by rw [inv_pow]; exact (fixed_inverse (s^n) x).mpr hx
  have h := original_power_wave hA s t hs ht n x y
  rw [hx,hi] at h
  rcases hA.binary x y with h₀|h₀ <;>
    rcases hA.binary x ((t^n) y) with h₁|h₁ <;>
    rcases hA.binary x (((t⁻¹)^n) y) with h₂|h₂ <;> omega

theorem column_period_implies_row_period {A : IMat I} (hA : Incidence k A)
    (s t : Equiv.Perm I)
    (hs : rowLeave k A=symmetricStep s 1) (ht : colLeave k A=symmetricStep t 1)
    (n : ℕ) (x y : I) (hy : (t^n) y=y) : A ((s^n) x) y=A x y := by
  have hi : ((t⁻¹)^n) y=y := by rw [inv_pow]; exact (fixed_inverse (t^n) y).mpr hy
  have h := original_power_wave hA s t hs ht n x y
  rw [hy,hi] at h
  rcases hA.binary x y with h₀|h₀ <;>
    rcases hA.binary ((s^n) x) y with h₁|h₁ <;>
    rcases hA.binary (((s⁻¹)^n) x) y with h₂|h₂ <;> omega

/-- Comparability derived directly on literal original incidence entries. -/
theorem actual_incomparable_zero {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (x y : I)
    (h1 : ¬ pointLength (originalRowLayout hA hsize) x ∣ pointLength (originalRowLayout hA.transpose hsize) y)
    (h2 : ¬ pointLength (originalRowLayout hA.transpose hsize) y ∣ pointLength (originalRowLayout hA hsize) x) :
    A x y=0 := by
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let a := pointLength L x
  let b := pointLength R y
  have hs := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
  have ht := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
  have hx : (L.rotation^a) x=x := (pointLength_fixed L x a).mpr (dvd_refl a)
  have hy : (R.rotation^b) y=y := (pointLength_fixed R y b).mpr (dvd_refl b)
  have hnx : (L.rotation^b) x≠x := fun he => h1 ((pointLength_fixed L x b).mp he)
  have hny : (R.rotation^a) y≠y := fun he => h2 ((pointLength_fixed R y a).mp he)
  rcases hA.binary x y with h|h
  · exact h
  have hx1 := row_period_implies_column_period hA L.rotation R.rotation hs ht a x y hx
  have hy1 := column_period_implies_row_period hA L.rotation R.rotation hs ht b x y hy
  have hxf : (L.rotation^a) ((L.rotation^b) x)=(L.rotation^b) x := by
    rw [← Equiv.Perm.mul_apply,← pow_add,add_comm a b,pow_add,Equiv.Perm.mul_apply,hx]
  have hx2 := row_period_implies_column_period hA L.rotation R.rotation hs ht a ((L.rotation^b) x) y hxf
  exact False.elim (hA.no_rectangle hnx.symm hny.symm h (hx1.trans h) (hy1.trans h) (hx2.trans (hy1.trans h)))

end SymconfGeneral
#print axioms SymconfGeneral.actual_incomparable_zero
#print axioms SymconfGeneral.original_power_wave
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

noncomputable def pointsOfLength {G : SimpleGraph I}
    (L : Symconf59.CycleLayout G) (a : ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun x => pointLength L x=a)

theorem mem_pointsOfLength {G : SimpleGraph I}
    (L : Symconf59.CycleLayout G) (a : ℕ) (x : I) :
    x∈pointsOfLength L a ↔ pointLength L x=a := by
  classical
  simp [pointsOfLength]

theorem length_of_leave_edge (M : IMat I)
    (hd : ∀i,M i i=0) (hs : Mᵀ=M)
    (L : Symconf59.CycleLayout (leaveGraph M hd hs))
    (x y : I) (h : M x y=1) : pointLength L x=pointLength L y := by
  have e := (L.adj_iff_rotation x y).mp h
  rcases e with e|e
  · rw [e,pointLength_rotate]
  · rw [e,pointLength_rotate_inv]

/-- Any row whose cycle length is a has the same incidence at column y
and its a-step successor.  If the column's cycle length does not divide a,
this rules out a second selected row at that column. -/
theorem actual_selected_outside_single {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3)
    (a : ℕ) (x x' y : I) (hne : x≠x')
    (hx : pointLength (originalRowLayout hA hsize) x=a)
    (hx' : pointLength (originalRowLayout hA hsize) x'=a)
    (hy : ¬ pointLength (originalRowLayout hA.transpose hsize) y∣a) :
    ¬ (A x y=1 ∧ A x' y=1) := by
  intro h
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  have s := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
  have t := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
  have f : (L.rotation^a) x=x := (pointLength_fixed L x a).mpr (hx ▸ dvd_refl a)
  have f' : (L.rotation^a) x'=x' := (pointLength_fixed L x' a).mpr (hx' ▸ dvd_refl a)
  have g : (R.rotation^a) y≠y := fun he => hy ((pointLength_fixed R y a).mp he)
  have p := row_period_implies_column_period hA L.rotation R.rotation s t a x y f
  have p' := row_period_implies_column_period hA L.rotation R.rotation s t a x' y f'
  exact hA.no_rectangle hne g.symm h.1 (p.trans h.1) h.2 (p'.trans h.2)

/-- A function with zero discrete Laplacian on a finite permutation orbit
has equal value at successive points. No division is needed. -/
theorem harmonic_perm_step (s : Equiv.Perm I) (g : I → ℤ)
    (h : ∀ x, g (s x)+g (s⁻¹ x)=2*g x)
    (x : I) (a : ℕ) (ha : 0<a) (hf : (s^a) x=x) : g (s x)=g x := by
  have hstep (y : I) : g (s (s y))-g (s y)=g (s y)-g y := by
    have hh := h (s y)
    rw [show s⁻¹ (s y)=y from s.symm_apply_apply y] at hh
    omega
  have hd (n : ℕ) :
      g (s ((s^n) x))-g ((s^n) x)=g (s x)-g x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,hstep,ih]
  have hv (n : ℕ) : g ((s^n) x)=g x+(n:ℤ)*(g (s x)-g x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,Nat.cast_succ]
      have hh := hd n
      linear_combination hh + ih
  have hh := hv a
  rw [hf] at hh
  have hz : (a:ℤ)*(g (s x)-g x)=0 := by omega
  rcases mul_eq_zero.mp hz with h0|h0
  · omega
  · exact sub_eq_zero.mp h0

/-- The selected-column degree of each original row is invariant under its
actual leave successor; this replaces block-margin/orientation transport. -/
theorem selected_degree_rotate {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ) (x : I) :
    (∑ y : pointsOfLength (originalRowLayout hA.transpose hsize) a,
      A ((originalRowLayout hA hsize).rotation x) y.val) =
    ∑ y : pointsOfLength (originalRowLayout hA.transpose hsize) a, A x y.val := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let T := pointsOfLength R a
  let p : Equiv.Perm (↥T) := R.rotation.subtypePerm (fun y => by
    simp only [T,mem_pointsOfLength,pointLength_rotate])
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

end SymconfGeneral
#print axioms SymconfGeneral.actual_selected_outside_single
#print axioms SymconfGeneral.harmonic_perm_step
#print axioms SymconfGeneral.selected_degree_rotate
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

def restrictMat (M : IMat I) (S T : Finset I) : Matrix (↥S) (↥T) ℤ :=
  Matrix.of fun x y => M x.val y.val

theorem sum_selected_eq (S : Finset I) (f : I → ℤ)
    (hz : ∀ x, x∉S → f x=0) :
    (∑ x : S, f x.val) = ∑ x : I, f x := by
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl)]
  exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hz x hx)

theorem stratum_leave_closed (M : IMat I) (hd : ∀i,M i i=0) (hs : Mᵀ=M)
    (hb : ∀ i j,M i j=0 ∨ M i j=1)
    (L : Symconf59.CycleLayout (leaveGraph M hd hs)) (a : ℕ) :
    ∀ x y, x∈pointsOfLength L a → y∉pointsOfLength L a → M x y=0 := by
  intro x y hx hy
  rcases hb x y with h|h
  · exact h
  have hl := length_of_leave_edge M hd hs L x y h
  have hax := (mem_pointsOfLength L a x).mp hx
  exact False.elim (hy ((mem_pointsOfLength L a y).mpr (hl.symm.trans hax)))

theorem restrict_gram_actual {A : IMat I} (hA : Incidence k A) (S T : Finset I)
    (hout : ∀ x x' y : I, x∈S → x'∈S → x≠x' → y∉T → ¬(A x y=1 ∧ A x' y=1)) :
    restrictMat A S T * (restrictMat A S T)ᵀ =
      diagonal (fun i : S => (∑ j : T, A i.val j.val)-1) +
      (Matrix.of (fun _ _ => (1:ℤ)) : Matrix (↥S) (↥S) ℤ) - restrictMat (rowLeave k A) S S := by
  ext i i'
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,Matrix.add_apply,
    Matrix.of_apply,Matrix.diagonal_apply,restrictMat]
  by_cases h : i=i'
  · subst i'
    simp [rowLeave_diag hA]
    apply Finset.sum_congr rfl
    intro j _
    rcases hA.binary i.val j.val with he|he <;> simp [he]
  · simp [h]
    have hz (y : I) (hy : y∉T) : A i.val y*A i'.val y=0 := by
      rcases hA.binary i.val y with h1|h1 <;> rcases hA.binary i'.val y with h2|h2
      · simp [h1]
      · simp [h1]
      · simp [h2]
      · exact False.elim (hout i.val i'.val y i.property i'.property
          (fun he => h (Subtype.ext he)) hy ⟨h1,h2⟩)
    calc
      (∑ j : T, A i.val j.val * A i'.val j.val) =
        ∑ y : I, A i.val y * A i'.val y := sum_selected_eq T (fun y => A i.val y * A i'.val y) hz
      _ = 1 - rowLeave k A i.val i'.val := by
        rw [rowLeave_offdiag (k:=k) (A:=A) (fun he => h (Subtype.ext he))]
        ring

theorem restrict_intertwines_actual {A : IMat I} (hA : Incidence k A) (S T : Finset I)
    (hS : ∀ i j, i∈S → j∉S → rowLeave k A i j=0)
    (hT : ∀ i j, i∈T → j∉T → colLeave k A j i=0) :
    restrictMat (rowLeave k A) S S * restrictMat A S T =
      restrictMat A S T * restrictMat (colLeave k A) T T := by
  ext i j
  simp only [Matrix.mul_apply,restrictMat,Matrix.of_apply]
  have hh := congrArg (fun M : IMat I => M i.val j.val) (leave_intertwines hA)
  calc
    (∑ x : S, rowLeave k A i.val x.val * A x.val j.val) =
      ∑ x : I, rowLeave k A i.val x * A x j.val :=
        sum_selected_eq S (fun x => rowLeave k A i.val x * A x j.val) (fun x hx => by rw [hS i.val x i.property hx,zero_mul])
    _ = ∑ y : I, A i.val y * colLeave k A y j.val := hh
    _ = ∑ y : T, A i.val y.val * colLeave k A y.val j.val :=
      (sum_selected_eq T (fun y => A i.val y * colLeave k A y j.val) (fun y hy => by rw [hT j.val y j.property hy,mul_zero])).symm

theorem restrict_leave_sum {M : IMat I} (S : Finset I)
    (hS : ∀ i j, i∈S → j∉S → M i j=0)
    (hd : ∀ i, ∑ j, M i j=2) :
    ∀ i : S, ∑ j : S, restrictMat M S S i j=2 := by
  intro i
  simp only [restrictMat,Matrix.of_apply, sum_selected_eq S _ (fun x hx => hS i.val x i.property hx),hd]

/-- Every column point length occurs on the row shore, by actual profile equality. -/
theorem other_shore_point_length {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (y : I) :
    ∃ x, pointLength (originalRowLayout hA hsize) x=
      pointLength (originalRowLayout hA.transpose hsize) y := by
  obtain ⟨e,he⟩ := original_match_cycle_components hA hk hsize
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  obtain ⟨⟨d,j⟩,hy⟩ := R.allSites.surjective y
  let c := e.symm d
  let i : Fin (L.len c) := ⟨0,by have := L.minLen c; omega⟩
  refine ⟨L.allSites ⟨c,i⟩,?_⟩
  change pointLength L (L.allSites ⟨c,i⟩) = pointLength R y
  rw [←hy,pointLength_chart,pointLength_chart]
  have hh := he c
  change R.len (e c)=L.len c at hh
  rw [show e c=d from e.apply_symm_apply d] at hh
  exact hh.symm

/-- A divisor-minimal actual row length is also minimal on the other shore.
Every outside column/row length fails to divide a. -/
theorem minimal_outside_not_divides {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ) (ha : 0<a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    (∀ x, x∉pointsOfLength (originalRowLayout hA hsize) a →
      ¬ pointLength (originalRowLayout hA hsize) x∣a) ∧
    (∀ y, y∉pointsOfLength (originalRowLayout hA.transpose hsize) a →
      ¬ pointLength (originalRowLayout hA.transpose hsize) y∣a) := by
  constructor
  · intro x hx hd
    exact hx ((mem_pointsOfLength _ _ _).mpr (le_antisymm (Nat.le_of_dvd ha hd) (hmin x hd)))
  · intro y hy hd
    obtain ⟨x,he⟩ := other_shore_point_length hA hk hsize y
    have hh := hmin x (he ▸ hd)
    rw [he] at hh
    exact hy ((mem_pointsOfLength _ _ _).mpr (le_antisymm (Nat.le_of_dvd ha hd) hh))

/-- Exact selected-row degree repeats at a distinct selected point. -/
theorem degree_partner_actual {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ)
    (i : pointsOfLength (originalRowLayout hA hsize) a) :
    ∃ i' : pointsOfLength (originalRowLayout hA hsize) a,
      i'≠i ∧ (∑ j : pointsOfLength (originalRowLayout hA.transpose hsize) a, A i'.val j.val) =
      ∑ j : pointsOfLength (originalRowLayout hA.transpose hsize) a, A i.val j.val := by
  let L := originalRowLayout hA hsize
  let z := L.rotation i.val
  have hlen : pointLength L i.val=a := (mem_pointsOfLength L a i.val).mp i.property
  have hz : z∈pointsOfLength L a := (mem_pointsOfLength _ _ _).mpr ((pointLength_rotate L i.val).trans hlen)
  refine ⟨⟨z,hz⟩,?_, selected_degree_rotate hA hsize a i.val⟩
  intro he
  have he' : L.rotation i.val=i.val := congrArg Subtype.val he
  have hd := (pointLength_fixed L i.val 1).mp (by simpa only [pow_one] using he')
  have h3 := pointLength_ge_three L i.val
  have hle := Nat.le_of_dvd (by decide : 0<1) hd
  omega

end SymconfGeneral
#print axioms SymconfGeneral.restrict_gram_actual
#print axioms SymconfGeneral.restrict_intertwines_actual
#print axioms SymconfGeneral.minimal_outside_not_divides
#print axioms SymconfGeneral.degree_partner_actual

set_option linter.unusedSectionVars false

namespace SymconfGeneral
open Matrix
open scoped BigOperators Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Regularity identity of a literal (possibly rectangular) stratum.
No circulant orientation assumption is used. The restricted Gram identities
and intertwiner must be obtained from the original incidence separately. -/
theorem degree_relation (X : Matrix I J ℤ)
    (R : Matrix I I ℤ) (C : Matrix J J ℤ)
    (r : I → ℤ) (c : J → ℤ)
    (hr : ∀ i, ∑ j, X i j = r i)
    (hc : ∀ j, ∑ i, X i j = c j)
    (hR : X * Xᵀ = diagonal (fun i => r i - 1) + (Matrix.of (fun _ _ => (1:ℤ)) : Matrix I I ℤ) - R)
    (hC : Xᵀ * X = diagonal (fun j => c j - 1) + (Matrix.of (fun _ _ => (1:ℤ)) : Matrix J J ℤ) - C)
    (hInt : R * X = X * C) :
    ∀ i j, (1 - X i j) * (r i - c j) = 0 := by
  intro i j
  have h := Matrix.mul_assoc X Xᵀ X
  rw [hR, hC, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, hInt] at h
  have hh := congrArg (fun M : Matrix I J ℤ => M i j) h
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  have h1 : ((Matrix.of (fun _ _ => (1:ℤ)) : Matrix I I ℤ) * X) i j = c j := by
    rw [Matrix.mul_apply]
    simpa only [Matrix.of_apply, one_mul] using hc j
  have h2 : (X * (Matrix.of (fun _ _ => (1:ℤ)) : Matrix J J ℤ)) i j = r i := by
    rw [Matrix.mul_apply]
    simpa only [Matrix.of_apply, mul_one] using hr i
  rw [h1, h2] at hh
  linear_combination -hh

/-- A zero in every pair of equal-degree groups forces one common degree.
For cycle charts the required witnesses follow from a single zero in each
square block (all ones would make a forbidden 2x2 rectangle). -/
theorem common_degree_of_zero_bridge [Nonempty I] [Nonempty J]
    (X : Matrix I J ℤ) (r : I → ℤ) (c : J → ℤ)
    (h : ∀ i j, (1 - X i j) * (r i - c j) = 0)
    (hbridge : ∀ i j, ∃ i' j', r i' = r i ∧ c j' = c j ∧ X i' j' = 0) :
    ∃ t : ℤ, (∀ i, r i = t) ∧ (∀ j, c j = t) := by
  have eq : ∀ i j, r i = c j := by
    intro i j
    obtain ⟨i', j', hi, hj, hz⟩ := hbridge i j
    have hh := h i' j'
    rw [hz, hi, hj, sub_zero, one_mul] at hh
    exact sub_eq_zero.mp hh
  let i0 : I := Classical.choice ‹Nonempty I›
  let j0 : J := Classical.choice ‹Nonempty J›
  exact ⟨c j0, fun i => eq i j0, fun j => (eq i0 j).symm.trans (eq i0 j0)⟩

/-- The degree-gap arithmetic, after capacity and size have been established.
Integer formulation avoids truncated natural subtraction. -/
theorem capacity_gap (k t v n : ℤ)
    (hv : v = k*(k-1)+3) (hn : n = t*(t-1)+3)
    (ht : t < k) (hcap : n * (k-t+1) ≤ v) :
    (t-1)^2 ≤ k-3 := by
  have hfac : v - n*(k-t+1) = (k-t)*(k-3-(t-1)^2) := by
    rw [hv, hn]
    ring
  have hp : 0 ≤ (k-t)*(k-3-(t-1)^2) := by
    rw [← hfac]
    exact sub_nonneg.mpr hcap
  have hkt : 0 < k-t := sub_pos.mpr ht
  have hh := nonneg_of_mul_nonneg_right hp hkt
  exact sub_nonneg.mp hh

/-- The raw norm-square arithmetic identity, no reciprocity assumed. -/
theorem minus_eleven_identity (t : ℤ) :
    4*(t*(t-1)+3) = (2*t-1)^2 + 11 := by ring

/-- The zero-bridge obligation follows from the original no-rectangle axiom and
constant row/column degree on each cycle (each cycle has another point). -/
theorem zero_bridge_from_rectangle (X : Matrix I J ℤ) (r : I → ℤ) (c : J → ℤ)
    (hb : ∀ i j, X i j = 0 ∨ X i j = 1)
    (hr : ∀ i, ∃ i', i' ≠ i ∧ r i' = r i)
    (hc : ∀ j, ∃ j', j' ≠ j ∧ c j' = c j)
    (hrect : ∀ i i' j j', i' ≠ i → j' ≠ j →
      ¬(X i j = 1 ∧ X i j' = 1 ∧ X i' j = 1 ∧ X i' j' = 1)) :
    ∀ i j, ∃ i' j', r i' = r i ∧ c j' = c j ∧ X i' j' = 0 := by
  intro i j
  obtain ⟨i', hii, hi⟩ := hr i
  obtain ⟨j', hjj, hj⟩ := hc j
  rcases hb i j with h | h
  · exact ⟨i,j,rfl,rfl,h⟩
  rcases hb i j' with h' | h'
  · exact ⟨i,j',rfl,hj,h'⟩
  rcases hb i' j with h'' | h''
  · exact ⟨i',j,hi,rfl,h''⟩
  rcases hb i' j' with h''' | h'''
  · exact ⟨i',j',hi,hj,h'''⟩
  exact False.elim (hrect i i' j j' hii hjj ⟨h,h',h'',h'''⟩)

/-- Size of the literal regular submatrix, from its restricted row Gram.
Works over arbitrary finite row/column types. -/
theorem stratum_size [Nonempty I] (X : Matrix I J ℤ)
    (R : Matrix I I ℤ) (t : ℤ)
    (hr : ∀ i, ∑ j, X i j = t)
    (hc : ∀ j, ∑ i, X i j = t)
    (hR : X * Xᵀ = diagonal (fun _ => t - 1) + (Matrix.of (fun _ _ => (1:ℤ)) : Matrix I I ℤ) - R)
    (hdeg : ∀ i, ∑ i', R i i' = 2) :
    (Fintype.card I : ℤ) = t*(t-1)+3 := by
  let i : I := Classical.choice ‹Nonempty I›
  have hl : (∑ i' : I, (X*Xᵀ) i i') = t*t := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hc, ← Finset.sum_mul, hr]
  have hh := congrArg (fun M : Matrix I I ℤ => ∑ i' : I, M i i') hR
  simp only [Matrix.sub_apply, Matrix.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hh
  have hd : (∑ j : I, diagonal (fun _ : I => t - 1) i j) = t - 1 := by
    simp [Matrix.diagonal]
  rw [hd, hdeg, hl] at hh
  simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
  linear_combination -hh

/-- A divisor-minimal stratum size cannot be divisible by 11 squared.
The proof uses just integer arithmetic on the eleven possible residues. -/
theorem not_eleven_square_dvd (t : ℤ) : ¬ ((121 : ℤ) ∣ t*(t-1)+3) := by
  intro h
  have hm : (11 : ℤ) ∣ t*(t-1)+3 := dvd_trans (by decide : (11 : ℤ) ∣ 121) h
  have hz : (t*(t-1)+3)%11 = 0 := Int.emod_eq_zero_of_dvd hm
  have he : ((t%11)*((t%11)-1)+3)%11 = 0 := by
    have hh : ((t%11)*((t%11)-1)+3)%11 = (t*(t-1)+3)%11 := by
      simp only [Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod]
    rw [hh, hz]
  have hs0 : 0 ≤ t%11 := Int.emod_nonneg _ (by decide)
  have hs1 : t%11 < 11 := Int.emod_lt_of_pos _ (by decide)
  have hs : t%11 = 6 := by
    interval_cases hres : t%11
    all_goals norm_num [hres] at he
    rfl
  have ht : 11 ∣ 2*t-1 := by omega
  obtain ⟨l, hl⟩ := ht
  obtain ⟨q, hq⟩ := h
  have hf := minus_eleven_identity t
  rw [hl, hq] at hf
  have hbad : (121 : ℤ) ∣ 11 := by
    refine ⟨4*q-l*l, ?_⟩
    linear_combination -hf
  norm_num at hbad

/-- Combined literal-submatrix endpoint. The restricted Gram identities, degree-
constant partners and intertwining are explicit premises, not a claimed proof
of their derivation from unrestricted incidence. -/
theorem regular_stratum [Nonempty I] [Nonempty J]
    (X : Matrix I J ℤ) (R : Matrix I I ℤ) (C : Matrix J J ℤ)
    (r : I → ℤ) (c : J → ℤ)
    (hr : ∀ i, ∑ j, X i j = r i)
    (hc : ∀ j, ∑ i, X i j = c j)
    (hR : X * Xᵀ = diagonal (fun i => r i - 1) + (Matrix.of (fun _ _ => (1:ℤ)) : Matrix I I ℤ) - R)
    (hC : Xᵀ * X = diagonal (fun j => c j - 1) + (Matrix.of (fun _ _ => (1:ℤ)) : Matrix J J ℤ) - C)
    (hInt : R * X = X * C)
    (hRdeg : ∀ i, ∑ i', R i i' = 2) (hCdeg : ∀ j, ∑ j', C j j' = 2)
    (hb : ∀ i j, X i j = 0 ∨ X i j = 1)
    (hrepR : ∀ i, ∃ i', i' ≠ i ∧ r i' = r i)
    (hrepC : ∀ j, ∃ j', j' ≠ j ∧ c j' = c j)
    (hrect : ∀ i i' j j', i' ≠ i → j' ≠ j →
      ¬(X i j = 1 ∧ X i j' = 1 ∧ X i' j = 1 ∧ X i' j' = 1)) :
    ∃ t : ℤ, (∀ i, ∑ j, X i j = t) ∧ (∀ j, ∑ i, X i j = t) ∧
      X * Xᵀ = diagonal (fun _ => t - 1) + (Matrix.of (fun _ _ => (1:ℤ)) : Matrix I I ℤ) - R ∧
      Xᵀ * X = diagonal (fun _ => t - 1) + (Matrix.of (fun _ _ => (1:ℤ)) : Matrix J J ℤ) - C ∧
      (Fintype.card I : ℤ) = t*(t-1)+3 ∧ (Fintype.card J : ℤ) = t*(t-1)+3 := by
  obtain ⟨t, rt, ct⟩ := common_degree_of_zero_bridge X r c
    (degree_relation X R C r c hr hc hR hC hInt)
    (zero_bridge_from_rectangle X r c hb hrepR hrepC hrect)
  have hr' : ∀ i, ∑ j, X i j = t := fun i => (hr i).trans (rt i)
  have hc' : ∀ j, ∑ i, X i j = t := fun j => (hc j).trans (ct j)
  have er : r = fun _ => t := funext rt
  have ec : c = fun _ => t := funext ct
  rw [er] at hR
  rw [ec] at hC
  refine ⟨t,hr',hc',hR,hC,stratum_size X R t hr' hc' hR hRdeg,?_⟩
  apply stratum_size Xᵀ C t hc' hr' _ hCdeg
  simpa only [Matrix.transpose_transpose] using hC

end SymconfGeneral

#print axioms SymconfGeneral.degree_relation
#print axioms SymconfGeneral.common_degree_of_zero_bridge
#print axioms SymconfGeneral.capacity_gap
#print axioms SymconfGeneral.minus_eleven_identity
#print axioms SymconfGeneral.zero_bridge_from_rectangle
#print axioms SymconfGeneral.stratum_size
#print axioms SymconfGeneral.not_eleven_square_dvd
#print axioms SymconfGeneral.regular_stratum

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- Dual selected-row degree invariance with original row/column layouts,
avoiding dependent casts through a double transpose. -/
theorem selected_col_degree_rotate {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ) (y : I) :
    (∑ x : pointsOfLength (originalRowLayout hA hsize) a,
      A x.val ((originalRowLayout hA.transpose hsize).rotation y)) =
    ∑ x : pointsOfLength (originalRowLayout hA hsize) a, A x.val y := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let S := pointsOfLength L a
  let p : Equiv.Perm (↥S) := L.rotation.subtypePerm (fun x => by
    simp only [S,mem_pointsOfLength,pointLength_rotate])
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

end SymconfGeneral
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- The actual divisor-minimal stratum is regular, with the two literal
Gram identities and exact size. No block-circulance assumption. -/
theorem actual_regular_stratum {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    let S := pointsOfLength (originalRowLayout hA hsize) a
    let T := pointsOfLength (originalRowLayout hA.transpose hsize) a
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
  let S := pointsOfLength L a
  let T := pointsOfLength R a
  let X := restrictMat A S T
  let r (i : S) := ∑ j : T, A i.val j.val
  let c (j : T) := ∑ i : S, A i.val j.val
  let RR := restrictMat (rowLeave k A) S S
  let CC := restrictMat (colLeave k A) T T
  obtain ⟨x,hx⟩ := hfound
  have ha : 0<a := by have := pointLength_ge_three L x; change pointLength L x=a at hx; omega
  let : Nonempty (↥S) := ⟨⟨x,(mem_pointsOfLength L a x).mpr hx⟩⟩
  obtain ⟨e,he⟩ := original_match_cycle_components hA hk hsize
  obtain ⟨⟨u,i⟩,hxchart⟩ := L.allSites.surjective x
  let d := e u
  let j0 : Fin (R.len d) := ⟨0,by have := R.minLen d; omega⟩
  let y := R.allSites ⟨d,j0⟩
  have hy : pointLength R y=a := by
    change pointLength R (R.allSites ⟨d,j0⟩)=a
    rw [pointLength_chart]
    change R.len (e u)=a
    rw [he u]
    change pointLength L x=a at hx
    rw [←hxchart,pointLength_chart] at hx
    exact hx
  let : Nonempty (↥T) := ⟨⟨y,(mem_pointsOfLength R a y).mpr hy⟩⟩
  obtain ⟨hminR,hminC⟩ := minimal_outside_not_divides hA hk hsize a ha hmin
  have hcloseR := stratum_leave_closed (rowLeave k A) _ _ (rowLeave_binary hA) L a
  have hcloseC := stratum_leave_closed (colLeave k A) _ _ (rowLeave_binary hA.transpose) R a
  have hcloseCt : ∀ i j, i∈T → j∉T → colLeave k A j i=0 := by
    intro i j hi hj
    have he := congrArg (fun M : IMat I => M i j) (rowLeave_symm (k:=k) Aᵀ)
    exact he.trans (hcloseC i j hi hj)
  have hOutR : ∀ x x' y : I, x∈S → x'∈S → x≠x' → y∉T → ¬ (A x y=1 ∧ A x' y=1) := by
    intro x x' y h1 h2 hn h3
    exact actual_selected_outside_single hA hsize a x x' y hn
      ((mem_pointsOfLength L a x).mp h1) ((mem_pointsOfLength L a x').mp h2) (hminC y h3)
  have hOutC : ∀ y y' x : I, y∈T → y'∈T → y≠y' → x∉S → ¬ (Aᵀ y x=1 ∧ Aᵀ y' x=1) := by
    intro y y' x h1 h2 hn h3 hh
    have hs := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
    have ht := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
    have hy1 : (R.rotation^a) y=y := (pointLength_fixed R y a).mpr (by rw [(mem_pointsOfLength R a y).mp h1])
    have hy2 : (R.rotation^a) y'=y' := (pointLength_fixed R y' a).mpr (by rw [(mem_pointsOfLength R a y').mp h2])
    have hx' : (L.rotation^a) x≠x := fun he => hminR x h3 ((pointLength_fixed L x a).mp he)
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
  have hrepR (i : S) : ∃ i', i'≠i ∧ r i'=r i := degree_partner_actual hA hsize a i
  have hrepC (j : T) : ∃ j', j'≠j ∧ c j'=c j := by
    let z := R.rotation j.val
    have hlen : pointLength R j.val=a := (mem_pointsOfLength R a j.val).mp j.property
    have hz : z∈T := (mem_pointsOfLength _ _ _).mpr ((pointLength_rotate R j.val).trans hlen)
    refine ⟨⟨z,hz⟩,?_,selected_col_degree_rotate hA hsize a j.val⟩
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
#print axioms SymconfGeneral.actual_regular_stratum

namespace SymconfGeneral
open Matrix
open scoped BigOperators Matrix
variable {I O J P : Type*} [Fintype I] [Fintype O] [Fintype J] [Fintype P]
  [DecidableEq I] [DecidableEq J]
set_option linter.unusedSectionVars false

def inner (A : Matrix (I ⊕ O) (J ⊕ P) ℤ) : Matrix I J ℤ :=
  Matrix.of (fun i j => A (.inl i) (.inl j))

/-- Exact two-row obstruction: a nontrivial column shift that preserves
every selected row forbids two of those rows incident to a given column. -/
theorem outside_column_single {A : Matrix (I ⊕ O) (J ⊕ P) ℤ} (y z : P)
    (hshift : ∀ i : I, A (.inl i) (.inr y) = A (.inl i) (.inr z))
    (hrect : ∀ i i' : I, i ≠ i' → ¬
      (A (.inl i) (.inr y) = 1 ∧ A (.inl i) (.inr z) = 1 ∧
       A (.inl i') (.inr y) = 1 ∧ A (.inl i') (.inr z) = 1)) :
     ∀ i i' : I, i ≠ i' → ¬ (A (.inl i) (.inr y) = 1 ∧ A (.inl i') (.inr y) = 1) := by
  intro i i' hne h
  exact hrect i i' hne ⟨h.1,(hshift i).symm.trans h.1,h.2,(hshift i').symm.trans h.2⟩

/-- Binary outside column with pairwise disjoint incidences consumes at
most one selected point. -/
theorem outside_count_le_one (f : I → ℤ)
    (hb : ∀ i, f i = 0 ∨ f i = 1)
    (hu : ∀ i j, i ≠ j → ¬ (f i=1 ∧ f j=1)) :
    (∑ i, f i) ≤ 1 := by
  let S := Finset.univ.filter (fun i => f i=1)
  have he : (∑ i, f i) = (S.card : ℤ) := by
    have h (i : I) : f i = if f i=1 then 1 else 0 := by rcases hb i with t|t <;> simp [t]
    calc
      (∑ i, f i) = ∑ i, (if f i=1 then 1 else 0 : ℤ) := Finset.sum_congr rfl (fun i _ => h i)
      _ = (S.card : ℤ) := by simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, S]
  rw [he]
  have hh : S.card ≤ 1 := by
    by_contra h
    obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact hu i j hne ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩
  exact_mod_cast hh

/-- The literal restricted Gram is recovered from the full off-diagonal
overlaps and the absence of two selected rows in any outside column. -/
theorem restricted_row_gram
    (A : Matrix (I ⊕ O) (J ⊕ P) ℤ) (R : Matrix I I ℤ)
    (r : I → ℤ)
    (hb : ∀ i j, A i j=0 ∨ A i j=1)
    (hdiag : ∀ i, R i i=0)
    (hrow : ∀ i, ∑ j : J, inner A i j = r i)
    (hfull : ∀ i i' : I, i ≠ i' →
      (∑ y : J ⊕ P, A (.inl i) y * A (.inl i') y) = 1 - R i i')
    (hout : ∀ y : P, ∀ i i' : I, i ≠ i' →
      ¬ (A (.inl i) (.inr y)=1 ∧ A (.inl i') (.inr y)=1)) :
    inner A * (inner A)ᵀ =
      diagonal (fun i => r i-1) + (Matrix.of (fun _ _ => (1:ℤ)) : Matrix I I ℤ) - R := by
  ext i i'
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.of_apply,Matrix.diagonal_apply]
  by_cases h : i=i'
  · subst i'
    simp [hdiag]
    rw [← hrow i]
    apply Finset.sum_congr rfl
    intro j _
    change A (.inl i) (.inl j) * A (.inl i) (.inl j) = A (.inl i) (.inl j)
    rcases hb (.inl i) (.inl j) with h|h <;> simp [h]
  · simp [h]
    have hh := hfull i i' h
    rw [Fintype.sum_sum_type] at hh
    have hz : (∑ y : P, A (.inl i) (.inr y) * A (.inl i') (.inr y))=0 := by
      apply Finset.sum_eq_zero
      intro y _
      rcases hb (.inl i) (.inr y) with h₁|h₁ <;> rcases hb (.inl i') (.inr y) with h₂|h₂
      · simp [h₁]
      · simp [h₁]
      · simp [h₂]
      · exact False.elim (hout y i i' h ⟨h₁,h₂⟩)
    rw [hz,add_zero] at hh
    exact hh

/-- Both leave matrices preserve the selected sets, so the original
intertwining restricts literally. -/
theorem restricted_intertwines
    (A : Matrix (I ⊕ O) (J ⊕ P) ℤ)
    (RR : Matrix (I ⊕ O) (I ⊕ O) ℤ) (CC : Matrix (J ⊕ P) (J ⊕ P) ℤ)
    (h : RR*A=A*CC)
    (hR : ∀ (i : I) (o : O), RR (.inl i) (.inr o)=0)
    (hC : ∀ (j : J) (p : P), CC (.inr p) (.inl j)=0) :
    (inner RR : Matrix I I ℤ)*inner A = inner A*(inner CC : Matrix J J ℤ) := by
  ext i j
  have he := congrArg (fun X : Matrix (I ⊕ O) (J ⊕ P) ℤ => X (.inl i) (.inl j)) h
  simp only [Matrix.mul_apply,Fintype.sum_sum_type] at he
  simp only [hR,hC,zero_mul,mul_zero,Finset.sum_const_zero,add_zero] at he
  exact he

/-- The exact outside budget for a stratum with uniform degree t.  P is the
set of outside columns which may carry selected points; excluded columns
can be omitted only after proving their contribution is zero. -/
theorem outside_capacity
    (A : Matrix (I ⊕ O) (J ⊕ P) ℤ) (k t : ℤ)
    (hr : ∀ i : I, ∑ y : J ⊕ P, A (.inl i) y = k)
    (ht : ∀ i : I, ∑ j : J, inner A i j = t)
    (hc : ∀ y : P, ∑ i : I, A (.inl i) (.inr y) ≤ 1) :
    (Fintype.card I : ℤ)*(k-t) ≤ (Fintype.card P : ℤ) := by
  have ho (i : I) : (∑ y : P, A (.inl i) (.inr y)) = k-t := by
    have h := hr i
    rw [Fintype.sum_sum_type] at h
    have e : (∑ j : J, A (.inl i) (.inl j))=t := ht i
    rw [e] at h
    omega
  have hsum : (∑ i : I, ∑ y : P, A (.inl i) (.inr y)) = (Fintype.card I : ℤ)*(k-t) := by
    simp only [ho,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←hsum,Finset.sum_comm]
  have h := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset P)) => hc y)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using h

/-- Sharper capacity count: actual eligible outside columns only.
Their cardinality is exactly the sum of the lengths of longer divisible
cycles in the application. No omitted outside column may carry mass. -/
theorem outside_capacity_eligible [DecidableEq P]
    (A : Matrix (I ⊕ O) (J ⊕ P) ℤ) (S : Finset P) (k t : ℤ)
    (hr : ∀ i : I, ∑ y : J ⊕ P, A (.inl i) y = k)
    (ht : ∀ i : I, ∑ j : J, inner A i j = t)
    (hc : ∀ y : P, ∑ i : I, A (.inl i) (.inr y) ≤ 1)
    (hz : ∀ y : P, y ∉ S → ∑ i : I, A (.inl i) (.inr y)=0) :
    (Fintype.card I : ℤ)*(k-t) ≤ (S.card : ℤ) := by
  have ho (i : I) : (∑ y : P, A (.inl i) (.inr y)) = k-t := by
    have h := hr i
    rw [Fintype.sum_sum_type] at h
    have e : (∑ j : J, A (.inl i) (.inl j))=t := ht i
    rw [e] at h
    omega
  have hsum : (∑ i : I, ∑ y : P, A (.inl i) (.inr y)) = (Fintype.card I : ℤ)*(k-t) := by
    simp only [ho,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←hsum,Finset.sum_comm]
  have h (y : P) : (∑ i : I, A (.inl i) (.inr y)) ≤ (if y∈S then 1 else 0 : ℤ) := by
    by_cases hy : y∈S
    · simpa [hy] using hc y
    · simp [hy,hz y hy]
  have hh := Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset P)) => h y)
  have he : (∑ y : P, (if y∈S then 1 else 0 : ℤ)) = (S.card : ℤ) := by
    simp [Finset.sum_const]
  rw [←he]
  exact hh

section Wave
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

theorem double_shift (f : X → ℤ) (u x : X) (n : ℕ) :
    f (x+u+(n+1) • u)+f (x+u-(n+1) • u)+
    (f (x-u+(n+1) • u)+f (x-u-(n+1) • u)) =
      f (x+(n+2) • u)+f (x-(n+2) • u)+
      (f (x+n • u)+f (x-n • u)) := by
  have h0 : x+u+(n+1) • u=x+(n+2) • u := by
    rw [show n+2=n+1+1 by omega]
    simp only [add_nsmul,one_nsmul]
    abel
  have h1 : x+u-(n+1) • u=x-n • u := by
    simp only [add_nsmul,one_nsmul]
    abel
  have h2 : x-u+(n+1) • u=x+n • u := by
    simp only [add_nsmul,one_nsmul]
    abel
  have h3 : x-u-(n+1) • u=x-(n+2) • u := by
    rw [show n+2=n+1+1 by omega]
    simp only [add_nsmul,one_nsmul]
    abel
  rw [h0,h1,h2,h3]
  abel

/-- All nonbacktracking powers interchange, proved on the literal values,
with no Fourier transform, invertibility, or positivity hypothesis. -/
theorem wave_all_steps (f : X → Y → ℤ) (u : X) (v : Y)
    (h : ∀ x y, f (x+u) y+f (x-u) y=f x (y+v)+f x (y-v)) :
    ∀ (n : ℕ) x y, f (x+n • u) y+f (x-n • u) y=
      f x (y+n • v)+f x (y-n • v) := by
  let P : ℕ → Prop := fun n => ∀ x y, f (x+n • u) y+f (x-n • u) y=
    f x (y+n • v)+f x (y-n • v)
  have h0 : P 0 := by intro x y; simp
  have h1 : P 1 := by intro x y; simpa only [one_nsmul] using h x y
  have hnext : ∀ n, P n → P (n+1) → P (n+2) := by
    intro n hn hₙ x y
    have hx := double_shift (fun z => f z y) u x n
    have hy := double_shift (f x) v y n
    have hx₁ := hₙ (x+u) y
    have hx₂ := hₙ (x-u) y
    have hy₁ := h x (y+(n+1) • v)
    have hy₂ := h x (y-(n+1) • v)
    have hc := hn x y
    change f (x+(n+2) • u) y+f (x-(n+2) • u) y=
      f x (y+(n+2) • v)+f x (y-(n+2) • v)
    have h01 : y+(n+1) • v+v=y+v+(n+1) • v := by abel
    have h02 : y+(n+1) • v-v=y-v+(n+1) • v := by abel
    have h03 : y-(n+1) • v+v=y+v-(n+1) • v := by abel
    have h04 : y-(n+1) • v-v=y-v-(n+1) • v := by abel
    rw [h01,h02] at hy₁
    rw [h03,h04] at hy₂
    linear_combination -hx+hy+hx₁+hx₂+hy₁+hy₂-hc
  have hp (n : ℕ) : P n ∧ P (n+1) := by
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih => exact ⟨ih.2,hnext n ih.1 ih.2⟩
  exact fun n => (hp n).1

/-- On a binary block, one full turn on the other side is an exact period.
The equality of the two neighboring samples is not inferred over ℚ or ℝ. -/
theorem wave_binary_period (f : X → Y → ℤ) (u : X) (v : Y)
    (h : ∀ x y, f (x+u) y+f (x-u) y=f x (y+v)+f x (y-v))
    (hb : ∀ x y, f x y=0 ∨ f x y=1) (n : ℕ) (hvn : n • v=0) :
    ∀ x y, f (x+n • u) y=f x y := by
  intro x y
  have hn := wave_all_steps f u v h n x y
  rw [hvn,add_zero,sub_zero] at hn
  rcases hb (x+n • u) y with h₁|h₁ <;>
    rcases hb (x-n • u) y with h₂|h₂ <;>
    rcases hb x y with h₃|h₃ <;> omega

end Wave

section Block
variable {a b : ℕ} [NeZero a] [NeZero b]

def BlockWave (f : ZMod a → ZMod b → ℤ) : Prop :=
  ∀ x y, f (x+1) y+f (x-1) y=f x (y+1)+f x (y-1)

theorem block_period_rows (f : ZMod a → ZMod b → ℤ) (hw : BlockWave f)
    (hb : ∀ x y, f x y=0 ∨ f x y=1) :
    ∀ x y, f (x+(b:ZMod a)) y=f x y := by
  have h : b • (1:ZMod b)=0 := by
    simpa only [nsmul_eq_mul,mul_one] using ZMod.natCast_self b
  have hp := wave_binary_period f (1:ZMod a) (1:ZMod b) hw hb b h
  simpa only [nsmul_eq_mul,mul_one] using hp

theorem block_period_cols (f : ZMod a → ZMod b → ℤ) (hw : BlockWave f)
    (hb : ∀ x y, f x y=0 ∨ f x y=1) :
    ∀ x y, f x (y+(a:ZMod b))=f x y := by
  have hwt : BlockWave (fun y x => f x y) := fun y x => (hw x y).symm
  have hbt : ∀ y x, f x y = 0 ∨ f x y = 1 := fun y x => hb x y
  exact fun x y => block_period_rows (fun y x => f x y) hwt hbt y x

/-- The full-turn periodicities suffice for the comparable-length block law.
No Fourier transform, orientation theorem, gcd or Bézout argument. -/
theorem incomparable_zero (f : ZMod a → ZMod b → ℤ)
    (hw : BlockWave f) (hb : ∀ x y, f x y=0 ∨ f x y=1)
    (hrect : ∀ x x' y y', x≠x' → y≠y' →
      ¬ (f x y=1 ∧ f x y'=1 ∧ f x' y=1 ∧ f x' y'=1))
    (hab : ¬ a ∣ b) (hba : ¬ b ∣ a) : ∀ x y, f x y=0 := by
  intro x y
  rcases hb x y with h | h
  · exact h
  have hx : x ≠ x+(b:ZMod a) := by
    intro e
    have hz : (b:ZMod a)=0 := add_left_cancel (e.symm.trans (add_zero x).symm)
    exact hab ((ZMod.natCast_eq_zero_iff b a).mp hz)
  have hy : y ≠ y+(a:ZMod b) := by
    intro e
    have hz : (a:ZMod b)=0 := add_left_cancel (e.symm.trans (add_zero y).symm)
    exact hba ((ZMod.natCast_eq_zero_iff a b).mp hz)
  have h1 := block_period_cols f hw hb x y
  have h2 := block_period_rows f hw hb x y
  have h3 := block_period_rows f hw hb x (y+(a:ZMod b))
  exact False.elim (hrect x _ y _ hx hy ⟨h,h1.trans h,h2.trans h,h3.trans (h1.trans h)⟩)

/-- Any block from a strictly smaller row cycle has at most one selected
row in each column, since a single nonzero repeats under the full row turn. -/
theorem short_block_column_single (f : ZMod a → ZMod b → ℤ)
    (hw : BlockWave f) (hb : ∀ x y, f x y=0 ∨ f x y=1)
    (hrect : ∀ x x' y y', x≠x' → y≠y' →
      ¬ (f x y=1 ∧ f x y'=1 ∧ f x' y=1 ∧ f x' y'=1))
    (hlt : a < b) (ha : 0 < a) :
    ∀ x x' y, x≠x' → ¬ (f x y=1 ∧ f x' y=1) := by
  intro x x' y hx h
  have hba : ¬ b ∣ a := fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd ha hd)
  have hy : y ≠ y+(a:ZMod b) := by
    intro e
    have hz : (a:ZMod b)=0 := add_left_cancel (e.symm.trans (add_zero y).symm)
    exact hba ((ZMod.natCast_eq_zero_iff a b).mp hz)
  have h1 := block_period_cols f hw hb x y
  have h2 := block_period_cols f hw hb x' y
  exact hrect x x' y _ hx hy ⟨h.1,h1.trans h.1,h.2,h2.trans h.2⟩
end Block

end SymconfGeneral
#print axioms SymconfGeneral.outside_column_single
#print axioms SymconfGeneral.outside_count_le_one
#print axioms SymconfGeneral.restricted_row_gram
#print axioms SymconfGeneral.restricted_intertwines
#print axioms SymconfGeneral.outside_capacity
#print axioms SymconfGeneral.block_period_rows
#print axioms SymconfGeneral.block_period_cols
#print axioms SymconfGeneral.incomparable_zero
#print axioms SymconfGeneral.short_block_column_single
#print axioms SymconfGeneral.outside_capacity_eligible

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

noncomputable def eligiblePoints {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    (a : ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun y => a<pointLength L y ∧ a∣pointLength L y)

theorem mem_eligiblePoints {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    (a : ℕ) (y : I) :
    y∈eligiblePoints L a ↔ a<pointLength L y ∧ a∣pointLength L y := by
  classical
  simp [eligiblePoints]

/-- Count points in the actual cycles selected by any length predicate. -/
theorem point_count_by_cycle {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun x => p (pointLength L x))).card =
      ∑ c : G.ConnectedComponent, if p (L.len c) then L.len c else 0 := by
  classical
  let f (x : I) : ℕ := if p (pointLength L x) then 1 else 0
  calc
    _ = ∑ x : I, f x := by simp [f]
    _ = ∑ q : Σ c : G.ConnectedComponent, Fin (L.len c), f (L.allSites q) :=
      (Equiv.sum_comp L.allSites f).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      simp only [f,pointLength_chart]
      split_ifs <;> simp

theorem points_multiplicity {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) :
    (pointsOfLength L a).card = a * Symconf59.lengthCount L.len a := by
  classical
  rw [pointsOfLength, point_count_by_cycle L (fun n => n=a)]
  unfold Symconf59.lengthCount
  have h (c : G.ConnectedComponent) : (if L.len c=a then L.len c else 0) =
      (if L.len c=a then a else 0) := by split_ifs with he <;> simp [he]
  simp only [h,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact Nat.mul_comm _ _

theorem eligible_cardinality {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) :
    (eligiblePoints L a).card =
      ∑ c : G.ConnectedComponent, if a<L.len c ∧ a∣L.len c then L.len c else 0 := by
  classical
  exact point_count_by_cycle L (fun b => a<b ∧ a∣b)

/-- Tight literal eligible-outside budget and gap for an actual minimal stratum, given
the regular degree supplied by actual_regular_stratum. -/
theorem actual_stratum_capacity {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x)
    (t : ℤ)
    (hr : ∀ i : pointsOfLength (originalRowLayout hA hsize) a,
      ∑ j : pointsOfLength (originalRowLayout hA.transpose hsize) a, A i.val j.val=t)
    (hs : ((pointsOfLength (originalRowLayout hA hsize) a).card : ℤ)=t*(t-1)+3)
    (hts : ((pointsOfLength (originalRowLayout hA.transpose hsize) a).card : ℤ)=t*(t-1)+3) :
    0≤t ∧ t≤k ∧
    ((pointsOfLength (originalRowLayout hA hsize) a).card : ℤ)*(k-t) ≤
      ((eligiblePoints (originalRowLayout hA.transpose hsize) a).card : ℤ) ∧
    (t=k ∨ (t-1)^2≤k-3) ∧
    (t=k ↔ ∀ x, pointLength (originalRowLayout hA hsize) x=a) := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let S := pointsOfLength L a
  let T := pointsOfLength R a
  let U := eligiblePoints R a
  obtain ⟨x,hx⟩ := hfound
  let i0 : S := ⟨x,(mem_pointsOfLength L a x).mpr hx⟩
  have ha : 0<a := by have := pointLength_ge_three L x; change pointLength L x=a at hx; omega
  obtain ⟨hminR,hminC⟩ := minimal_outside_not_divides hA hk hsize a ha hmin
  have hIn (i : S) : (∑ y : I, if y∈T then A i.val y else 0)=t := by
    have hh := sum_selected_eq T (fun y => if y∈T then A i.val y else 0)
      (fun y hy => by simp [hy])
    have hi : (∑ y : T, if y.val∈T then A i.val y.val else 0)=t := by
      calc
        (∑ y : T, if y.val∈T then A i.val y.val else 0) = ∑ y : T, A i.val y.val :=
          Finset.sum_congr rfl (fun y _ => by rw [ite_eq_left y.property])
        _ = t := hr i
    exact hh.symm.trans hi
  have hOut (i : S) : (∑ y : I, if y∈T then 0 else A i.val y)=k-t := by
    have hh : (∑ y : I, A i.val y) =
        (∑ y : I, if y∈T then A i.val y else 0)+(∑ y : I, if y∈T then 0 else A i.val y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> simp
    rw [hA.rows i.val,hIn i] at hh
    omega
  have htn : 0≤t := by
    rw [←hr i0]
    apply Finset.sum_nonneg
    intro y _
    rcases hA.binary i0.val y.val with h|h <;> omega
  have htk : t≤k := by
    have hh : 0≤(∑ y : I, if y∈T then 0 else A i0.val y) := by
      apply Finset.sum_nonneg
      intro y _
      split_ifs
      · omega
      · rcases hA.binary i0.val y with h|h <;> omega
    rw [hOut i0] at hh
    omega
  have hCol (y : I) : (∑ i : S, if y∈T then 0 else A i.val y) ≤ (if y∈U then 1 else 0 : ℤ) := by
    by_cases hy : y∈T
    · by_cases hu : y∈U <;> simp [hy,hu]
    simp only [ite_eq_right hy]
    by_cases hu : y∈U
    · rw [ite_eq_left hu]
      exact outside_count_le_one (fun i : S => A i.val y)
        (fun i => hA.binary i.val y) (fun i j hn => actual_selected_outside_single hA hsize a
          i.val j.val y (fun hh => hn (Subtype.ext hh))
          ((mem_pointsOfLength L a i.val).mp i.property)
          ((mem_pointsOfLength L a j.val).mp j.property) (hminC y hy))
    · rw [ite_eq_right hu]
      have hnot : ¬ a∣pointLength R y := by
        intro hd
        have hp := pointLength_ge_three R y
        have le := Nat.le_of_dvd (by omega : 0<pointLength R y) hd
        have ne : pointLength R y≠a := fun hh => hy ((mem_pointsOfLength R a y).mpr hh)
        exact hu ((mem_eligiblePoints R a y).mpr ⟨by omega,hd⟩)
      have hz : (∑ i : S, A i.val y)=0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hi := (mem_pointsOfLength L a i.val).mp i.property
        apply actual_incomparable_zero hA hsize i.val y
        · change ¬ pointLength L i.val∣pointLength R y
          rw [hi]
          exact hnot
        · change ¬ pointLength R y∣pointLength L i.val
          rw [hi]
          exact hminC y hy
      rw [hz]
  have hcap : (S.card : ℤ)*(k-t)≤(U.card : ℤ) := by
    have hsums : (∑ i : S, ∑ y : I, if y∈T then 0 else A i.val y)=(S.card : ℤ)*(k-t) := by
      simp only [hOut,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [←hsums,Finset.sum_comm]
    have hh := Finset.sum_le_sum (fun y (_ : y∈(Finset.univ : Finset I)) => hCol y)
    simpa using hh
  have hDis : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have hh := (mem_eligiblePoints R a y).mp hy
    have hEq := (mem_pointsOfLength R a y).mp hy'
    omega
  have hcard : U.card+T.card ≤ Fintype.card I := by
    rw [← Finset.card_union_of_disjoint hDis]
    exact Finset.card_le_univ _
  have hc : (U.card : ℤ)+(T.card : ℤ)≤(Fintype.card I : ℤ) := by exact_mod_cast hcard
  have hcap2 : (S.card : ℤ)*(k-t+1)≤(Fintype.card I : ℤ) := by
    rw [mul_add,mul_one]
    change (S.card : ℤ)=t*(t-1)+3 at hs
    change (T.card : ℤ)=t*(t-1)+3 at hts
    omega
  have hgap : t=k ∨ (t-1)^2≤k-3 := by
    by_cases h : t=k
    · exact Or.inl h
    · exact Or.inr (capacity_gap k t _ _ hsize hs (by omega) hcap2)
  refine ⟨htn,htk,hcap,hgap,?_⟩
  constructor
  · intro he z
    have hh : (S.card : ℤ)=(Fintype.card I : ℤ) := by rw [hsize,←he]; exact hs
    have hS : S=Finset.univ := S.eq_univ_of_card (by exact_mod_cast hh)
    exact (mem_pointsOfLength L a z).mp (by rw [←show S=pointsOfLength L a from rfl,hS]; simp)
  · intro h
    have hUS : S=Finset.univ := by
      ext z
      exact ⟨fun _=>Finset.mem_univ _,fun _=>(mem_pointsOfLength L a z).mpr (h z)⟩
    have hUT : T=Finset.univ := by
      ext z
      refine ⟨fun _=>Finset.mem_univ _,fun _=>?_⟩
      obtain ⟨w,hw⟩ := other_shore_point_length hA hk hsize z
      exact (mem_pointsOfLength R a z).mpr (hw.symm.trans (h w))
    have hsum := hOut i0
    rw [hUT] at hsum
    simp at hsum
    omega

end SymconfGeneral
#print axioms SymconfGeneral.points_multiplicity
#print axioms SymconfGeneral.eligible_cardinality
#print axioms SymconfGeneral.actual_stratum_capacity
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- The divisor-minimal theorem C* on the literal original incidence.
All selected rows and columns are the vertices of the actual length-a
leave components. Eligible-point cardinality is exactly the sum of longer
divisible component sizes (eligible_cardinality). Selected cardinality is
a times the actual multiplicity (points_multiplicity). -/
theorem actual_Cstar {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    let S := pointsOfLength (originalRowLayout hA hsize) a
    let T := pointsOfLength (originalRowLayout hA.transpose hsize) a
    let U := eligiblePoints (originalRowLayout hA.transpose hsize) a
    let X := restrictMat A S T
    ∃ t : ℤ, (∀ i, ∑ j, X i j=t) ∧ (∀ j, ∑ i, X i j=t) ∧
      X*Xᵀ = diagonal (fun _ => t-1)+(Matrix.of (fun _ _ => (1:ℤ)) : Matrix (↥S) (↥S) ℤ) -
        restrictMat (rowLeave k A) S S ∧
      Xᵀ*X = diagonal (fun _ => t-1)+(Matrix.of (fun _ _ => (1:ℤ)) : Matrix (↥T) (↥T) ℤ) -
        restrictMat (colLeave k A) T T ∧
      (S.card : ℤ)=t*(t-1)+3 ∧ (T.card : ℤ)=t*(t-1)+3 ∧
      0≤t ∧ t≤k ∧ (S.card : ℤ)*(k-t)≤(U.card : ℤ) ∧
      (t=k ∨ (t-1)^2≤k-3) ∧
      (t=k ↔ ∀ x, pointLength (originalRowLayout hA hsize) x=a) := by
  obtain ⟨t,hr,hc,hR,hC,hS,hT⟩ := actual_regular_stratum hA hk hsize a hfound hmin
  obtain ⟨ht0,htk,hcap,hgap,huniform⟩ :=
    actual_stratum_capacity hA hk hsize a hfound hmin t hr hS hT
  exact ⟨t,hr,hc,hR,hC,hS,hT,ht0,htk,hcap,hgap,huniform⟩

end SymconfGeneral
#print axioms SymconfGeneral.actual_Cstar
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- If a is a genuine minimal row length, every column through a row of
length a has length divisible by a. -/
theorem actual_minimal_neighbour_multiple {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (a : ℕ) (ha : 0<a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x)
    (x y : I) (hx : pointLength (originalRowLayout hA hsize) x=a)
    (hxy : A x y=1) : a∣pointLength (originalRowLayout hA.transpose hsize) y := by
  by_contra h
  have hd : ¬ pointLength (originalRowLayout hA.transpose hsize) y∣a := by
    intro hy
    obtain ⟨z,hz⟩ := other_shore_point_length hA hk hsize y
    have hh := hmin z (hz ▸ hy)
    rw [hz] at hh
    have he := le_antisymm (Nat.le_of_dvd ha hy) hh
    exact h (he ▸ dvd_refl a)
  have he := actual_incomparable_zero hA hsize x y (by rw [hx]; exact h)
    (by rw [hx]; exact hd)
  omega

/-- Distinct divisor-minimal row strata share columns only at exactly
the least common multiple of their cycle lengths. Every pair of actual
rows has such a common column. -/
theorem actual_cross_lcm {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (a b : ℕ) (hab : a≠b)
    (hma : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x)
    (hmb : ∀ x, pointLength (originalRowLayout hA hsize) x∣b →
      b≤pointLength (originalRowLayout hA hsize) x)
    (x x' : I) (hx : pointLength (originalRowLayout hA hsize) x=a)
    (hx' : pointLength (originalRowLayout hA hsize) x'=b) :
    ∃ y, pointLength (originalRowLayout hA.transpose hsize) y=Nat.lcm a b ∧ A x y=1 ∧ A x' y=1 := by
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  have ha : 0<a := by have := pointLength_ge_three L x; change pointLength L x=a at hx; omega
  have hb : 0<b := by have := pointLength_ge_three L x'; change pointLength L x'=b at hx'; omega
  have hne : x≠x' := by intro h; rw [h,hx'] at hx; exact hab hx.symm
  have hleave : rowLeave k A x x'=0 := by
    rcases rowLeave_binary hA x x' with h|h
    · exact h
    have he := length_of_leave_edge (rowLeave k A) _ _ L x x' h
    change pointLength L x=a at hx
    change pointLength L x'=b at hx'
    rw [hx,hx'] at he
    exact False.elim (hab he)
  rw [rowLeave_offdiag (k:=k) (A:=A) hne] at hleave
  have hc : (∑ y, A x y*A x' y) = 1 := by omega
  have hv : ∃ y, A x y=1 ∧ A x' y=1 := by
    by_contra h
    have hz : (∑ y, A x y*A x' y)=0 := by
      apply Finset.sum_eq_zero
      intro y _
      rcases hA.binary x y with h1|h1 <;> rcases hA.binary x' y with h2|h2
      · simp [h1]
      · simp [h1]
      · simp [h2]
      · exact False.elim (h ⟨y,h1,h2⟩)
    omega
  obtain ⟨y,hy,hy'⟩ := hv
  let c := pointLength R y
  let n := Nat.lcm a b
  have hac : a∣c := actual_minimal_neighbour_multiple hA hk hsize a ha hma x y hx hy
  have hbc : b∣c := actual_minimal_neighbour_multiple hA hk hsize b hb hmb x' y hx' hy'
  have hcn : c∣n := by
    by_contra hd
    have hr0 := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
    have hc0 := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
    have hf : (L.rotation^n) x=x := (pointLength_fixed L x n).mpr (by rw [hx]; exact Nat.dvd_lcm_left a b)
    have hf' : (L.rotation^n) x'=x' := (pointLength_fixed L x' n).mpr (by rw [hx']; exact Nat.dvd_lcm_right a b)
    have hshift : (R.rotation^n) y≠y := fun h => hd ((pointLength_fixed R y n).mp h)
    have q := row_period_implies_column_period hA L.rotation R.rotation hr0 hc0 n x y hf
    have q' := row_period_implies_column_period hA L.rotation R.rotation hr0 hc0 n x' y hf'
    exact hA.no_rectangle hne hshift.symm hy (q.trans hy) hy' (q'.trans hy')
  exact ⟨y,Nat.dvd_antisymm hcn (Nat.lcm_dvd hac hbc),hy,hy'⟩

/-- Each pair of points of two distinct minimal lengths consumes a distinct
actual column of the lcm type; a stronger aggregate cross-stratum bound. -/
theorem actual_cross_capacity {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (a b : ℕ) (hab : a≠b)
    (hma : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x)
    (hmb : ∀ x, pointLength (originalRowLayout hA hsize) x∣b →
      b≤pointLength (originalRowLayout hA hsize) x) :
    (pointsOfLength (originalRowLayout hA hsize) a).card *
      (pointsOfLength (originalRowLayout hA hsize) b).card ≤
      (pointsOfLength (originalRowLayout hA.transpose hsize) (Nat.lcm a b)).card := by
  classical
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let S := pointsOfLength L a
  let T := pointsOfLength L b
  let U := pointsOfLength R (Nat.lcm a b)
  have hchoose (z : (↥S) × (↥T)) : ∃ y : U, A z.1.val y.val=1 ∧ A z.2.val y.val=1 := by
    obtain ⟨y,hy,h1,h2⟩ := actual_cross_lcm hA hk hsize a b hab hma hmb z.1.val z.2.val
      ((mem_pointsOfLength L a z.1.val).mp z.1.property)
      ((mem_pointsOfLength L b z.2.val).mp z.2.property)
    exact ⟨⟨y,(mem_pointsOfLength R _ y).mpr hy⟩,h1,h2⟩
  choose f hf using hchoose
  have hinj : Function.Injective f := by
    intro z z' he
    have hx := (mem_pointsOfLength L a z.1.val).mp z.1.property
    have hx' := (mem_pointsOfLength L a z'.1.val).mp z'.1.property
    have hy := (mem_pointsOfLength L b z.2.val).mp z.2.property
    have hy' := (mem_pointsOfLength L b z'.2.val).mp z'.2.property
    have ha : 0<a := by have := pointLength_ge_three L z.1.val; omega
    have hb : 0<b := by have := pointLength_ge_three L z.2.val; omega
    have hna : ¬ Nat.lcm a b ∣ a := by
      intro hn
      have hd := (Nat.dvd_lcm_right a b).trans hn
      have hm := hma z.2.val (by rw [hy]; exact hd)
      rw [hy] at hm
      exact hab (le_antisymm hm (Nat.le_of_dvd ha hd))
    have hnb : ¬ Nat.lcm a b ∣ b := by
      intro hn
      have hd := (Nat.dvd_lcm_left a b).trans hn
      have hm := hmb z.1.val (by rw [hx]; exact hd)
      rw [hx] at hm
      exact hab (le_antisymm (Nat.le_of_dvd hb hd) hm)
    have hU := (mem_pointsOfLength R _ (f z).val).mp (f z).property
    have h1 : z.1=z'.1 := by
      by_contra hh
      have q := actual_selected_outside_single hA hsize a z.1.val z'.1.val (f z).val
        (fun h => hh (Subtype.ext h)) hx hx' (by rw [hU]; exact hna)
      exact q ⟨(hf z).1,by rw [he]; exact (hf z').1⟩
    have h2 : z.2=z'.2 := by
      by_contra hh
      have q := actual_selected_outside_single hA hsize b z.2.val z'.2.val (f z).val
        (fun h => hh (Subtype.ext h)) hy hy' (by rw [hU]; exact hnb)
      exact q ⟨(hf z).2,by rw [he]; exact (hf z').2⟩
    exact Prod.ext h1 h2
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_prod,Fintype.card_coe] using hc

end SymconfGeneral
#print axioms SymconfGeneral.actual_minimal_neighbour_multiple
#print axioms SymconfGeneral.actual_cross_lcm
#print axioms SymconfGeneral.actual_cross_capacity

namespace SymconfGeneral.PrimeResidue

theorem allowed_square11 (x : ZMod 11) :
    (x*x).val = 0 ∨ (x*x).val = 1 ∨ (x*x).val = 3 ∨
    (x*x).val = 4 ∨ (x*x).val = 5 ∨ (x*x).val = 9 := by
  fin_cases x <;> decide

theorem allowed_residue_of_square11 (p : ℕ) (h : IsSquare (p : ZMod 11)) :
    p % 11 = 0 ∨ p % 11 = 1 ∨ p % 11 = 3 ∨
    p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9 := by
  obtain ⟨x,hx⟩ := h
  have h' := allowed_square11 x
  rw [← hx, ZMod.val_natCast] at h'
  exact h'

theorem discriminant_square (p : ℕ) (t : ℤ)
    (h : (p : ℤ) ∣ t^2-t+3) : IsSquare (-11 : ZMod p) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (t^2-t+3) p).2 h
  push_cast at hz
  refine ⟨2*(t : ZMod p)-1, ?_⟩
  calc
    (-11 : ZMod p) = 4*((t : ZMod p)^2-t+3)-11 := by rw [hz]; ring
    _ = (2*(t : ZMod p)-1)*(2*(t : ZMod p)-1) := by ring

theorem not_two_dvd (t : ℤ) : ¬ (2 : ℤ) ∣ t^2-t+3 := by
  intro h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (t^2-t+3) 2).2 h
  push_cast at hz
  have hfinite : ∀ x : ZMod 2, x^2-x+3 ≠ 0 := by decide
  exact hfinite _ hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem not_121_dvd (t : ℤ) : ¬ (121 : ℤ) ∣ t^2-t+3 := by
  intro h
  obtain ⟨x,hx⟩ := discriminant_square 121 t h
  have hfinite : ∀ x : ZMod 121, (-11 : ZMod 121) ≠ x*x := by decide
  exact hfinite x hx

theorem no_primePower_of_no_prime (p t : ℤ) (j : ℕ) (hj : j ≠ 0)
    (hp : ¬ p ∣ t^2-t+3) : ¬ p^j ∣ t^2-t+3 := by
  intro h
  exact hp ((dvd_pow_self p hj).trans h)

theorem exponent_eleven_le_one (t : ℤ) (j : ℕ)
    (h : (11 : ℤ)^j ∣ t^2-t+3) : j ≤ 1 := by
  by_contra hn
  have hj : 2 ≤ j := by omega
  have hh : (11 : ℤ)^2 ∣ t^2-t+3 := (pow_dvd_pow 11 hj).trans h
  exact not_121_dvd t (by norm_num at hh ⊢; exact hh)

end SymconfGeneral.PrimeResidue
#print axioms SymconfGeneral.PrimeResidue.allowed_square11
#print axioms SymconfGeneral.PrimeResidue.allowed_residue_of_square11
#print axioms SymconfGeneral.PrimeResidue.discriminant_square
#print axioms SymconfGeneral.PrimeResidue.not_two_dvd
#print axioms SymconfGeneral.PrimeResidue.not_121_dvd
#print axioms SymconfGeneral.PrimeResidue.no_primePower_of_no_prime
#print axioms SymconfGeneral.PrimeResidue.exponent_eleven_le_one


namespace SymconfGeneral.PrimeResiduePigeon

def N (a b : ℤ) : ℤ := a^2+a*b+3*b^2

theorem square11_from_small_multiplier (m : ℤ) (x y : ZMod 11)
    (hm : m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 5)
    (h : 4*(m : ZMod 11)*y = x*x) : IsSquare y := by
  rcases hm with rfl | rfl | rfl | rfl
  · refine ⟨6*x, ?_⟩
    have hh : (6 : ZMod 11)^2 * (4*1) = 1 := by decide
    push_cast at h
    calc
      y = (6 : ZMod 11)^2 * (4*1*y) := by rw [← mul_assoc, hh, one_mul]
      _ = (6*x)*(6*x) := by rw [h]; ring
  · refine ⟨x, ?_⟩
    have hh : (4 : ZMod 11)*3 = 1 := by decide
    push_cast at h
    rwa [hh, one_mul] at h
  · refine ⟨3*x, ?_⟩
    have hh : (3 : ZMod 11)^2 * (4*4) = 1 := by decide
    push_cast at h
    calc
      y = (3 : ZMod 11)^2 * (4*4*y) := by rw [← mul_assoc, hh, one_mul]
      _ = (3*x)*(3*x) := by rw [h]; ring
  · refine ⟨4*x, ?_⟩
    have hh : (4 : ZMod 11)^2 * (4*5) = 1 := by decide
    push_cast at h
    calc
      y = (4 : ZMod 11)^2 * (4*5*y) := by rw [← mul_assoc, hh, one_mul]
      _ = (4*x)*(4*x) := by rw [h]; ring

theorem norm_even (a b : ℤ) (h : (2:ℤ) ∣ N a b) :
    (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (N a b) 2).2 h
  simp only [N, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hz
  have hf : ∀ x y : ZMod 2, x^2+x*y+3*y^2 = 0 → x=0 ∧ y=0 := by decide
  obtain ⟨ha,hb⟩ := hf (a:ZMod 2) (b:ZMod 2) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).1 ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).1 hb⟩

theorem not_two_multiplier (a b p : ℤ) (hp : ¬ (2:ℤ) ∣ p) (h : N a b = p*2) : False := by
  obtain ⟨ha,hb⟩ := norm_even a b ⟨p, by rw [h]; ring⟩
  obtain ⟨a',rfl⟩ := ha
  obtain ⟨b',rfl⟩ := hb
  apply hp
  refine ⟨N a' b', ?_⟩
  simp only [N] at *
  nlinarith

theorem small_norm_witness (p : ℕ) (hp : 0 < p) (t : ℤ)
    (ht : (p : ℤ) ∣ t^2-t+3) :
    ∃ a b : ℤ, 0 < N a b ∧ N a b ≤ 5*p ∧ (p:ℤ) ∣ N a b := by
  let B := Nat.sqrt p
  let f : Fin (B+1) × Fin (B+1) → Fin p :=
    fun x => ⟨(((x.1.val : ℤ)+x.2.val*t) % (p:ℤ)).toNat, by
      have hh := Int.emod_lt_of_pos ((x.1.val : ℤ)+x.2.val*t) (show (0:ℤ)<p by exact_mod_cast hp)
      have hh' := Int.emod_nonneg ((x.1.val : ℤ)+x.2.val*t) (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne')
      omega⟩
  have hc : Fintype.card (Fin p) < Fintype.card (Fin (B+1) × Fin (B+1)) := by
    simp only [Fintype.card_fin,Fintype.card_prod]
    exact Nat.lt_succ_sqrt p
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let a : ℤ := (x.1.val : ℤ)-y.1.val
  let b : ℤ := (x.2.val : ℤ)-y.2.val
  have ha1 : -(B:ℤ) ≤ a := by dsimp [a]; omega
  have ha2 : a ≤ (B:ℤ) := by dsimp [a]; omega
  have hb1 : -(B:ℤ) ≤ b := by dsimp [b]; omega
  have hb2 : b ≤ (B:ℤ) := by dsimp [b]; omega
  have hnz : ¬ (a=0 ∧ b=0) := by
    rintro ⟨ha,hb⟩
    apply hxy
    apply Prod.ext
    · apply Fin.ext; dsimp [a] at ha; omega
    · apply Fin.ext; dsimp [b] at hb; omega
  have hsq : (2*a+b)^2+11*b^2 = 4*N a b := by unfold N; ring
  have hpos : 0 < N a b := by
    by_contra h
    have hb : b=0 := by nlinarith [sq_nonneg (2*a+b), sq_nonneg b]
    have ha : a=0 := by
      by_contra ha
      have hN : N a b = a^2 := by simp [N,hb]
      nlinarith [sq_pos_of_ne_zero ha]
    exact hnz ⟨ha,hb⟩
  have hBsq : (B:ℤ)^2 ≤ (p:ℤ) := by exact_mod_cast Nat.sqrt_le' p
  have haSq : a^2 ≤ (B:ℤ)^2 := by
    nlinarith [mul_nonneg (show 0≤(B:ℤ)+a by omega) (show 0≤(B:ℤ)-a by omega)]
  have hbSq : b^2 ≤ (B:ℤ)^2 := by
    nlinarith [mul_nonneg (show 0≤(B:ℤ)+b by omega) (show 0≤(B:ℤ)-b by omega)]
  have hbound : N a b ≤ 5*p := by
    unfold N
    nlinarith [sq_nonneg (a-b)]
  refine ⟨a,b,hpos,hbound,?_⟩
  have hxe : ((x.1.val : ℤ)+x.2.val*t) % (p:ℤ) = ((y.1.val : ℤ)+y.2.val*t) % (p:ℤ) := by
    have h := congrArg Fin.val he
    dsimp [f] at h
    have hx := Int.emod_nonneg ((x.1.val : ℤ)+x.2.val*t) (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne')
    have hy := Int.emod_nonneg ((y.1.val : ℤ)+y.2.val*t) (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne')
    omega
  have hz : (a : ZMod p)+(b:ZMod p)*(t:ZMod p)=0 := by
    have h := congrArg (fun s : ℤ => (s : ZMod p)) hxe
    rw [ZMod.intCast_mod,ZMod.intCast_mod] at h
    push_cast at h
    dsimp [a,b]
    push_cast
    calc
      _ = ((x.1.val:ZMod p)+(x.2.val:ZMod p)*(t:ZMod p)) -
        ((y.1.val:ZMod p)+(y.2.val:ZMod p)*(t:ZMod p)) := by ring
      _ = 0 := sub_eq_zero.mpr h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (N a b) p).1
  have ht' := (ZMod.intCast_zmod_eq_zero_iff_dvd (t^2-t+3) p).2 ht
  push_cast at ht'
  simp only [N,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
  calc
    _ = ((a:ZMod p)+(b:ZMod p)*(t:ZMod p))*
      ((a:ZMod p)+(b:ZMod p)*(1-(t:ZMod p)))+(b:ZMod p)^2*((t:ZMod p)^2-t+3) := by ring
    _ = 0 := by rw [hz,ht']; ring

theorem prime_residue_square (p : ℕ) (hp : 0<p) (hpodd : ¬ (2:ℤ) ∣ (p:ℤ)) (t : ℤ)
    (ht : (p:ℤ) ∣ t^2-t+3) : IsSquare (p : ZMod 11) := by
  obtain ⟨a,b,hn,hbound,m,hm⟩ := small_norm_witness p hp t ht
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  have hm1 : 1≤m := by
    by_contra hh
    have h := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp') (show m≤0 by omega)
    omega
  have hm5 : m≤5 := by
    by_contra hh
    have h := mul_lt_mul_of_pos_left (show (5:ℤ)<m by omega) hp'
    nlinarith
  have hm2 : m≠2 := by
    rintro rfl
    exact not_two_multiplier a b p hpodd hm
  have hms : m=1 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
  apply square11_from_small_multiplier m (2*(a:ZMod 11)+b) (p:ZMod 11) hms
  have h : 4*m*(p:ℤ) = (2*a+b)^2+11*b^2 := by simp only [N] at hm; nlinarith
  have h' := congrArg (fun s : ℤ => (s:ZMod 11)) h
  push_cast at h'
  have hz : (11:ZMod 11)=0 := by decide
  rw [hz,zero_mul,add_zero,pow_two] at h'
  exact h'

theorem positive_divisor_residue (p : ℕ) (hp : 0 < p) (t : ℤ)
    (ht : (p:ℤ) ∣ t^2-t+3) :
    p % 11 = 0 ∨ p % 11 = 1 ∨ p % 11 = 3 ∨
    p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9 := by
  have ho : ¬ (2:ℤ) ∣ (p:ℤ) := by
    intro h
    exact PrimeResidue.not_two_dvd t (h.trans ht)
  exact PrimeResidue.allowed_residue_of_square11 p
    (prime_residue_square p hp ho t ht)

theorem forbidden_primePower (p : ℕ) (hp : 0 < p) (t : ℤ) (j : ℕ) (hj : j ≠ 0)
    (hr : p % 11 = 2 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 10) :
    ¬ (p:ℤ)^j ∣ t^2-t+3 := by
  intro h
  have hs := positive_divisor_residue p hp t ((dvd_pow_self (p:ℤ) hj).trans h)
  omega

end SymconfGeneral.PrimeResiduePigeon
#print axioms SymconfGeneral.PrimeResiduePigeon.prime_residue_square
#print axioms SymconfGeneral.PrimeResiduePigeon.small_norm_witness
#print axioms SymconfGeneral.PrimeResiduePigeon.positive_divisor_residue
#print axioms SymconfGeneral.PrimeResiduePigeon.forbidden_primePower

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- Every actual occurring cycle length has an actual divisor-minimal
cycle length dividing it. No finite-profile enumeration needed. -/
theorem actual_minimal_length_divisor {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (n : ℕ)
    (hex : ∃ x, pointLength (originalRowLayout hA hsize) x=n) :
    ∃ a : ℕ, (∃ x, pointLength (originalRowLayout hA hsize) x=a) ∧ a∣n ∧
      ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : ∃ x, pointLength (originalRowLayout hA hsize) x∣n ∧
        pointLength (originalRowLayout hA hsize) x<n
    · obtain ⟨x,hx,hlt⟩ := h
      obtain ⟨a,he,hd,hm⟩ := ih _ hlt ⟨x,rfl⟩
      exact ⟨a,he,hd.trans hx,hm⟩
    · exact ⟨n,hex,dvd_refl n,fun x hx => by by_contra hh; exact h ⟨x,hx,by omega⟩⟩

/-- The actual size of a divisor-minimal stratum is a norm polynomial
divisible by its actual cycle length. -/
theorem actual_minimal_length_divides_norm {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    ∃ t : ℤ, (a:ℤ) ∣ t^2-t+3 := by
  classical
  let L := originalRowLayout hA hsize
  let : Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨t,hr,hc,hR,hC,hs,ht,h0,h1,hcap,hgap,hu⟩ := actual_Cstar hA hk hsize a hfound hmin
  refine ⟨t, (Symconf59.lengthCount L.len a : ℤ), ?_⟩
  have hcount := points_multiplicity L a
  have hh : ((pointsOfLength L a).card:ℤ)=(a:ℤ)*(Symconf59.lengthCount L.len a:ℤ) := by exact_mod_cast hcount
  change ((pointsOfLength L a).card:ℤ)=t*(t-1)+3 at hs
  linear_combination hh-hs

/-- The actual minimal length and each positive divisor satisfy the proved
modulo-11 residue obstruction; there is no unproved quadratic reciprocity
step in this endpoint. -/
theorem actual_minimal_divisor_residue {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a p : ℕ) (hp : 0<p) (hd : p∣a)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    p%11=0 ∨ p%11=1 ∨ p%11=3 ∨ p%11=4 ∨ p%11=5 ∨ p%11=9 := by
  obtain ⟨t,ht⟩ := actual_minimal_length_divides_norm hA hk hsize a hfound hmin
  exact PrimeResiduePigeon.positive_divisor_residue p hp t ((Int.natCast_dvd_natCast.mpr hd).trans ht)

/-- No actual minimal length is divisible by 121. -/
theorem actual_minimal_not_eleven_sq {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    ¬ 121∣a := by
  intro hd
  obtain ⟨t,ht⟩ := actual_minimal_length_divides_norm hA hk hsize a hfound hmin
  have hh : (121:ℤ) ∣ t^2-t+3 := (Int.natCast_dvd_natCast.mpr hd).trans ht
  have he : t^2-t+3=t*(t-1)+3 := by ring
  rw [he] at hh
  exact not_eleven_square_dvd t hh

/-- All pure powers of a forbidden prime are absent, even if a proposed
cycle length itself is not divisor-minimal. -/
theorem actual_forbidden_primePower {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (p j : ℕ) (hp : Nat.Prime p)
    (hr : p%11=2 ∨ p%11=6 ∨ p%11=7 ∨ p%11=8 ∨ p%11=10) :
    ¬ ∃ x, pointLength (originalRowLayout hA hsize) x=p^j := by
  intro hh
  obtain ⟨a,ha,hd,hm⟩ := actual_minimal_length_divisor hA hsize (p^j) hh
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have h3 : 3≤a := by obtain ⟨z,hz⟩ := ha; rw [←hz]; exact pointLength_ge_three _ z
  have hpos : i≠0 := by intro h; rw [h,pow_zero] at he; omega
  have hpa : p∣a := he.symm ▸ dvd_pow_self p hpos
  have hs := actual_minimal_divisor_residue hA hk hsize a p hp.pos hpa ha hm
  omega

/-- If any pure power of 11 occurs, a literal 11-cycle must occur. -/
theorem actual_eleven_power_requires_eleven {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (j : ℕ)
    (hh : ∃ x, pointLength (originalRowLayout hA hsize) x=11^j) :
    ∃ x, pointLength (originalRowLayout hA hsize) x=11 := by
  obtain ⟨a,ha,hd,hm⟩ := actual_minimal_length_divisor hA hsize (11^j) hh
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hd
  have h3 : 3≤a := by obtain ⟨z,hz⟩ := ha; rw [←hz]; exact pointLength_ge_three _ z
  have hpos : i≠0 := by intro h; rw [h,pow_zero] at he; omega
  have hle : i < 2 := by
    by_contra! hh
    have hd' : 121∣a := by rw [he]; exact pow_dvd_pow 11 hh
    exact actual_minimal_not_eleven_sq hA hk hsize a ha hm hd'
  have hi1 : i=1 := by omega
  rw [hi1,pow_one] at he
  exact he ▸ ha

end SymconfGeneral
#print axioms SymconfGeneral.actual_minimal_length_divisor
#print axioms SymconfGeneral.actual_minimal_length_divides_norm
#print axioms SymconfGeneral.actual_minimal_divisor_residue
#print axioms SymconfGeneral.actual_minimal_not_eleven_sq
#print axioms SymconfGeneral.actual_forbidden_primePower
#print axioms SymconfGeneral.actual_eleven_power_requires_eleven
