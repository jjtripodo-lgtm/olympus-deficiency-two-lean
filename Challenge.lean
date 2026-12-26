module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.IntervalCases
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section
set_option linter.unusedSectionVars false

section
/-! Actual cycle coordinates for each connected component of any
finite simple degree-two graph, including either original leave. -/
namespace Symconf59

def cnext {n : ℕ} (i : Fin n) : Fin n :=
  letI : NeZero n := ⟨Nat.ne_zero_of_lt i.isLt⟩
  i+1

def cprev {n : ℕ} (i : Fin n) : Fin n :=
  letI : NeZero n := ⟨Nat.ne_zero_of_lt i.isLt⟩
  i-1

structure CycleLayout {V : Type*} (G : SimpleGraph V) where
  len : G.ConnectedComponent → ℕ
  minLen : ∀ c, 3≤len c
  sites : ∀ c, Fin (len c) ≃ c.supp
  adj : ∀ c (i j : Fin (len c)),
    G.Adj (sites c i).val (sites c j).val ↔ j=cnext i ∨ j=cprev i

section Graph
open SimpleGraph
variable {V : Type*} [Finite V] (G : SimpleGraph V)

theorem cnext_prev {n : ℕ} (i : Fin n) : cnext (cprev i)=i := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt i.isLt⟩
  change (i-1)+1=i
  exact sub_add_cancel i 1

theorem next_prev_distinct {n : ℕ} (hn : 3≤n) (i : Fin n) :
    cnext i≠cprev i := by
  have : NeZero n := ⟨by omega⟩
  intro h
  change i+1=i-1 at h
  have h' : i+1+1=i := by rw [h,sub_add_cancel]
  have h₂ : (2:Fin n)=0 := by
    apply add_left_cancel (a:=i)
    have he : (1:Fin n)+1=2 := by
      apply Fin.ext
      change (1%n+1%n)%n=2%n
      rw [Nat.mod_eq_of_lt (by omega : 1<n)]
    rw [← he,← add_assoc,h',add_zero]
  have he := congrArg Fin.val h₂
  change (2%n)=0%n at he
  rw [Nat.mod_eq_of_lt (by omega : 2<n),Nat.zero_mod] at he
  omega

theorem component_chart_exists
    (hG : G.IsCycles) (hNonempty : ∀v, (G.neighborSet v).Nonempty)
    (c : G.ConnectedComponent) :
    ∃ (l : ℕ) (e : Fin l ≃ c.supp),
      3≤l ∧ ∀ i j, G.Adj (e i).val (e j).val ↔ j=cnext i ∨ j=cprev i := by
  classical
  obtain ⟨v,hv⟩ := c.nonempty_supp
  obtain ⟨w,hw,hV⟩ := hG.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv (hNonempty v)
  let l := w.length
  have hl : 3≤l := hw.three_le_length
  let : NeZero l := ⟨by omega⟩
  let E : Fin l → c.supp := fun i => ⟨w.getVert i.val,by
    rw [← hV,Walk.mem_verts_toSubgraph]
    exact w.getVert_mem_support i.val⟩
  have hinj : Function.Injective E := by
    intro i j h
    apply Fin.ext
    exact hw.getVert_injOn' (by change i.val≤w.length-1; omega)
      (by change j.val≤w.length-1; omega) (congrArg Subtype.val h)
  have hsurj : Function.Surjective E := by
    intro z
    have hz : z.val∈w.support := by
      rw [← Walk.mem_verts_toSubgraph,hV]
      exact z.property
    obtain ⟨i,hi⟩ := List.get_of_mem hz
    have hie : w.getVert i.val=z.val := (w.support_getElem_eq_getVert i.isLt).symm.trans hi
    have hib : i.val≤l := by
      let j := i.val
      have hh : j<w.support.length := i.isLt
      rw [w.length_support] at hh
      change j≤l
      omega
    by_cases he : i.val=l
    · refine ⟨0,Subtype.ext ?_⟩
      change w.getVert 0=z.val
      rw [he,Walk.getVert_length] at hie
      rwa [Walk.getVert_zero]
    · refine ⟨⟨i.val,by omega⟩,Subtype.ext hie⟩
  let e := Equiv.ofBijective E ⟨hinj,hsurj⟩
  have hforward (i : Fin l) : G.Adj (e i).val (e (cnext i)).val := by
    have hh := w.adj_getVert_succ i.isLt
    change G.Adj (w.getVert i.val) (w.getVert (cnext i).val)
    have hs : (cnext i).val=(i.val+1)%l := by
      change (i.val+1%l)%l=(i.val+1)%l
      rw [Nat.mod_eq_of_lt (by omega : 1<l)]
    rw [hs]
    by_cases hi : i.val+1<l
    · simpa only [Nat.mod_eq_of_lt hi] using hh
    · have hv : i.val+1=l := by omega
      rw [hv,Nat.mod_self,Walk.getVert_zero]
      rw [hv,Walk.getVert_length] at hh
      exact hh
  have hback (i : Fin l) : G.Adj (e i).val (e (cprev i)).val := by
    have hh := (hforward (cprev i)).symm
    rwa [cnext_prev] at hh
  refine ⟨l,e,hl,?_⟩
  intro i j
  constructor
  · intro h
    by_cases he : j=cnext i
    · exact Or.inl he
    · right
      obtain ⟨a,ha,hUnique⟩ := hG.existsUnique_ne_adj (hforward i)
      have hn (j : Fin l) (h : j≠cnext i) : (e (cnext i)).val≠(e j).val :=
        fun heq => h (e.injective (Subtype.ext heq.symm))
      have ht := hUnique (e j).val ⟨hn j he,h⟩
      have hu := hUnique (e (cprev i)).val ⟨hn _ (next_prev_distinct hl i).symm,hback i⟩
      exact e.injective (Subtype.ext (ht.trans hu.symm))
  · rintro (rfl|rfl)
    · exact hforward i
    · exact hback i

/-- No spectral theorem: choose genuine simple cycle coordinates component
by component using the pin's exact finite-walk lemma. -/
noncomputable def cycleLayout_of_two_regular
    (hG : G.IsCycles) (hNonempty : ∀v, (G.neighborSet v).Nonempty) : CycleLayout G := by
  classical
  have hs := component_chart_exists G hG hNonempty
  choose l e hmin hadj using hs
  exact ⟨l,hmin,e,hadj⟩

end Graph

end Symconf59

namespace Symconf59
open SimpleGraph
open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V)

/-- The actual graph vertices are exhausted once by its disjoint
component supports. -/
noncomputable def graphComponentSites : (Σ c : G.ConnectedComponent, c.supp) ≃ V := by
  let f : (Σ c : G.ConnectedComponent, c.supp) → V := fun p => p.2.val
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨c,x⟩ ⟨d,y⟩ h
    change x.val=y.val at h
    have hc := (ConnectedComponent.mem_supp_iff c x.val).mp x.property
    have hd := (ConnectedComponent.mem_supp_iff d y.val).mp y.property
    have he : c=d := by
      rw [h] at hc
      exact hc.symm.trans hd
    subst d
    have hxy : x=y := Subtype.ext h
    subst y
    rfl
  · intro v
    exact ⟨⟨G.connectedComponentMk v,⟨v,(ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩,rfl⟩

/-- A global coordinate chart for every literal site in the leave,
not a separate comparison of isolated cycle counts. -/
noncomputable def CycleLayout.allSites {G : SimpleGraph V} (L : CycleLayout G) :
    (Σ c : G.ConnectedComponent, Fin (L.len c)) ≃ V :=
  (Equiv.sigmaCongrRight L.sites).trans (graphComponentSites G)

end Symconf59

/-! Orient each actual graph cycle, and recover exact common profile from
the two true matrix trace registers. -/
namespace Symconf59
open Matrix SimpleGraph Fin.NatCast
open scoped BigOperators Matrix

namespace CycleLayout
variable {V : Type*} {G : SimpleGraph V} (L : CycleLayout G)

noncomputable def move (n : ℕ) : Equiv.Perm (Σ c : G.ConnectedComponent,Fin (L.len c)) :=
  Equiv.sigmaCongrRight (fun c =>
    letI : NeZero (L.len c) := ⟨by have := L.minLen c; omega⟩
    Equiv.addRight (n:Fin (L.len c)))

noncomputable def rotation : Equiv.Perm V :=
  L.allSites.symm.trans ((L.move 1).trans L.allSites)

end CycleLayout
end Symconf59

namespace Symconf59
open scoped BigOperators
section Components
variable {C D : Type*} [Fintype C] [Fintype D]

def lengthCount (L : C → ℕ) (n : ℕ) : ℕ := (Finset.univ.filter (fun c => L c=n)).card

end Components
end Symconf59

namespace SymconfGeneral
open Matrix
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev IMat (I : Type*) := Matrix I I ℤ

def onesMat : IMat I := Matrix.of (fun _ _ => 1)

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


end SymconfGeneral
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


variable {k : ℤ}

/-- Actual graph charts for arbitrary degree and finite incidence size. -/
noncomputable def originalRowLayout {A : IMat I} (h : Incidence k A)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) :
    Symconf59.CycleLayout (leaveGraph (rowLeave k A) (rowLeave_diag h) (rowLeave_symm A)) := by
  have hc := both_cycle_conditions (rowLeave k A) (rowLeave_diag h) (rowLeave_symm A)
    (rowLeave_binary h) (rowLeave_sum h hsize)
  exact Symconf59.cycleLayout_of_two_regular _ hc.1 hc.2

noncomputable def pointLength {G : SimpleGraph I} (L : Symconf59.CycleLayout G) (x : I) : ℕ :=
  L.len (L.allSites.symm x).1


noncomputable def pointsOfLength {G : SimpleGraph I}
    (L : Symconf59.CycleLayout G) (a : ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun x => pointLength L x=a)


def restrictMat (M : IMat I) (S T : Finset I) : Matrix (↥S) (↥T) ℤ :=
  Matrix.of fun x y => M x.val y.val


noncomputable def eligiblePoints {G : SimpleGraph I} (L : Symconf59.CycleLayout G)
    (a : ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun y => a<pointLength L y ∧ a∣pointLength L y)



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
  sorry

theorem actual_minimal_neighbour_multiple {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (a : ℕ) (ha : 0<a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x)
    (x y : I) (hx : pointLength (originalRowLayout hA hsize) x=a)
    (hxy : A x y=1) : a∣pointLength (originalRowLayout hA.transpose hsize) y := by
  sorry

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
  sorry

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
  sorry

theorem actual_minimal_length_divisor {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (n : ℕ)
    (hex : ∃ x, pointLength (originalRowLayout hA hsize) x=n) :
    ∃ a : ℕ, (∃ x, pointLength (originalRowLayout hA hsize) x=a) ∧ a∣n ∧
      ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x := by
  sorry

theorem actual_minimal_length_divides_norm {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    ∃ t : ℤ, (a:ℤ) ∣ t^2-t+3 := by
  sorry

theorem actual_minimal_divisor_residue {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a p : ℕ) (hp : 0<p) (hd : p∣a)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    p%11=0 ∨ p%11=1 ∨ p%11=3 ∨ p%11=4 ∨ p%11=5 ∨ p%11=9 := by
  sorry

theorem actual_minimal_not_eleven_sq {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    ¬ 121∣a := by
  sorry

theorem actual_forbidden_primePower {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (p j : ℕ) (hp : Nat.Prime p)
    (hr : p%11=2 ∨ p%11=6 ∨ p%11=7 ∨ p%11=8 ∨ p%11=10) :
    ¬ ∃ x, pointLength (originalRowLayout hA hsize) x=p^j := by
  sorry

theorem actual_eleven_power_requires_eleven {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (j : ℕ)
    (hh : ∃ x, pointLength (originalRowLayout hA hsize) x=11^j) :
    ∃ x, pointLength (originalRowLayout hA hsize) x=11 := by
  sorry

theorem component_degree_rotate {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) 
    (c : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (y : I) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    (∑ i : Fin (L.len c), A (L.allSites ⟨c,i⟩) (R.rotation y)) =
      ∑ i : Fin (L.len c), A (L.allSites ⟨c,i⟩) y := by
  sorry

theorem actual_component_cross_card {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (c d : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (hne : (originalRowLayout hA hsize).len c ≠ (originalRowLayout hA hsize).len d)
    (hmc : ∀ x, pointLength (originalRowLayout hA hsize) x∣(originalRowLayout hA hsize).len c →
      (originalRowLayout hA hsize).len c≤pointLength (originalRowLayout hA hsize) x)
    (hmd : ∀ x, pointLength (originalRowLayout hA hsize) x∣(originalRowLayout hA hsize).len d →
      (originalRowLayout hA hsize).len d≤pointLength (originalRowLayout hA hsize) x) :
    let L := originalRowLayout hA hsize
    ∃ U : Finset I, U.card=L.len c*L.len d ∧
      (∀ y, y∈U ↔ ∃ i : Fin (L.len c), ∃ j : Fin (L.len d),
        A (L.allSites ⟨c,i⟩) y=1 ∧ A (L.allSites ⟨d,j⟩) y=1) ∧
      (∀ y∈U, pointLength (originalRowLayout hA.transpose hsize) y=Nat.lcm (L.len c) (L.len d)) := by
  sorry

theorem actual_component_cross_cycles {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (c d : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (hne : (originalRowLayout hA hsize).len c ≠ (originalRowLayout hA hsize).len d)
    (hmc : ∀ x, pointLength (originalRowLayout hA hsize) x∣(originalRowLayout hA hsize).len c →
      (originalRowLayout hA hsize).len c≤pointLength (originalRowLayout hA hsize) x)
    (hmd : ∀ x, pointLength (originalRowLayout hA hsize) x∣(originalRowLayout hA hsize).len d →
      (originalRowLayout hA hsize).len d≤pointLength (originalRowLayout hA hsize) x) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    ∃ V : Finset (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose)
                      (rowLeave_symm Aᵀ)).ConnectedComponent,
      V.card=Nat.gcd (L.len c) (L.len d) ∧
      (∀ e∈V, R.len e=Nat.lcm (L.len c) (L.len d)) ∧
      ∀ e (i : Fin (R.len e)), e∈V ↔
        ∃ j : Fin (L.len c), ∃ j' : Fin (L.len d),
          A (L.allSites ⟨c,j⟩) (R.allSites ⟨e,i⟩)=1 ∧
          A (L.allSites ⟨d,j'⟩) (R.allSites ⟨e,i⟩)=1 := by
  sorry

theorem outside_component_unique {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (c d : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (hlen : (originalRowLayout hA hsize).len c=(originalRowLayout hA hsize).len d)
    (y : I) (hy : ¬ pointLength (originalRowLayout hA.transpose hsize) y∣(originalRowLayout hA hsize).len c)
    (i : Fin ((originalRowLayout hA hsize).len c))
    (j : Fin ((originalRowLayout hA hsize).len d))
    (hi : A ((originalRowLayout hA hsize).allSites ⟨c,i⟩) y=1)
    (hj : A ((originalRowLayout hA hsize).allSites ⟨d,j⟩) y=1) : c=d := by
  sorry

theorem normalized_budget {G H : SimpleGraph I} [Fintype G.ConnectedComponent]
    [Fintype H.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (R : Symconf59.CycleLayout H)
    (a : ℕ) (ha : 0<a) (k t : ℤ)
    (hcap : ((pointsOfLength L a).card:ℤ)*(k-t)≤(eligiblePoints R a).card) :
    (Symconf59.lengthCount L.len a : ℤ)*(k-t) ≤
      ∑ c : H.ConnectedComponent, if a<R.len c ∧ a∣R.len c then
        ((R.len c / a : ℕ):ℤ) else 0 := by
  sorry

theorem actual_normalized_capacity {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    let : Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
    let : Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent := Fintype.ofFinite _
    ∃ t : ℤ, (∀ i : pointsOfLength L a, ∑ j : pointsOfLength R a, A i.val j.val=t) ∧
      (Symconf59.lengthCount L.len a : ℤ)*(k-t) ≤
        ∑ c, if a<R.len c ∧ a∣R.len c then ((R.len c/a:ℕ):ℤ) else 0 := by
  sorry

theorem original_match_cycle_components {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ) = k*(k-1)+3) :
    ∃ e : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent ≃
        (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent,
      ∀ c, (originalRowLayout hA.transpose hsize).len (e c)=(originalRowLayout hA hsize).len c := by
  sorry

theorem points_multiplicity {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) :
    (pointsOfLength L a).card = a * Symconf59.lengthCount L.len a := by
  sorry

theorem eligible_cardinality {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) :
    (eligiblePoints L a).card =
      ∑ c : G.ConnectedComponent, if a<L.len c ∧ a∣L.len c then L.len c else 0 := by
  sorry

end SymconfGeneral


/-! V5 additional actual divisor-lattice and parity challenge endpoints. -/
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

noncomputable def pointsDividing {G : SimpleGraph I}
    (L : Symconf59.CycleLayout G) (a : ℕ) : Finset I := by
  classical
  exact Finset.univ.filter (fun x => pointLength L x∣a)

theorem actual_core_incidence {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a) :
    let S := pointsDividing (originalRowLayout hA hsize) a
    let T := pointsDividing (originalRowLayout hA.transpose hsize) a
    ∃ (t : ℤ) (e : (↥S) ≃ (↥T)),
      Incidence t (Matrix.of (fun i j : S => A i.val (e j).val)) ∧
      (S.card : ℤ)=t*(t-1)+3 ∧
      0≤t ∧ t≤k ∧ (t=k ∨ (t-1)^2≤k-3) := by
  sorry

theorem actual_lengths_lcm {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a b : ℕ)
    (ha : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hb : ∃ z, pointLength (originalRowLayout hA hsize) z=b) :
    ∃ u, pointLength (originalRowLayout hA hsize) u=Nat.lcm a b := by
  sorry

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
  sorry

theorem actual_core_is_principal {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a) :
    ∃ x, pointLength (originalRowLayout hA hsize) x∣a ∧
      pointsDividing (originalRowLayout hA hsize) a =
        pointsDividing (originalRowLayout hA hsize) (pointLength (originalRowLayout hA hsize) x) := by
  sorry

theorem actual_lengths_maximum_eq_lcm {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) [Nonempty I] :
    ∃ x, pointLength (originalRowLayout hA hsize) x =
      (Finset.univ : Finset I).lcm (pointLength (originalRowLayout hA hsize)) := by
  sorry

theorem pointsDividing_gcd {G : SimpleGraph I} (L : Symconf59.CycleLayout G) (a b : ℕ) :
    pointsDividing L (Nat.gcd a b)=pointsDividing L a ∩ pointsDividing L b := by
  sorry

theorem actual_core_join {G : SimpleGraph I} (L : Symconf59.CycleLayout G) (a b d : ℕ)
    (ha : ∃ x, pointLength L x=a) (hb : ∃ y, pointLength L y=b) :
    (pointsDividing L a⊆pointsDividing L d ∧ pointsDividing L b⊆pointsDividing L d)
      ↔ pointsDividing L (Nat.lcm a b)⊆pointsDividing L d := by
  sorry

def parityCum (S : Finset ℕ) (f : ℕ → ZMod 2) (a : ℕ) : ZMod 2 :=
  ∑ b ∈ S, if b∣a then f b else 0

def parityFiber {X : Type*} (T : Finset X) (w : X → ℕ) (b : ℕ) : ZMod 2 :=
  ∑ u ∈ T, if w u=b then 1 else 0

noncomputable def divisorMinima (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun m => ∀ b∈S, b∣m → b=m)

noncomputable def sixCovers (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun c => (6∣c ∧ 6<c) ∧ ∀ b∈S, (6∣b ∧ 6<b) → b∣c → b=c)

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

theorem actual_principal_cumulative_parity {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent] :
    let L := originalRowLayout hA hsize
    ∀ a∈presentPeriods L,
      parityCum (presentPeriods L) (periodMultiplicityParity L) a=
        1+exceptionalSixParity L*(if a=6 then 1 else 0) := by
  sorry

theorem actual_full_parity_inversion {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    [Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent] :
    let L := originalRowLayout hA hsize
    let S := presentPeriods L
    ∀ a∈S, periodMultiplicityParity L a =
      parityFiber ((divisorMinima S).powerset.erase ∅) (fun U => U.lcm id) a+
      exceptionalSixParity L * parityFiber (sixCovers S).powerset (fun U => Nat.lcm 6 (U.lcm id)) a := by
  sorry

end SymconfGeneral

namespace SymconfGeneral
def normTracePair (s : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2,s)
  | n+1 => let p := normTracePair s n; (p.2,s*p.2-p.1)

def traceSumLoop (s : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, _prev, _curr, acc => acc
  | n+1, prev, curr, acc => traceSumLoop s n curr (s*curr-prev) (acc+curr)

def witnessPsi (d : ℕ) (s : ℤ) : ℤ :=
  if d=15 then (normTracePair s 4).1-(normTracePair s 3).1+s-1
  else traceSumLoop s ((d-1)/2) 2 s 1

structure InertWitness where
  k : ℕ
  d : ℕ
  q : ℕ
  e : ℕ
  value : ℤ
  deriving DecidableEq

def inertWitnessValid (w : InertWitness) : Prop :=
  (w.d=15 ∨ w.d.Prime) ∧ 3≤w.d ∧ w.q.Prime ∧ w.d∣w.q+1 ∧
  w.e%2=1 ∧ witnessPsi w.d ((w.k:ℤ)-1)=w.value ∧
  ((w.q:ℤ)^w.e ∣ w.value) ∧ ¬ ((w.q:ℤ)^(w.e+1) ∣ w.value)

def tracePair (m l : ℤ) : ℕ→(ℤ×ℤ)×(ℤ×ℤ)
  | 0 => ((1,0),(0,1))
  | j+1 => let r := tracePair m l j
          (r.2,((l*r.2.1-r.1.1)%m,(l*r.2.2-r.1.2)%m))

def traceCoeff (m l : ℤ) (j : ℕ) : ℤ×ℤ := (tracePair m l j).1

def shortDet (m l : ℤ) (j : ℕ) : ℤ :=
  let r := tracePair m l j
  (r.1.1-1)*(r.2.2-1)-r.1.2*r.2.1

structure TraceWitness where
  w : InertWitness
  N : ℕ
  l : ℤ
  g : ℤ
  deriving DecidableEq

def traceMod (r : TraceWitness) : ℕ := r.w.q^(r.N+1)
def traceAlpha (r : TraceWitness) : ℤ := (r.w.k:ℤ)-1-r.l
def traceT (r : TraceWitness) : ℕ := (r.N-2)/2-r.w.e

def gramUU (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>(traceCoeff (traceMod r) r.l j).1^2)).sum
def gramUV (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>2*(traceCoeff (traceMod r) r.l j).1*(traceCoeff (traceMod r) r.l j).2)).sum
def gramVV (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>(traceCoeff (traceMod r) r.l j).2^2)).sum
def sumCoeffU (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>(traceCoeff (traceMod r) r.l j).1)).sum
def sumCoeffV (r : TraceWitness) : ℤ :=
  ((List.range r.w.d).map (fun j=>(traceCoeff (traceMod r) r.l j).2)).sum

def traceWitnessValid (r : TraceWitness) : Prop :=
  0<r.N ∧ 2*(r.w.e+traceT r)+2≤r.N ∧
  r.w.k*(r.w.k-1)+3 < r.w.q^(traceT r+1) ∧
  ((r.w.q:ℤ)^r.w.e∣traceAlpha r) ∧ ¬((r.w.q:ℤ)^(r.w.e+1)∣traceAlpha r) ∧
  tracePair (traceMod r) r.l r.w.d=((1,0),(0,1)) ∧
  (∀ j∈List.range r.w.d, j≠0 → ¬(r.w.q:ℤ)∣shortDet (traceMod r) r.l j) ∧
  ((4-r.l^2)*r.g)%(traceMod r)=1 ∧
  sumCoeffU r%(traceMod r)=0 ∧ sumCoeffV r%(traceMod r)=0 ∧
  (gramUU r-2*(r.w.d:ℤ)*r.g)%(traceMod r)=0 ∧
  (gramVV r-2*(r.w.d:ℤ)*r.g)%(traceMod r)=0 ∧
  (gramUV r+2*(r.w.d:ℤ)*r.g*r.l)%(traceMod r)=0

instance (r : TraceWitness) : Decidable (traceWitnessValid r) := by
  unfold traceWitnessValid
  infer_instance

def traceWitnesses : List TraceWitness := [
  ⟨⟨15,3,5,1,15⟩,10,48828124,16276042⟩,
  ⟨⟨15,71,283,1,11713461429985431144994492828770312436319⟩,4,1614798036238,562160228860⟩,
  ⟨⟨18,3,2,1,18⟩,20,2097151,699051⟩,
  ⟨⟨18,103,16273,1,503822363369101213798545488184340575448068239488735660342013743⟩,4,377234703545251764864,396437507652022627689⟩,
  ⟨⟨24,3,2,3,24⟩,26,134217727,44739243⟩,
  ⟨⟨24,5,19,1,551⟩,8,146863395813,228777479061⟩,
  ⟨⟨24,37,73,1,3278114197474402229367601⟩,6,2328758758307,1017123856694⟩,
  ⟨⟨34,3,2,1,34⟩,24,33554431,11184811⟩,
  ⟨⟨34,5,19,1,1121⟩,8,175824301965,93910218719⟩,
  ⟨⟨34,15,29,1,1145761⟩,8,3023265366698,87422116501⟩
]


end SymconfGeneral

namespace SymconfGeneral.FiniteTrace
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem actual_trace_norm_even {k : ℕ} {A : IMat I}
    (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (hk : r.w.k=k) (hk0 : (k:ℤ)≠0)
    (hA : Incidence (k:ℤ) A) (hsize : (Fintype.card I : ℤ)=(k:ℤ)*((k:ℤ)-1)+3) :
    let L := originalRowLayout hA hsize
    let : Fintype (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
    (Finset.univ.filter (fun c=>r.w.d∣L.len c)).card%2=0 := by
  sorry

theorem actual_four_case_exclusion {k : ℕ} {A : IMat I}
    (hA : Incidence (k:ℤ) A) (hk : k=15 ∨ k=18 ∨ k=24 ∨ k=34)
    (hsize : (Fintype.card I : ℤ)=(k:ℤ)*((k:ℤ)-1)+3) : False := by
  sorry

end SymconfGeneral.FiniteTrace
