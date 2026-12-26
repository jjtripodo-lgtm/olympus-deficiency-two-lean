module
public import DivisorLattice
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral
open Matrix Equiv Equiv.Perm
open scoped BigOperators Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {F : Type*} [CommRing F]

/-- The forward shift in column convention; no spectral assumptions. -/
def cycleShift (p : Equiv.Perm I) : Matrix I I F := Matrix.of fun i j => if i=p j then 1 else 0

theorem cycleShift_mul (p q : Equiv.Perm I) :
    (cycleShift p : Matrix I I F)*cycleShift q=cycleShift (p*q) := by
  ext i j
  simp [cycleShift,Matrix.mul_apply,mul_ite]
  rfl

theorem cycleShift_one : (cycleShift (1:Equiv.Perm I) : Matrix I I F)=1 := by
  ext i j
  simp [cycleShift,Matrix.one_apply]
  rfl

/-- If a permutation can either fix a site or move along a single full
cycle, the only two permutations are the identity and the whole cycle. -/
theorem cycle_two_patterns (p q : Equiv.Perm I)
    (hfixed : ∀ i, p i≠i)
    (htrans : ∀ i j, ∃ n : ℕ, (p^n) i=j)
    (hq : ∀ i, q i=i ∨ q i=p i) : q=1 ∨ q=p := by
  by_cases h : ∃ i, q i=p i
  · right
    obtain ⟨i,hi⟩ := h
    have hstep (x : I) (hx : q x=p x) : q (p x)=p (p x) := by
      rcases hq (p x) with h|h
      · have he : q x=q (p x) := hx.trans h.symm
        exact False.elim (hfixed x (q.injective he).symm)
      · exact h
    have hn (n : ℕ) : q ((p^n) i)=p ((p^n) i) := by
      induction n with
      | zero => exact hi
      | succ n ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact hstep _ ih
    ext j
    obtain ⟨n,hnj⟩ := htrans i j
    rw [←hnj]
    exact hn n
  · left
    ext i
    rcases hq i with h0|h0
    · exact h0
    · exact False.elim (h ⟨i,h0⟩)

/-- Characteristic determinant of a single full cycle: exact over any
commutative ring. Only two terms of the Leibniz sum survive. -/
theorem cycle_char_det [Nonempty I] (p : Equiv.Perm I) (x : F)
    (hfixed : ∀ i, p i≠i)
    (htrans : ∀ i j, ∃ n : ℕ, (p^n) i=j) :
    (x • (1 : Matrix I I F)-cycleShift p).det=x^(Fintype.card I)-1 := by
  classical
  let M := x • (1 : Matrix I I F)-cycleShift p
  let term (q : Equiv.Perm I) : F := ((Equiv.Perm.sign q:ℤ):F)*∏ i, M (q i) i
  have hpn : p≠1 := by
    intro he
    let i : I := Classical.choice inferInstance
    exact hfixed i (by rw [he]; rfl)
  have hs : p.IsCycle := by
    let i : I := Classical.choice inferInstance
    refine ⟨i,hfixed i,fun {j} _ => ?_⟩
    obtain ⟨n,hn⟩ := htrans i j
    exact ⟨n,by simpa only [zpow_natCast] using hn⟩
  have hsup : p.support=Finset.univ := by
    ext i
    simp [Equiv.Perm.mem_support,hfixed]
  have hzero (q : Equiv.Perm I) (hq : q∉({1,p}:Finset (Equiv.Perm I))) : term q=0 := by
    have hbad : ∃ i, q i≠i ∧ q i≠p i := by
      by_contra h
      push Not at h
      have he := cycle_two_patterns p q hfixed htrans (fun i => by by_cases he : q i=i; exact Or.inl he; exact Or.inr (h i he))
      exact hq (by simpa using he)
    obtain ⟨i,hi0,hi1⟩ := hbad
    have he : M (q i) i=0 := by simp [M,cycleShift,hi0,hi1]
    unfold term
    have hz : (∏ j : I, M (q j) j)=0 := Finset.prod_eq_zero (f:=fun j : I => M (q j) j) (Finset.mem_univ i) he
    rw [hz,mul_zero]
  have h1 : term 1=x^Fintype.card I := by
    simp [term,M,cycleShift,Matrix.one_apply,fun i => (hfixed i).symm]
  have hp : term p= -1 := by
    have hh (i : I) : M (p i) i=-1 := by simp [M,cycleShift,hfixed i]
    unfold term
    simp_rw [hh]
    rw [Finset.prod_const,Finset.card_univ,hs.sign,hsup,Finset.card_univ]
    push_cast
    rw [neg_mul,← mul_pow]
    simp
  change M.det=_
  rw [Matrix.det_apply']
  change (∑ q,term q)=_
  rw [←Finset.sum_subset (Finset.subset_univ ({1,p}:Finset (Equiv.Perm I))) (fun q _ hq => hzero q hq)]
  rw [Finset.sum_insert (by simpa using hpn.symm),Finset.sum_singleton,h1,hp]
  ring

end SymconfGeneral
#print axioms SymconfGeneral.cycle_char_det

namespace SymconfGeneral
open Matrix Equiv Equiv.Perm
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Actual cycle adjacency determinant via two full-cycle characteristic
determinants (no eigenvalue or floating point calculation). -/
theorem cycle_adj_det [Nonempty I] (p : Equiv.Perm I) (x : ℝ) (hx : x≠0)
    (hfixed : ∀ i, p i≠i)
    (htrans : ∀ i j, ∃ n : ℕ, (p^n) i=j) :
    ((x+x⁻¹) • (1 : Matrix I I ℝ)-cycleShift p-cycleShift p⁻¹).det =
      (x⁻¹)^Fintype.card I*(x^Fintype.card I-1)^2 := by
  have hfi (i : I) : p⁻¹ i≠i := fun he => hfixed i (by
    have h := congrArg p he
    rw [show p (p⁻¹ i)=i from p.apply_symm_apply i] at h
    exact h.symm)
  have hti (i j : I) : ∃ n : ℕ, (p⁻¹^n) i=j := by
    obtain ⟨n,hn⟩ := htrans j i
    refine ⟨n,?_⟩
    rw [inv_pow,←hn]
    exact (p^n).symm_apply_apply j
  have hf : (x+x⁻¹) • (1 : Matrix I I ℝ)-cycleShift p-cycleShift p⁻¹ =
      (x • (1 : Matrix I I ℝ)-cycleShift p)*(1-x⁻¹ • cycleShift p⁻¹) := by
    rw [sub_mul,mul_sub,mul_sub,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ hx,one_smul,
      Matrix.mul_smul,cycleShift_mul,mul_inv_cancel,cycleShift_one,add_smul]
    abel
  have hf2 : (1 : Matrix I I ℝ)-x⁻¹ • cycleShift p⁻¹ =
      x⁻¹ • (x • (1 : Matrix I I ℝ)-cycleShift p⁻¹) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hx,one_smul]
  rw [hf,Matrix.det_mul,hf2,Matrix.det_smul,cycle_char_det p x hfixed htrans,
    cycle_char_det p⁻¹ x hfi hti]
  ring

/-- Integer Chebyshev-type recurrence (only its exact three-term relation
is used). -/
def cycleU (s : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => s*cycleU s (n+1)-cycleU s n

theorem cycleU_real (s : ℤ) (x : ℝ) (hx : x≠0) (hs : (s:ℝ)=x+x⁻¹) (n : ℕ) :
    x^n-(x⁻¹)^n=(x-x⁻¹)*(cycleU s n:ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cycleU]
  | one => simp [cycleU]
  | more n h0 h1 =>
    have hcross : x*x⁻¹=1 := mul_inv_cancel₀ hx
    have hcross' : x⁻¹*x=1 := inv_mul_cancel₀ hx
    rw [cycleU,Int.cast_sub,Int.cast_mul,hs]
    rw [show (x-x⁻¹)*((x+x⁻¹)*(cycleU s (n+1):ℝ)-(cycleU s n:ℝ)) =
       (x+x⁻¹)*((x-x⁻¹)*(cycleU s (n+1):ℝ))-(x-x⁻¹)*(cycleU s n:ℝ) by ring,←h1,←h0]
    rw [pow_succ x (n+1),pow_succ (x⁻¹) (n+1),pow_succ x n,pow_succ (x⁻¹) n]
    calc
      x^n*x*x-(x⁻¹)^n*x⁻¹*x⁻¹ =
          (x+x⁻¹)*(x^n*x-(x⁻¹)^n*x⁻¹)-(x^n-(x⁻¹)^n) := by
            linear_combination -(x^n)*hcross + (x⁻¹)^n*hcross'

/-- Exact positive real parametrization of s=x+1/x for any integer s≥3. -/
theorem cycle_param (s : ℤ) (hs : 3≤s) :
    ∃ x : ℝ, 1<x ∧ (s:ℝ)=x+x⁻¹ := by
  let t : ℝ := s
  have ht : 3≤t := by change (3:ℝ)≤(s:ℝ); exact_mod_cast hs
  have hd : 0≤t^2-4 := by nlinarith
  let v := Real.sqrt (t^2-4)
  have hv : 0≤v := Real.sqrt_nonneg _
  have hv2 : v^2=t^2-4 := Real.sq_sqrt hd
  let x := (t+v)/2
  have hx : 1<x := by dsimp [x]; linarith
  have hquad : x^2-t*x+1=0 := by dsimp [x]; nlinarith
  refine ⟨x,hx,?_⟩
  change t=x+x⁻¹
  apply (mul_right_cancel₀ (by linarith : x≠0))
  rw [add_mul,inv_mul_cancel₀ (by linarith : x≠0)]
  nlinarith

/-- Even cycle square-class formula. -/
theorem cycle_square_even (s : ℤ) (x : ℝ) (hx : x≠0)
    (hs : (s:ℝ)=x+x⁻¹) (n : ℕ) :
    (x⁻¹)^(2*n)*(x^(2*n)-1)^2 =
      ((s:ℝ)-2)*((s:ℝ)+2)*(cycleU s n:ℝ)^2 := by
  have h := cycleU_real s x hx hs n
  have hmul : x^n*(x⁻¹)^n=1 := by rw [←mul_pow,mul_inv_cancel₀ hx,one_pow]
  have he : (x⁻¹)^n*(x^(2*n)-1)=x^n-(x⁻¹)^n := by
    rw [Nat.mul_comm 2 n,pow_mul,pow_two]
    linear_combination (x^n)*hmul
  rw [show (x⁻¹)^(2*n)* (x^(2*n)-1)^2=((x⁻¹)^n*(x^(2*n)-1))^2 by
    rw [Nat.mul_comm 2 n,pow_mul,mul_pow]]
  rw [he,h,hs]
  have hxi := mul_inv_cancel₀ hx
  linear_combination -4*(cycleU s n:ℝ)^2*hxi

end SymconfGeneral
#print axioms SymconfGeneral.cycle_adj_det
#print axioms SymconfGeneral.cycle_param
#print axioms SymconfGeneral.cycleU_real

namespace SymconfGeneral
open Matrix Equiv Equiv.Perm
open scoped BigOperators Matrix
open Fin.NatCast

theorem cycle_square_odd (s : ℤ) (x : ℝ) (hx : 1<x)
    (hs : (s:ℝ)=x+x⁻¹) (n : ℕ) :
    (x⁻¹)^(2*n+1)*(x^(2*n+1)-1)^2 =
      ((s:ℝ)-2)*((cycleU s (n+1)+cycleU s n:ℤ):ℝ)^2 := by
  let P : ℝ := (cycleU s (n+1)+cycleU s n:ℤ)
  have hx0 : x≠0 := by linarith
  have hxi := mul_inv_cancel₀ hx0
  have hmul : x^n*(x⁻¹)^n=1 := by rw [←mul_pow,mul_inv_cancel₀ hx0,one_pow]
  have h0 := cycleU_real s x hx0 hs n
  have h1 := cycleU_real s x hx0 hs (n+1)
  have hp : (x-x⁻¹)*P=x^n*x-(x⁻¹)^n*x⁻¹+x^n-(x⁻¹)^n := by
    dsimp [P]
    rw [Int.cast_add]
    rw [pow_succ x n,pow_succ (x⁻¹) n] at h1
    linear_combination -h0-h1
  have hc : (x+1)*((x-1)*P-(x*x^n-(x⁻¹)^n))=0 := by
    linear_combination x*hp+(P-(x⁻¹)^n)*hxi
  have hcancel : (x-1)*P=x*x^n-(x⁻¹)^n := by
    have h := (mul_eq_zero.mp hc).resolve_left (by linarith : x+1≠0)
    exact sub_eq_zero.mp h
  have he : (x⁻¹)^n*(x^(2*n+1)-1)=x*x^n-(x⁻¹)^n := by
    rw [pow_succ,Nat.mul_comm 2 n,pow_mul,pow_two]
    linear_combination (x^n*x)*hmul
  calc
    (x⁻¹)^(2*n+1)*(x^(2*n+1)-1)^2 =
        x⁻¹*((x⁻¹)^n*(x^(2*n+1)-1))^2 := by
      rw [pow_succ,Nat.mul_comm 2 n,pow_mul,mul_pow]
      ring
    _ = x⁻¹*((x-1)*P)^2 := by rw [he,←hcancel]
    _ = ((s:ℝ)-2)*P^2 := by
      rw [hs]
      linear_combination (x-2)*P^2*hxi

/-- The literal finite cycle permutation. -/
def finCycle (n : ℕ) (hn : 3≤n) : Equiv.Perm (Fin n) :=
  letI : NeZero n := ⟨by omega⟩
  Equiv.addRight 1

theorem finCycle_apply (n : ℕ) (hn : 3≤n) (i : Fin n) :
    finCycle n hn i=Symconf59.cnext i := rfl

theorem finCycle_inv (n : ℕ) (hn : 3≤n) (i : Fin n) :
    (finCycle n hn)⁻¹ i=Symconf59.cprev i := by
  let p := finCycle n hn
  apply p.injective
  rw [show p (p⁻¹ i)=i from p.apply_symm_apply _]
  exact (Symconf59.cnext_prev i).symm

theorem finCycle_fixed (n : ℕ) (hn : 3≤n) (i : Fin n) :
    finCycle n hn i≠i := by
  let : NeZero n := ⟨by omega⟩
  intro h
  change i+1=i at h
  have h0 : (1:Fin n)=0 := add_eq_left.mp h
  have h1 := congrArg Fin.val h0
  change 1%n=0 at h1
  rw [Nat.mod_eq_of_lt (by omega : 1<n)] at h1
  omega

theorem finCycle_trans (n : ℕ) (hn : 3≤n) (i j : Fin n) :
    ∃ m : ℕ, ((finCycle n hn)^m) i=j := by
  let : NeZero n := ⟨by omega⟩
  have hpow (m : ℕ) : ((finCycle n hn)^m) i=i+(m:Fin n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih,Nat.cast_succ,←add_assoc]
      rfl
  refine ⟨(j-i).val,?_⟩
  rw [hpow]
  have he : ((j-i).val:Fin n)=j-i := by
    apply Fin.ext
    simp
  rw [he,add_comm,sub_add_cancel]

/-- Integer local cycle block and its exact determinant square class. -/
def cycleBlock (s : ℤ) (n : ℕ) (hn : 3≤n) : Matrix (Fin n) (Fin n) ℤ :=
  s • (1:Matrix (Fin n) (Fin n) ℤ)-cycleShift (finCycle n hn)-cycleShift (finCycle n hn)⁻¹

def cycleSquareFactor (s : ℤ) (n : ℕ) : ℤ :=
  if Even n then cycleU s (n/2) else cycleU s (n/2+1)+cycleU s (n/2)

theorem actual_cycle_block_det (s : ℤ) (hs : 3≤s) (n : ℕ) (hn : 3≤n) :
    (cycleBlock s n hn).det =
      (s-2)*(if Even n then s+2 else 1)*(cycleSquareFactor s n)^2 := by
  classical
  obtain ⟨x,hx,hparam⟩ := cycle_param s hs
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hdet := cycle_adj_det (finCycle n hn) x (by linarith : x≠0)
    (finCycle_fixed n hn) (finCycle_trans n hn)
  rw [Fintype.card_fin] at hdet
  have hmap : (cycleBlock s n hn).map (Int.castRingHom ℝ) =
      (x+x⁻¹) • (1:Matrix (Fin n) (Fin n) ℝ) - cycleShift (finCycle n hn)-cycleShift (finCycle n hn)⁻¹ := by
    rw [←hparam]
    ext i j
    by_cases h : i=j <;> simp [cycleBlock,cycleShift,Matrix.intCast_apply,h]
  have hreal : ((cycleBlock s n hn).det:ℝ)=
      (x⁻¹)^n*(x^n-1)^2 := by
    rw [Int.cast_det]
    change ((cycleBlock s n hn).map (Int.castRingHom ℝ)).det=_
    rw [hmap]
    exact hdet
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨u,hu⟩ := he
    have hu' : n=2*u := by omega
    have hd : n/2=u := by omega
    have hsq := cycle_square_even s x (by linarith : x≠0) hparam u
    rw [←hu'] at hsq
    have he : Even n := ⟨u,hu⟩
    simp only [cycleSquareFactor,he,ite_true,hd]
    exact_mod_cast hreal.trans hsq
  · obtain ⟨u,hu⟩ := ho
    have hd : n/2=u := by omega
    have hne : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨u,hu⟩
    have hsq := cycle_square_odd s x hx hparam u
    rw [←hu] at hsq
    simp only [cycleSquareFactor,hne,ite_false,hd,mul_one]
    exact_mod_cast hreal.trans hsq

end SymconfGeneral
#print axioms SymconfGeneral.cycle_square_odd
#print axioms SymconfGeneral.actual_cycle_block_det

namespace SymconfGeneral
open Matrix Equiv Equiv.Perm SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem cycleShift_sum_row (p : Equiv.Perm I) (i j : I) :
    (cycleShift p+cycleShift p⁻¹ : IMat I) i j =
      (if j=p i then 1 else 0)+(if j=p⁻¹ i then 1 else 0) := by
  have h1 : i=p j ↔ j=p⁻¹ i := by
    constructor
    · intro h; rw [h]; exact (p.symm_apply_apply j).symm
    · intro h; rw [h]; exact (p.apply_symm_apply i).symm
  have h2 : i=p⁻¹ j ↔ j=p i := by
    constructor
    · intro h; rw [h]; exact (p.apply_symm_apply j).symm
    · intro h; rw [h]; exact (p.symm_apply_apply i).symm
  simp only [Matrix.add_apply,cycleShift,Matrix.of_apply,h1,h2]
  ac_rfl

/-- Exact literal leave-block determinant product, with varying cycle
sizes via the actual coordinate chart. -/
theorem actual_leave_det_product (M : IMat I) (hd : ∀i,M i i=0)
    (hs : Mᵀ=M) (hb : ∀i j,M i j=0 ∨ M i j=1)
    (L : Symconf59.CycleLayout (leaveGraph M hd hs))
    [Fintype (leaveGraph M hd hs).ConnectedComponent]
    (s : ℤ) :
    (s • (1:IMat I)-M).det =
      ∏ c : (leaveGraph M hd hs).ConnectedComponent, (cycleBlock s (L.len c) (L.minLen c)).det := by
  classical
  let G := leaveGraph M hd hs
  let C := G.ConnectedComponent
  let E := Fintype.equivFin C
  let : LinearOrder C := LinearOrder.lift' E E.injective
  let Z := (s • (1:IMat I)-M).submatrix L.allSites L.allSites
  let b : (Σ c : C, Fin (L.len c)) → C := Sigma.fst
  have hm := leave_matrix_from_rotation M hd hs hb L
  have hZ : Z.BlockTriangular b := by
    intro i j h
    obtain ⟨c,i⟩ := i
    obtain ⟨d,j⟩ := j
    have hcd : c≠d := fun he => (ne_of_lt h) he.symm
    change (s • (1:IMat I)-M) (L.allSites ⟨c,i⟩) (L.allSites ⟨d,j⟩)=0
    have hne : L.allSites ⟨c,i⟩≠L.allSites ⟨d,j⟩ :=
      fun e => hcd (Sigma.mk.inj_iff.mp (L.allSites.injective e)).1
    have h1 : L.allSites ⟨d,j⟩≠L.rotation (L.allSites ⟨c,i⟩) := by
      rw [L.rotation_forward]
      exact fun e => hcd (Sigma.mk.inj_iff.mp (L.allSites.injective e)).1.symm
    have h2 : L.allSites ⟨d,j⟩≠L.rotation⁻¹ (L.allSites ⟨c,i⟩) := by
      rw [L.rotation_backward]
      exact fun e => hcd (Sigma.mk.inj_iff.mp (L.allSites.injective e)).1.symm
    have hme := congrArg (fun B : IMat I => B (L.allSites ⟨c,i⟩) (L.allSites ⟨d,j⟩)) hm
    simp only [Matrix.sub_apply]
    rw [hme]
    simp [symmetricStep,permMat,hne,h1]
    exact h2
  rw [← Matrix.det_submatrix_equiv_self L.allSites (s • (1:IMat I)-M)]
  change Z.det=_
  rw [hZ.det_fintype]
  apply Finset.prod_congr rfl
  intro c _
  let e := Equiv.sigmaSubtype (β:=fun c : C => Fin (L.len c)) c
  rw [← Matrix.det_submatrix_equiv_self e.symm (Z.toSquareBlock b c)]
  congr 1
  ext i j
  change (s • (1:IMat I)-M) (L.allSites ⟨c,i⟩) (L.allSites ⟨c,j⟩)=
    cycleBlock s (L.len c) (L.minLen c) i j
  have hme := congrArg (fun B : IMat I => B (L.allSites ⟨c,i⟩) (L.allSites ⟨c,j⟩)) hm
  simp only [Matrix.sub_apply] at ⊢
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

end SymconfGeneral
#print axioms SymconfGeneral.actual_leave_det_product

namespace SymconfGeneral
open Matrix
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- Rank-one determinant of hI+J, over rationals, in a form convenient
for cancellation without any invertibility assumption on H. -/
theorem det_scalar_ones (h : ℚ) (hh : h≠0) :
    (h • (1:Matrix I I ℚ)+Matrix.of (fun _ _ => (1:ℚ))).det =
      h^Fintype.card I*(1+(Fintype.card I:ℚ)/h) := by
  classical
  let u : I → ℚ := fun _ => h⁻¹
  let v : I → ℚ := fun _ => 1
  have he : h • (1:Matrix I I ℚ)+Matrix.of (fun _ _ => (1:ℚ)) =
      h • (1+Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    simp [Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.one_apply,u,v,
      mul_add,mul_inv_cancel₀ hh]
  rw [he,Matrix.det_smul,Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp [dotProduct,u,v,div_eq_mul_inv]

/-- Actual integer determinant correction h det(A)^2=k² det(H),
proved from literal incidence and rank-one determinant. -/
theorem actual_gram_det_correction {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (hk : 4≤k) :
    (k-3)*A.det^2 = k^2*((k-1) • (1:IMat I)-rowLeave k A).det := by
  classical
  let H : IMat I := (k-1) • (1:IMat I)-rowLeave k A
  let h : ℤ := k-3
  have hh : h≠0 := by dsimp [h]; omega
  have hHJ : H*onesMat=h • onesMat := by
    ext i j
    simp only [Matrix.mul_apply,onesMat,Matrix.of_apply,mul_one,H,Matrix.sub_apply,
      Matrix.smul_apply,Finset.sum_sub_distrib,← Finset.smul_sum]
    rw [rowLeave_sum hA hsize]
    simp [h,Matrix.one_apply]
    ring
  have hgram : A*Aᵀ=H+onesMat := by
    rw [row_gram_eq]
    unfold H
    abel
  have he : h • (A*Aᵀ)= H*(h • (1:IMat I)+onesMat) := by
    rw [hgram,smul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,hHJ]
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_smul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_mul] at hdet
  have hmap : ((h • (1:IMat I)+onesMat).map (fun z : ℤ => (z:ℚ))) =
      (h:ℚ) • (1:Matrix I I ℚ)+Matrix.of (fun _ _ => (1:ℚ)) := by
    ext i j
    by_cases he : i=j <;> simp [onesMat,Matrix.intCast_apply,he]
  have hdetQ : (h:ℚ)^Fintype.card I*((A.det:ℚ)*(A.det:ℚ)) =
      (H.det:ℚ)*((h • (1:IMat I)+onesMat).det:ℚ) := by exact_mod_cast hdet
  have hdetRnk : ((h • (1:IMat I)+onesMat).det:ℚ) =
      (h:ℚ)^Fintype.card I*(1+(Fintype.card I:ℚ)/(h:ℚ)) := by
    rw [Int.cast_det,hmap,det_scalar_ones _ (by exact_mod_cast hh)]
  rw [hdetRnk] at hdetQ
  have hc : (h:ℚ)^Fintype.card I≠0 := pow_ne_zero _ (by exact_mod_cast hh)
  have hcan : (A.det:ℚ)*(A.det:ℚ)=(H.det:ℚ)*(1+(Fintype.card I:ℚ)/(h:ℚ)) :=
    mul_left_cancel₀ hc (by simpa only [mul_left_comm] using hdetQ)
  have hsizeQ : (Fintype.card I:ℚ)=(k:ℚ)*((k:ℚ)-1)+3 := by exact_mod_cast hsize
  have hcan' : (h:ℚ)*(A.det:ℚ)^2=(k:ℚ)^2*(H.det:ℚ) := by
    field_simp at hcan
    rw [hsizeQ] at hcan
    have hhQ : (h:ℚ)=(k:ℚ)-3 := by simp [h]
    rw [hhQ] at hcan ⊢
    linear_combination hcan
  exact_mod_cast hcan'

/-- A square must have a square root in the integers; the consecutive
squares around (k-3)(k+1) exclude it for k≥4. -/
theorem parity_nonsquare (k : ℤ) (hk : 4≤k) :
    ¬ IsSquare ((k-3)*(k+1)) := by
  intro ⟨z,hz⟩
  let y := |z|
  have hy : 0≤y := abs_nonneg _
  have hy2 : y*y=(k-3)*(k+1) := by
    rw [show y*y=z*z by dsimp [y]; rw [←abs_mul,abs_mul_self]]
    exact hz.symm
  by_cases h : y≥k-1
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤y+(k-1) by omega)]
  · have hle : y≤k-2 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0≤y+(k-2) by omega)]

/-- Arithmetic step from the actual determinant identities. Odd e and
odd total order force even c, contradicting the nonsquare. -/
theorem parity_from_det_squareclass (k a z : ℤ) (c e : ℕ)
    (hk : 4≤k) (hz : z≠0) (hce : e≤c)
    (hcount : (c:ZMod 2)=(e:ZMod 2)+1)
    (heq : (k-3)*a^2=k^2*(k-3)^c*(k+1)^e*z^2) :
    Even e := by
  by_contra h
  have ho := Nat.not_even_iff_odd.mp h
  obtain ⟨v,hv⟩ := ho
  have hE : (e:ZMod 2)=1 := by
    rw [hv,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    change (2:ZMod 2)*(v:ZMod 2)+1=1
    rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  have hC : (c:ZMod 2)=0 := by rw [hcount,hE]; decide
  have hEven : Even c := by
    by_contra hc
    obtain ⟨u,hu⟩ := Nat.not_even_iff_odd.mp hc
    rw [hu] at hC
    push_cast at hC
    have hbad : (2:ZMod 2)=0 := by decide
    rw [hbad,zero_mul,zero_add] at hC
    exact (by decide : (1:ZMod 2)≠0) hC
  obtain ⟨u,hu⟩ := hEven
  have hup : u≠0 := by omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero hup
  have hc : c=2*w+2 := by omega
  let B := k*(k-3)^w*(k+1)^v*z
  have hB : B≠0 := by
    unfold B
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (pow_ne_zero _ (by omega))) (pow_ne_zero _ (by omega))) hz
  have hfact : k^2*(k-3)^c*(k+1)^e*z^2 =
      (k-3)*(B^2*((k-3)*(k+1))) := by
    rw [hc,hv,pow_add (k-3),pow_add (k+1),Nat.mul_comm 2 w,Nat.mul_comm 2 v,pow_mul,pow_mul]
    unfold B
    ring
  rw [hfact] at heq
  have heq' : a^2=B^2*((k-3)*(k+1)) := mul_left_cancel₀ (by omega : k-3≠0) heq
  have hsqQ : IsSquare (((k-3)*(k+1):ℤ):ℚ) := by
    refine ⟨(a:ℚ)/(B:ℚ),?_⟩
    have hQ : (a:ℚ)^2=(B:ℚ)^2*(((k:ℚ)-3)*((k:ℚ)+1)) := by
      exact_mod_cast heq'
    have hBQ : (B:ℚ)≠0 := by exact_mod_cast hB
    field_simp [hBQ]
    push_cast
    nlinarith only [hQ]
  exact parity_nonsquare k hk (Rat.isSquare_intCast_iff.mp hsqQ)

end SymconfGeneral
#print axioms SymconfGeneral.det_scalar_ones
#print axioms SymconfGeneral.actual_gram_det_correction
#print axioms SymconfGeneral.parity_from_det_squareclass

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- Integer recurrence is strictly increasing and nonnegative for s≥3. -/
theorem cycleU_growth (s : ℤ) (hs : 3≤s) (n : ℕ) :
    0≤cycleU s n ∧ cycleU s n+1≤cycleU s (n+1) := by
  induction n with
  | zero => simp [cycleU]
  | succ n ih =>
    have h0 : 0≤cycleU s (n+1) := by omega
    refine ⟨h0,?_⟩
    rw [show n.succ+1=n+2 by omega,cycleU]
    nlinarith [mul_nonneg (show 0≤s-3 by omega) h0]

theorem cycleU_pos (s : ℤ) (hs : 3≤s) (n : ℕ) (hn : 0<n) : 0<cycleU s n := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [hu]
  change 0<cycleU s (u+1)
  have h := cycleU_growth s hs u
  omega

theorem cycleSquareFactor_pos (s : ℤ) (hs : 3≤s) (n : ℕ) (hn : 3≤n) :
    0<cycleSquareFactor s n := by
  unfold cycleSquareFactor
  have h1 := cycleU_pos s hs (n/2) (by omega)
  have h2 := cycleU_pos s hs (n/2+1) (by omega)
  split_ifs <;> omega

/-- Cast of a natural number plus its evenness indicator equals one mod2. -/
theorem nat_cast_plus_even_indicator (n : ℕ) :
    (n:ZMod 2)+(if Even n then 1 else 0)=1 := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨u,hu⟩ := he
    rw [ite_eq_left (show Even n from ⟨u,hu⟩),hu,Nat.cast_add]
    have h : (u:ZMod 2)+(u:ZMod 2)=0 := by
      rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
    rw [h,zero_add]
  · obtain ⟨u,hu⟩ := ho
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨u,hu⟩),hu,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    change (2:ZMod 2)*(u:ZMod 2)+1+0=1
    rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add,add_zero]

/-- The entire physical determinant parity lemma on the actual leave of an
arbitrary deficiency-two symmetric configuration of degree k≥4. -/
theorem actual_leave_determinant_parity {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (hk : 4≤k) :
    let L := originalRowLayout hA hsize
    let C := (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent
    letI : Fintype C := Fintype.ofFinite _
    Even ((Finset.univ.filter (fun c : C => Even (L.len c))).card) ∧
      Odd (Fintype.card C) := by
  classical
  let L := originalRowLayout hA hsize
  let C := (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent
  let : Fintype C := Fintype.ofFinite _
  let c := Fintype.card C
  let e := (Finset.univ.filter (fun b : C => Even (L.len b))).card
  let H : IMat I := (k-1) • (1:IMat I)-rowLeave k A
  let z := ∏ b : C, cycleSquareFactor (k-1) (L.len b)
  have hz : z≠0 := Finset.prod_ne_zero_iff.mpr (fun b _ =>
    ne_of_gt (cycleSquareFactor_pos _ (by omega) _ (L.minLen b)))
  have hprod : H.det=(k-3)^c*(k+1)^e*z^2 := by
    change ((k-1) • (1:IMat I)-rowLeave k A).det=_
    rw [actual_leave_det_product (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)
      (rowLeave_binary hA) L (k-1)]
    simp_rw [actual_cycle_block_det (k-1) (by omega) _,show k-1-2=k-3 by ring,
      show k-1+2=k+1 by ring]
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      ←Finset.prod_filter,Finset.prod_const,Finset.prod_pow]
  have heq := actual_gram_det_correction hA hsize hk
  change (k-3)*A.det^2=k^2*H.det at heq
  rw [hprod] at heq
  have heq' : (k-3)*A.det^2=k^2*(k-3)^c*(k+1)^e*z^2 := by linear_combination heq
  have hv : (Fintype.card I:ZMod 2)=1 := by
    have h := congrArg (fun j : ℤ => (j:ZMod 2)) hsize
    push_cast at h
    have hzero : (k:ZMod 2)*((k:ZMod 2)-1)=0 := by
      have h : ∀ x : ZMod 2, x*(x-1)=0 := by decide
      exact h _
    rw [hzero,zero_add,show (3:ZMod 2)=1 by decide] at h
    exact h
  have hlen : (∑ b : C, (L.len b:ZMod 2))=1 := by
    rw [←Nat.cast_sum,L.total_length,hv]
  have heven : (∑ b : C, (if Even (L.len b) then 1 else 0 : ZMod 2))=(e:ZMod 2) := by
    rw [←Finset.sum_filter]
    simp [e]
  have hcount : (c:ZMod 2)=(e:ZMod 2)+1 := by
    calc
      (c:ZMod 2) = ∑ _b : C, (1:ZMod 2) := by simp [c]
      _ = ∑ b : C, ((L.len b:ZMod 2)+(if Even (L.len b) then 1 else 0)) :=
        Finset.sum_congr rfl (fun b _ => (nat_cast_plus_even_indicator (L.len b)).symm)
      _ = (e:ZMod 2)+1 := by rw [Finset.sum_add_distrib,hlen,heven,add_comm]
  have hce : e≤c := Finset.card_filter_le _ _
  have he : Even e := parity_from_det_squareclass k A.det z c e hk hz hce hcount heq'
  have hodd : Odd c := by
    apply Nat.not_even_iff_odd.mp
    intro hc
    have h1 := nat_cast_plus_even_indicator e
    have h2 := nat_cast_plus_even_indicator c
    rw [ite_eq_left he] at h1
    rw [ite_eq_left hc] at h2
    rw [hcount,h1] at h2
    exact (by decide : (0:ZMod 2)≠1) h2
  exact ⟨he,hodd⟩

end SymconfGeneral
#print axioms SymconfGeneral.cycleSquareFactor_pos
#print axioms SymconfGeneral.actual_leave_determinant_parity
