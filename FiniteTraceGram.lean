module
public import FiniteTracePeriodic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
set_option maxHeartbeats 0
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators

def traceSeq (r : TraceWitness) (x : ZMod (traceMod r)×ZMod (traceMod r)) (j : ℕ) : ZMod (traceMod r) :=
  (((advance (r.l:ZMod (traceMod r)))^j) x).1

theorem traceSeq_formula (r : TraceWitness) (x : ZMod (traceMod r)×ZMod (traceMod r)) (j : ℕ) :
    traceSeq r x j=((traceCoeff (traceMod r) r.l j).1:ZMod (traceMod r))*x.1+
      ((traceCoeff (traceMod r) r.l j).2:ZMod (traceMod r))*x.2 := by
  unfold traceSeq traceCoeff
  rw [advance_coeffs]

theorem traceSeq_period (r : TraceWitness) (hv : traceWitnessValid r)
    (x : ZMod (traceMod r)×ZMod (traceMod r)) (j : ℕ) :
    traceSeq r x (j+r.w.d)=traceSeq r x j := by
  unfold traceSeq
  rw [pow_add,advance_period r hv,mul_one]

theorem range_map_sum {R : Type*} [AddCommMonoid R] (f : ℕ→R) (m : ℕ) :
    ((List.range m).map f).sum=∑ i∈Finset.range m,f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]; simp

theorem zmod_intCast_sum {m : ℕ} {J : Type*} (s : Finset J) (f : J→ℤ) :
    ((∑ j∈s,f j:ℤ):ZMod m)=∑ j∈s,(f j:ZMod m) :=
  map_sum (Int.castRingHom (ZMod m)) f s

theorem cast_mod_eq_zero {m : ℕ} (a : ℤ) (h : a%m=0) : (a:ZMod m)=0 := by
  rw [←ZMod.intCast_mod a m,h,Int.cast_zero]

theorem trace_period_sum (r : TraceWitness) (hv : traceWitnessValid r)
    (x : ZMod (traceMod r)×ZMod (traceMod r)) :
    ∑ j∈Finset.range r.w.d,traceSeq r x j=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,hU,hV,_,_,_⟩ := hv
  have hU' : (∑ j∈Finset.range r.w.d,((traceCoeff (traceMod r) r.l j).1:ZMod (traceMod r)))=0 := by
    have h := cast_mod_eq_zero (sumCoeffU r) hU
    unfold sumCoeffU at h
    rw [range_map_sum,zmod_intCast_sum] at h
    exact h
  have hV' : (∑ j∈Finset.range r.w.d,((traceCoeff (traceMod r) r.l j).2:ZMod (traceMod r)))=0 := by
    have h := cast_mod_eq_zero (sumCoeffV r) hV
    unfold sumCoeffV at h
    rw [range_map_sum,zmod_intCast_sum] at h
    exact h
  simp_rw [traceSeq_formula]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,hU',hV']
  ring

def normQuad {R : Type*} [CommRing R] (l : R) (x : R×R) : R :=
  x.1^2-l*x.1*x.2+x.2^2

/-- The exact two-coordinate norm-weight Gram in one certified period. -/
theorem trace_period_gram (r : TraceWitness) (hv : traceWitnessValid r)
    (x : ZMod (traceMod r)×ZMod (traceMod r)) :
    ∑ j∈Finset.range r.w.d,(traceSeq r x j)^2=
      2*(r.w.d:ZMod (traceMod r))*(r.g:ZMod (traceMod r))*normQuad (r.l:ZMod (traceMod r)) x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hUU,hVV,hUV⟩ := hv
  let R := ZMod (traceMod r)
  let u (j : ℕ) : R := (traceCoeff (traceMod r) r.l j).1
  let v (j : ℕ) : R := (traceCoeff (traceMod r) r.l j).2
  have hUU' : (∑ j∈Finset.range r.w.d,u j^2)=2*(r.w.d:R)*(r.g:R) := by
    have h := cast_mod_eq_zero (gramUU r-2*(r.w.d:ℤ)*r.g) hUU
    unfold gramUU at h
    rw [range_map_sum] at h
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,zmod_intCast_sum,Int.cast_pow] at h
    exact sub_eq_zero.mp h
  have hVV' : (∑ j∈Finset.range r.w.d,v j^2)=2*(r.w.d:R)*(r.g:R) := by
    have h := cast_mod_eq_zero (gramVV r-2*(r.w.d:ℤ)*r.g) hVV
    unfold gramVV at h
    rw [range_map_sum] at h
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,zmod_intCast_sum,Int.cast_pow] at h
    exact sub_eq_zero.mp h
  have hUV' : (∑ j∈Finset.range r.w.d,2*u j*v j)=-(2*(r.w.d:R)*(r.g:R)*(r.l:R)) := by
    have h := cast_mod_eq_zero (gramUV r+2*(r.w.d:ℤ)*r.g*r.l) hUV
    unfold gramUV at h
    rw [range_map_sum] at h
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,zmod_intCast_sum] at h
    exact eq_neg_of_add_eq_zero_left h
  have he (j : ℕ) : traceSeq r x j=u j*x.1+v j*x.2 := traceSeq_formula r x j
  simp_rw [he]
  have hsq (j : ℕ) : (u j*x.1+v j*x.2)^2 = u j^2*x.1^2+(2*u j*v j)*(x.1*x.2)+v j^2*x.2^2 := by ring
  simp_rw [hsq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,hUU',hUV',hVV']
  unfold normQuad
  ring

/-- Exact repetition sum from one period, for any additive monoid. -/
theorem repetition_sum {R : Type*} [AddCommMonoid R] (f : ℕ→R) (d : ℕ)
    (h : ∀ i,f (i+d)=f i) (n : ℕ) :
    ∑ i∈Finset.range (d*n),f i=n • (∑ i∈Finset.range d,f i) := by
  have hf (i m : ℕ) : f (i+d*m)=f i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,h,ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,succ_nsmul]
    have he (i : ℕ) : f (d*n+i)=f i := by rw [Nat.add_comm,hf]
    simp_rw [he]
 
theorem trace_cycle_sum (r : TraceWitness) (hv : traceWitnessValid r)
    (x : ZMod (traceMod r)×ZMod (traceMod r)) (n : ℕ) :
    ∑ j∈Finset.range (r.w.d*n),traceSeq r x j=0 := by
  rw [repetition_sum _ _ (traceSeq_period r hv x),trace_period_sum r hv x,nsmul_zero]

theorem trace_cycle_gram (r : TraceWitness) (hv : traceWitnessValid r)
    (x : ZMod (traceMod r)×ZMod (traceMod r)) (n : ℕ) :
    ∑ j∈Finset.range (r.w.d*n),(traceSeq r x j)^2 =
      2*((r.w.d*n:ℕ):ZMod (traceMod r))*(r.g:ZMod (traceMod r))*normQuad (r.l:ZMod (traceMod r)) x := by
  rw [repetition_sum _ _ (fun j=>by rw [traceSeq_period r hv x]),trace_period_gram r hv x]
  simp only [nsmul_eq_mul,Nat.cast_mul]
  ring
end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.trace_period_sum
#print axioms SymconfGeneral.FiniteTrace.trace_period_gram
#print axioms SymconfGeneral.FiniteTrace.trace_cycle_sum
#print axioms SymconfGeneral.FiniteTrace.trace_cycle_gram

