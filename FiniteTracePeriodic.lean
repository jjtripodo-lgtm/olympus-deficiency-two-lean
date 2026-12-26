module
public import FiniteTraceWitness
public import FiniteNormPrime
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators

/-- Literal two-coordinate advance for x_{j+2}=l*x_{j+1}-x_j. -/
def advance {R : Type*} [CommRing R] (l : R) : Equiv.Perm (R×R) where
  toFun x := (x.2,l*x.2-x.1)
  invFun x := (l*x.1-x.2,x.1)
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp

theorem advance_coeffs (m : ℕ) (l : ℤ) (j : ℕ) (x : ZMod m × ZMod m) :
    ((advance (l:ZMod m))^j) x =
      ( ((tracePair m l j).1.1:ZMod m)*x.1+((tracePair m l j).1.2:ZMod m)*x.2,
        ((tracePair m l j).2.1:ZMod m)*x.1+((tracePair m l j).2.2:ZMod m)*x.2 ) := by
  induction j with
  | zero => simp [tracePair]
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    simp only [advance,Equiv.coe_fn_mk,tracePair,ZMod.intCast_mod,Int.cast_sub,Int.cast_mul]
    congr 1
    ring

theorem advance_period (r : TraceWitness) (hv : traceWitnessValid r) :
    (advance (r.l:ZMod (traceMod r)))^r.w.d=1 := by
  obtain ⟨_,_,_,_,_,hp,_,_,_,_,_,_,_⟩ := hv
  apply Equiv.ext
  intro x
  rw [advance_coeffs,hp]
  simp

theorem int_unit_of_not_dvd {p N : ℕ} (hp : p.Prime) (hN : 0<N)
    [NeZero (p^N)] (a : ℤ) (h : ¬(p:ℤ)∣a) :
    IsUnit (a:ZMod (p^N)) := by
  rw [FiniteNorm.unit_iff_reducePrime hp hN,map_intCast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

theorem unit_factor_cancel_zero {R : Type*} [CommRing R] (a b : R) (ha : IsUnit a)
    (h : a*b=0) : b=0 := by
  rcases ha with ⟨u,rfl⟩
  calc
    b = (↑u⁻¹:R)*(↑u*b) := by rw [←mul_assoc]; simp
    _ = 0 := by rw [h,mul_zero]

/-- Direct short-period fixed-vector obstruction, certified by the
nonzero residue determinant rather than an algebraic extension. -/
theorem short_fixed_zero (r : TraceWitness) (hv : traceWitnessValid r)
    (hw : inertWitnessValid r.w) (j : ℕ) (hj : 0<j) (hjd : j<r.w.d)
    (x : ZMod (traceMod r) × ZMod (traceMod r))
    (hfix : ((advance (r.l:ZMod (traceMod r)))^j) x=x) : x=0 := by
  let : NeZero (r.w.q^(r.N+1)) := ⟨pow_ne_zero _ hw.2.2.1.ne_zero⟩
  obtain ⟨_,_,_,_,_,_,hs,_,_,_,_,_,_⟩ := hv
  have hdet := int_unit_of_not_dvd hw.2.2.1 (Nat.succ_pos r.N) (shortDet (traceMod r) r.l j)
    (hs j (List.mem_range.mpr hjd) (by omega))
  change IsUnit (shortDet (traceMod r) r.l j:ZMod (traceMod r)) at hdet
  rw [advance_coeffs] at hfix
  let a : ZMod (traceMod r) := (tracePair (traceMod r) r.l j).1.1
  let b : ZMod (traceMod r) := (tracePair (traceMod r) r.l j).1.2
  let c : ZMod (traceMod r) := (tracePair (traceMod r) r.l j).2.1
  let d : ZMod (traceMod r) := (tracePair (traceMod r) r.l j).2.2
  have h1 := congrArg Prod.fst hfix
  have h2 := congrArg Prod.snd hfix
  change a*x.1+b*x.2=x.1 at h1
  change c*x.1+d*x.2=x.2 at h2
  have hdet' : IsUnit ((a-1)*(d-1)-b*c) := by
    exact (by simpa [shortDet,a,b,c,d,Int.cast_sub,Int.cast_mul] using hdet)
  have h0 : ((a-1)*(d-1)-b*c)*x.1=0 := by
    linear_combination (d-1)*h1-b*h2
  have h0' : ((a-1)*(d-1)-b*c)*x.2=0 := by
    linear_combination (a-1)*h2-c*h1
  exact Prod.ext (unit_factor_cancel_zero _ _ hdet' h0) (unit_factor_cancel_zero _ _ hdet' h0')

theorem fixed_iff_period (r : TraceWitness) (hv : traceWitnessValid r)
    (hw : inertWitnessValid r.w) (l : ℕ)
    (x : ZMod (traceMod r) × ZMod (traceMod r)) :
    ((advance (r.l:ZMod (traceMod r)))^l) x=x ↔ r.w.d∣l ∨ x=0 := by
  constructor
  · intro hfix
    by_cases hd : r.w.d∣l
    · exact Or.inl hd
    · right
      have hpow : (advance (r.l:ZMod (traceMod r)))^l =
          (advance (r.l:ZMod (traceMod r)))^(l%r.w.d) := by
        calc
          _ = (advance (r.l:ZMod (traceMod r)))^(r.w.d*(l/r.w.d)+l%r.w.d) := by rw [Nat.div_add_mod]
          _ = _ := by rw [pow_add,pow_mul,advance_period r hv,one_pow,one_mul]
      rw [hpow] at hfix
      exact short_fixed_zero r hv hw _ (Nat.pos_of_ne_zero (fun h=>hd (Nat.dvd_iff_mod_eq_zero.mpr h)))
        (Nat.mod_lt _ (by have := hw.2.1; omega)) x hfix
  · rintro (⟨j,rfl⟩|rfl)
    · rw [pow_mul,advance_period r hv,one_pow]
      rfl
    · induction l with
      | zero => rfl
      | succ l ih => rw [pow_succ',Equiv.Perm.mul_apply,ih]; simp [advance]

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.advance_coeffs
#print axioms SymconfGeneral.FiniteTrace.advance_period
#print axioms SymconfGeneral.FiniteTrace.short_fixed_zero
#print axioms SymconfGeneral.FiniteTrace.fixed_iff_period

