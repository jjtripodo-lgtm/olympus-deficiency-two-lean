module
public import FiniteTraceMatrix

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral
open scoped BigOperators

def residueRootFree (r : TraceWitness) : Prop :=
    ∀ a∈List.range r.w.q, (((a:ℤ)^2-r.l*(a:ℤ)+1) % r.w.q) ≠ 0
instance (r : TraceWitness) : Decidable (residueRootFree r) := by
  unfold residueRootFree
  infer_instance

/-- Finite direct root-absence controls, separated by witness so the kernel
does not have to reduce all cases in one proof. -/
theorem residueRootFree_all (r : TraceWitness) (hr : r∈traceWitnesses) : residueRootFree r := by
  simp only [traceWitnesses,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

namespace FiniteTrace
theorem residue_anisotropic (r : TraceWitness) (hr : r∈traceWitnesses)
    (hp : r.w.q.Prime) (x : ZMod r.w.q × ZMod r.w.q)
    (h : normQuad (r.l:ZMod r.w.q) x=0) : x=0 := by
  let : Fact r.w.q.Prime := ⟨hp⟩
  have hf := residueRootFree_all r hr
  by_cases hy : x.2=0
  · have hx : x.1*x.1=0 := by simpa [normQuad,hy,pow_two] using h
    exact Prod.ext (mul_self_eq_zero.mp hx) hy
  · let a := x.1/x.2
    have ha : a*x.2=x.1 := div_mul_cancel₀ _ hy
    have hroot : a^2-(r.l:ZMod r.w.q)*a+1=0 := by
      apply (mul_left_cancel₀ (pow_ne_zero 2 hy))
      unfold normQuad at h
      calc
        x.2^2*(a^2-(r.l:ZMod r.w.q)*a+1)=x.1^2-(r.l:ZMod r.w.q)*x.1*x.2+x.2^2 := by
          rw [←ha] 
          -- The division term is an independent let-bound value.
          ring
        _ = 0 := h
        _ = x.2^2*0 := by ring
    have hz : (((a.val:ℤ)^2-r.l*(a.val:ℤ)+1):ZMod r.w.q)=0 := by
      push_cast
      simpa only [ZMod.natCast_zmod_val] using hroot
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (((a.val:ℤ)^2-r.l*(a.val:ℤ)+1)) r.w.q).mp (by simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_one] using hz)
    exact False.elim (hf a.val (List.mem_range.mpr (ZMod.val_lt a)) (Int.emod_eq_zero_of_dvd hd))
end FiniteTrace
end SymconfGeneral
#print axioms SymconfGeneral.residueRootFree_all
#print axioms SymconfGeneral.FiniteTrace.residue_anisotropic

