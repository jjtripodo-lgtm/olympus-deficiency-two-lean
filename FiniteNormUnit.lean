module
public import FiniteNormLift

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators
variable {R : Type*} [CommRing R]

/-- Multiplication by a norm-unit is a genuine bijection over any base
commutative ring, not an extension-field assertion. -/
def normUnitMul (l : R) (x : R×R) (u : Rˣ) (hx : normQuad l x=(u:R)) : R×R ≃ R×R where
  toFun y := normMul l x y
  invFun y := normMul l ((↑u⁻¹:R) • normConj l x) y
  left_inv y := by
    dsimp only
    rw [←normMul_assoc]
    have h : normMul l ((↑u⁻¹:R) • normConj l x) x =
      (↑u⁻¹:R) • normMul l (normConj l x) x := by
      ext <;> simp [normMul,smul_eq_mul] <;> ring
    rw [h,normMul_comm l (normConj l x),normMul_conj,hx]
    simp [normMul,smul_eq_mul]
  right_inv y := by
    dsimp only
    rw [←normMul_assoc,normMul_comm l x]
    have h : normMul l ((↑u⁻¹:R) • normConj l x) x =
      (↑u⁻¹:R) • normMul l (normConj l x) x := by
      ext <;> simp [normMul,smul_eq_mul] <;> ring
    rw [h,normMul_comm l (normConj l x),normMul_conj,hx]
    simp [normMul,smul_eq_mul]

theorem normUnitMul_quad (l c : R) (x : R×R) (u : Rˣ) (hx : normQuad l x=(u:R)) (y : R×R) :
    c*normQuad l (normUnitMul l x u hx y)=(c*normQuad l y)*(u:R) := by
  change c*normQuad l (normMul l x y)=_
  rw [normMul_composition,hx]
  ring

theorem norm_unit_exists (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r)
    (hp : r.w.q.Prime) (N : ℕ) (hN : 0<N) [NeZero (r.w.q^N)]
    (u : (ZMod (r.w.q^N))ˣ) : ∃ x : ZMod (r.w.q^N)×ZMod (r.w.q^N),
    normQuad (r.l:ZMod (r.w.q^N)) x=(u:ZMod (r.w.q^N)) := by
  let a : ℤ := (u:ZMod (r.w.q^N)).val
  have ha : (a:ZMod (r.w.q^N))=(u:ZMod (r.w.q^N)) := by simp [a]
  have hnot : ¬(r.w.q:ℤ)∣a := by
    intro h
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    have hred := (FiniteNorm.unit_iff_reducePrime hp hN (u:ZMod (r.w.q^N))).mp u.isUnit
    apply hred
    rw [←ha,map_intCast]
    exact h0
  obtain ⟨b,c,hbc⟩ := norm_unit_lift r hr hv hp a hnot N hN
  refine ⟨(b,c),?_⟩
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-normQuad r.l (b,c)) (r.w.q^N)).mpr (by exact_mod_cast hbc)
  simp only [normQuad] at hc ⊢
  push_cast at hc
  rw [←ha]
  linear_combination -hc

noncomputable def normDistribution (l c : R) [Fintype R] [DecidableEq R] (v : R) : ℤ :=
  Fintype.card {x : R×R // c*normQuad l x=v}

theorem norm_distribution_invariant (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r)
    (hp : r.w.q.Prime) (N : ℕ) (hN : 0<N) [NeZero (r.w.q^N)]
    (c v : ZMod (r.w.q^N)) (u : (ZMod (r.w.q^N))ˣ) :
    normDistribution (r.l:ZMod (r.w.q^N)) c (v*(u:ZMod (r.w.q^N)))=normDistribution (r.l:ZMod (r.w.q^N)) c v := by
  obtain ⟨x,hx⟩ := norm_unit_exists r hr hv hp N hN u
  let E := normUnitMul (r.l:ZMod (r.w.q^N)) x u hx
  have he (y : ZMod (r.w.q^N)×ZMod (r.w.q^N)) : c*normQuad (r.l:ZMod (r.w.q^N)) (E y)=v*(u:ZMod (r.w.q^N)) ↔ c*normQuad (r.l:ZMod (r.w.q^N)) y=v := by
    rw [normUnitMul_quad]
    exact ⟨fun h=>(u.isUnit.mul_right_cancel h),fun h=>by rw [h]⟩
  let E' : {y : ZMod (r.w.q^N)×ZMod (r.w.q^N) // c*normQuad (r.l:ZMod (r.w.q^N)) y=v} ≃
      {y : ZMod (r.w.q^N)×ZMod (r.w.q^N) // c*normQuad (r.l:ZMod (r.w.q^N)) y=v*(u:ZMod (r.w.q^N))} :=
    E.subtypeEquiv (fun y=> (he y).symm)
  unfold normDistribution
  rw [Fintype.card_congr E']

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.norm_unit_exists
#print axioms SymconfGeneral.FiniteTrace.norm_distribution_invariant

