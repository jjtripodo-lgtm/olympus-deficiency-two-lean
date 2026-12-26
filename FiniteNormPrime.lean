module
public import FiniteNormDiscrepancy
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteNorm

variable {p N : ℕ} (hp : p.Prime) (hN : 0<N)
variable [NeZero (p^N)]

def reducePrime (p N : ℕ) (hN : 0<N) : ZMod (p^N) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hN)) (ZMod p)

include hp hN in
theorem unit_iff_reducePrime (x : ZMod (p^N)) :
    IsUnit x ↔ (reducePrime p N hN) x≠0 := by
  rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_natCast_iff_not_dvd_pow hp hN,map_natCast,ne_eq,
    ZMod.natCast_eq_zero_iff]

include hN in
theorem reducePrime_zero_dvd (x : ZMod (p^N)) (h : reducePrime p N hN x=0) :
    (p:ZMod (p^N))∣x := by
  rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨(z:ZMod (p^N)),?_⟩
  rw [←Nat.cast_mul,←hz,ZMod.natCast_zmod_val]

include hp hN in
theorem pow_unit_factor (x : ZMod (p^N)) (hx : x≠0) :
    ∃ j<N, ∃ u : (ZMod (p^N))ˣ, x=(p:ZMod (p^N))^j*(u:ZMod (p^N)) := by
  classical
  let a := x.val
  have ha : a≠0 := (ZMod.val_eq_zero x).not.mpr hx
  let j := a.factorization p
  let b := ordCompl[p] a
  have hb : ¬p∣b := Nat.not_dvd_ordCompl hp ha
  have hmul : p^j*b=a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hj : j<N := by
    by_contra! hh
    have hd : p^N∣a := (pow_dvd_pow p hh).trans ⟨b,hmul.symm⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd
    exact (not_le_of_gt (ZMod.val_lt x)) hle
  have hu : IsUnit (b : ZMod (p^N)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hN).mpr hb
  refine ⟨j,hj,hu.unit,?_⟩
  rw [IsUnit.unit_spec,←Nat.cast_pow,←Nat.cast_mul,hmul]
  exact (ZMod.natCast_zmod_val x).symm

include hp hN in
theorem topLayer_nonzero :
    (p:ZMod (p^N))^(N-1)≠0 := by
  rw [←Nat.cast_pow,ne_eq,ZMod.natCast_eq_zero_iff]
  intro h
  have hle := Nat.le_of_dvd (Nat.pow_pos hp.pos) h
  have hlt : p^(N-1)<p^N := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

include hp hN in
theorem topLayer_shift_unit_orbit (x : ZMod (p^N))
    (hx : x≠0) (hhx : x≠(p:ZMod (p^N))^(N-1)) :
    ∃ j<N, ∃ u v : (ZMod (p^N))ˣ,
      -x=(p:ZMod (p^N))^j*(u:ZMod (p^N)) ∧
      (p:ZMod (p^N))^(N-1)-x=(p:ZMod (p^N))^j*(v:ZMod (p^N)) := by
  classical
  obtain ⟨j,hj,u,hu⟩ := pow_unit_factor hp hN x hx
  let q : ZMod (p^N) := p
  let l := N-1-j
  have hl : j+l=N-1 := by omega
  let v := q^l-(u:ZMod (p^N))
  have hv : IsUnit v := by
    rw [unit_iff_reducePrime hp hN]
    intro hv0
    by_cases hl0 : l=0
    · obtain ⟨w,hw⟩ := reducePrime_zero_dvd hN v hv0
      change q^l-(u:ZMod (p^N))=q*w at hw
      have hzero : q^N=0 := by
        dsimp [q]
        rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      have hpow : q^j*q=q^N := by rw [←pow_succ]; congr 1; omega
      have hval : q^j*v=0 := by dsimp only [v]; rw [hw,←mul_assoc,hpow,hzero,zero_mul]
      have hdiff : q^(N-1)-x=q^j*v := by rw [←hl,pow_add,hu]; change _ = q^j*(q^l-↑u); ring
      exact hhx (sub_eq_zero.mp (by rw [hdiff,hval])).symm
    · have hπq : reducePrime p N hN q=0 := by
        change (reducePrime p N hN) (p:ZMod (p^N))=0
        rw [map_natCast,ZMod.natCast_eq_zero_iff]
      have hπu : reducePrime p N hN (u:ZMod (p^N))≠0 :=
        (unit_iff_reducePrime hp hN _).mp u.isUnit
      change reducePrime p N hN (q^l-↑u)=0 at hv0
      rw [map_sub,map_pow,hπq,zero_pow hl0,zero_sub,neg_eq_zero] at hv0
      exact hπu hv0
  refine ⟨j,hj,-u,hv.unit,?_,?_⟩
  · rw [hu,Units.val_neg,mul_neg]
  · rw [IsUnit.unit_spec]
    change q^(N-1)-x=q^j*(q^l-↑u)
    rw [←hl,pow_add,hu]
    ring

include hp hN in
theorem unitInvariant_contrast_mul (f g : ZMod (p^N)→ℤ)
    (hg : ∀ (u : (ZMod (p^N))ˣ) x, g (x*(u:ZMod (p^N)))=g x) :
    contrast ((p:ZMod (p^N))^(N-1)) (convolution f g) =
      contrast ((p:ZMod (p^N))^(N-1)) f*contrast ((p:ZMod (p^N))^(N-1)) g := by
  apply contrast_convolution _ (topLayer_nonzero hp hN) f g
  · simpa using hg (-1) ((p:ZMod (p^N))^(N-1))
  · intro x hx hhx
    obtain ⟨j,_,u,v,hu,hv⟩ := topLayer_shift_unit_orbit hp hN x hx hhx
    rw [hu,hv,hg u,hg v]

end SymconfGeneral.FiniteNorm
#print axioms SymconfGeneral.FiniteNorm.pow_unit_factor
#print axioms SymconfGeneral.FiniteNorm.topLayer_shift_unit_orbit
#print axioms SymconfGeneral.FiniteNorm.unitInvariant_contrast_mul

