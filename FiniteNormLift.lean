module
public import FiniteNormFiber

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators

theorem polar_nonzero (r : TraceWitness) (hr : r∈traceWitnesses) (hp : r.w.q.Prime) :
    (2:ZMod r.w.q)≠0 ∨ (r.l:ZMod r.w.q)≠0 := by
  by_contra! h
  have hz : normQuad (r.l:ZMod r.w.q) (1,1)=0 := by
    simpa [normQuad,h.2,one_add_one_eq_two] using h.1
  have hc := residue_anisotropic r hr hp (1,1) hz
  have hs := congrArg Prod.fst hc
  let : Fact r.w.q.Prime := ⟨hp⟩
  exact one_ne_zero hs

theorem polar_det_nonzero (r : TraceWitness) (hv : traceWitnessValid r) (hp : r.w.q.Prime) :
    (4:ZMod r.w.q)-(r.l:ZMod r.w.q)^2≠0 := by
  let : Fact r.w.q.Prime := ⟨hp⟩
  have h := hv.2.2.2.2.2.2.2.1
  have hm : (r.w.q:ℤ)∣(traceMod r:ℤ) := by
    unfold traceMod
    push_cast
    rw [pow_succ]
    exact dvd_mul_left _ _
  have hmgt : (1:ℤ)<(traceMod r:ℤ) := by
    exact_mod_cast (show 1<traceMod r by unfold traceMod; exact Nat.one_lt_pow (by omega) hp.one_lt)
  have he : ((4-r.l^2)*r.g-1)%(traceMod r)=0 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [h,Int.emod_eq_of_lt (by omega) hmgt]
  have hd := Int.dvd_of_emod_eq_zero he
  have hc := hm.trans hd
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  push_cast at hcast
  intro hz
  rw [hz,zero_mul,zero_sub,neg_eq_zero] at hcast
  exact one_ne_zero hcast

theorem norm_residue_unit (r : TraceWitness) (hr : r∈traceWitnesses)
    (hp : r.w.q.Prime) (u : ℤ) (_hu : ¬(r.w.q:ℤ)∣u) :
    ∃ a b : ℤ, (r.w.q:ℤ)∣u-normQuad r.l (a,b) := by
  let : Fact r.w.q.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := norm_surjective (r.l:ZMod r.w.q) (residue_anisotropic r hr hp)
     (polar_nonzero r hr hp) (u:ZMod r.w.q)
  refine ⟨x.1.val,x.2.val,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  simp only [normQuad] at hx ⊢
  simp [hx]

theorem norm_derivative_nonzero (r : TraceWitness) (hv : traceWitnessValid r) (hp : r.w.q.Prime)
    (a b : ℤ) (hu : ¬ (r.w.q:ℤ)∣normQuad r.l (a,b)) :
    ((2*a-r.l*b:ℤ):ZMod r.w.q)≠0 ∨ ((2*b-r.l*a:ℤ):ZMod r.w.q)≠0 := by
  let : Fact r.w.q.Prime := ⟨hp⟩
  by_contra! hh
  have h1 := hh.1
  have h2 := hh.2
  push_cast at h1 h2
  have ha : ((4:ZMod r.w.q)-(r.l:ZMod r.w.q)^2)*(a:ZMod r.w.q)=0 := by
    linear_combination 2*h1+(r.l:ZMod r.w.q)*h2
  have hb : ((4:ZMod r.w.q)-(r.l:ZMod r.w.q)^2)*(b:ZMod r.w.q)=0 := by
    linear_combination 2*h2+(r.l:ZMod r.w.q)*h1
  rw [mul_eq_zero] at ha hb
  have hd := polar_det_nonzero r hv hp
  apply hu
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp [normQuad,ha.resolve_left hd,hb.resolve_left hd]

theorem norm_lift_step (r : TraceWitness) (hv : traceWitnessValid r) (hp : r.w.q.Prime)
    (u a b : ℤ) (hu : ¬(r.w.q:ℤ)∣u) (j : ℕ) (hj : 0<j)
    (h : (r.w.q:ℤ)^j∣u-normQuad r.l (a,b)) :
    ∃ c d : ℤ, (r.w.q:ℤ)^(j+1)∣u-normQuad r.l (c,d) := by
  let : Fact r.w.q.Prime := ⟨hp⟩
  let q : ℤ := r.w.q
  have hq : q∣q^j := dvd_pow_self _ (Nat.ne_of_gt hj)
  have hn : ¬q∣normQuad r.l (a,b) := by
    intro hh
    exact hu (by have := dvd_add (hq.trans h) hh; simpa using this)
  obtain ⟨e,he⟩ := h
  rcases norm_derivative_nonzero r hv hp a b hn with ha|hb
  · let z : ZMod r.w.q := (e:ZMod r.w.q)/((2*a-r.l*b:ℤ):ZMod r.w.q)
    let c : ℤ := z.val
    have hc : q∣e-(2*a-r.l*b)*c := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,Int.cast_mul,show (c:ZMod r.w.q)=z by simp [c]]
      unfold z
      rw [mul_comm _ (_/_),div_mul_cancel₀ _ ha,sub_self]
    have hdiv : q∣e-(2*a-r.l*b)*c-q^j*c^2 := dvd_sub hc (dvd_mul_of_dvd_left hq _)
    refine ⟨a+q^j*c,b,?_⟩
    have heq : u-normQuad r.l (a+q^j*c,b)=q^j*(e-(2*a-r.l*b)*c-q^j*c^2) := by
      simp only [normQuad] at he ⊢
      change _ = q^j*e at he
      linear_combination he
    rw [heq,pow_succ]
    exact mul_dvd_mul_left _ hdiv
  · let z : ZMod r.w.q := (e:ZMod r.w.q)/((2*b-r.l*a:ℤ):ZMod r.w.q)
    let c : ℤ := z.val
    have hc : q∣e-(2*b-r.l*a)*c := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,Int.cast_mul,show (c:ZMod r.w.q)=z by simp [c]]
      unfold z
      rw [mul_comm _ (_/_),div_mul_cancel₀ _ hb,sub_self]
    have hdiv : q∣e-(2*b-r.l*a)*c-q^j*c^2 := dvd_sub hc (dvd_mul_of_dvd_left hq _)
    refine ⟨a,b+q^j*c,?_⟩
    have heq : u-normQuad r.l (a,b+q^j*c)=q^j*(e-(2*b-r.l*a)*c-q^j*c^2) := by
      simp only [normQuad] at he ⊢
      change _ = q^j*e at he
      linear_combination he
    rw [heq,pow_succ]
    exact mul_dvd_mul_left _ hdiv

theorem norm_unit_lift (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r)
    (hp : r.w.q.Prime) (u : ℤ) (hu : ¬(r.w.q:ℤ)∣u) (N : ℕ) (hN : 0<N) :
    ∃ a b : ℤ, (r.w.q:ℤ)^N∣u-normQuad r.l (a,b) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : N=0
    · subst N
      simpa using norm_residue_unit r hr hp u hu
    · obtain ⟨a,b,hab⟩ := ih (Nat.pos_of_ne_zero h)
      exact norm_lift_step r hv hp u a b hu N (Nat.pos_of_ne_zero h) hab

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.polar_det_nonzero
#print axioms SymconfGeneral.FiniteTrace.norm_unit_lift

