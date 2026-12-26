module
public import FiniteNormRecurrence

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators
open FiniteNorm

noncomputable def weightedNormCount (m : ℕ) [NeZero m] (l : ℤ) (c v : ℕ) : ℤ :=
  normDistribution (l:ZMod m) (c:ZMod m) (v:ZMod m)

theorem weighted_count_reduce (m b : ℕ) [NeZero m] [NeZero b] (l : ℤ)
    (v : ℕ) (hv : v<m) :
    weightedNormCount (m*b) l b (b*v)=(b:ℤ)^2*plainNormCount m l v := by
  let : NeZero (m*b) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have h := normDistribution_reduce m b l 1 (v:ZMod m)
  rw [mul_one,map_one,ZMod.val_natCast_of_lt hv,←Nat.cast_mul] at h
  exact h

theorem weighted_pow_contrast (r : TraceWitness) (hr : r∈traceWitnesses) (hp : r.w.q.Prime)
    (N j : ℕ) (hj : j<N) [NeZero (r.w.q^N)] :
    contrast ((r.w.q:ZMod (r.w.q^N))^(N-1))
      (normDistribution (r.l:ZMod (r.w.q^N)) ((r.w.q:ZMod (r.w.q^N))^j))=
      (r.w.q:ℤ)^(2*j)*(-(r.w.q:ℤ))^(N-j) := by
  let p := r.w.q
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^(N-j)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p^j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hN : (N-j)+j=N := by omega
  have hN' : (N-j-1)+j=N-1 := by omega
  have htop : p^(N-j-1)<p^(N-j) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have h0 := weighted_count_reduce (p^(N-j)) (p^j) r.l 0 (Nat.pow_pos hp.pos)
  have h1 := weighted_count_reduce (p^(N-j)) (p^j) r.l (p^(N-j-1)) htop
  have h0' : weightedNormCount (p^N) r.l (p^j) 0 = ((p:ℤ)^j)^2*plainNormCount (p^(N-j)) r.l 0 := by
    simpa only [←pow_add,hN,mul_zero,Nat.cast_pow] using h0
  have h1' : weightedNormCount (p^N) r.l (p^j) (p^(N-1)) = ((p:ℤ)^j)^2*plainNormCount (p^(N-j)) r.l (p^(N-j-1)) := by
    simpa only [mul_comm (p^j) (p^(N-j-1)),←pow_add,hN,hN',Nat.cast_pow] using h1
  have hC := plainContrast_exact p (N-j) hp (by omega) r.l (residue_anisotropic r hr hp) (polar_nonzero r hr hp)
  change contrast ((p:ZMod (p^N))^(N-1)) (normDistribution (r.l:ZMod (p^N)) ((p:ZMod (p^N))^j))=_
  unfold contrast
  rw [←Nat.cast_pow,←Nat.cast_pow]
  unfold weightedNormCount at h0' h1'
  simp only [Nat.cast_zero] at h0'
  rw [h0',h1',←mul_sub,show plainNormCount (p^(N-j)) r.l 0-plainNormCount (p^(N-j)) r.l (p^(N-j-1))=plainContrast p (N-j) r.l from rfl,hC]
  rw [←pow_mul,mul_comm j 2]

theorem weighted_unit_remove (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r)
    (hp : r.w.q.Prime) (N : ℕ) (hN : 0<N) [NeZero (r.w.q^N)]
    (c v : ZMod (r.w.q^N)) (u : (ZMod (r.w.q^N))ˣ) :
    normDistribution (r.l:ZMod (r.w.q^N)) (c*(u:ZMod (r.w.q^N))) v=
      normDistribution (r.l:ZMod (r.w.q^N)) c v := by
  let R := ZMod (r.w.q^N)
  have he (x : R×R) : c*(u:R)*normQuad (r.l:R) x=v ↔ c*normQuad (r.l:R) x=v*(↑u⁻¹:R) := by
    constructor
    · intro h
      calc
        c*normQuad (r.l:R) x = c*normQuad (r.l:R) x*((u:R)*(↑u⁻¹:R)) := by simp
        _ = (c*(u:R)*normQuad (r.l:R) x)*(↑u⁻¹:R) := by ring
        _ = v*(↑u⁻¹:R) := by rw [h]
    · intro h
      calc
        _ = (c*normQuad (r.l:R) x)*(u:R) := by ring
        _ = v := by rw [h,mul_assoc]; simp
  let E : {x : R×R // c*(u:R)*normQuad (r.l:R) x=v} ≃ {x : R×R // c*normQuad (r.l:R) x=v*(↑u⁻¹:R)} :=
    (Equiv.refl _).subtypeEquiv (fun x=>he x)
  unfold normDistribution
  rw [Fintype.card_congr E]
  exact norm_distribution_invariant r hr hv hp N hN c v u⁻¹

theorem weighted_plane_contrast (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r)
    (hp : r.w.q.Prime) (N j : ℕ) (hj : j<N) [NeZero (r.w.q^N)]
    (u : (ZMod (r.w.q^N))ˣ) :
    contrast ((r.w.q:ZMod (r.w.q^N))^(N-1))
      (normDistribution (r.l:ZMod (r.w.q^N)) ((r.w.q:ZMod (r.w.q^N))^j*(u:ZMod (r.w.q^N))))=
      (r.w.q:ℤ)^(2*j)*(-(r.w.q:ℤ))^(N-j) := by
  unfold contrast
  simp_rw [weighted_unit_remove r hr hv hp N (by omega)]
  exact weighted_pow_contrast r hr hp N j hj
end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.weighted_plane_contrast

