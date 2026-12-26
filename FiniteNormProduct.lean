module
public import FiniteNormWeighted

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators
open FiniteNorm

section Product
variable {X Y R : Type*} [Fintype X] [Fintype Y] [AddCommGroup R] [Fintype R] [DecidableEq R]

def distribution (q : X→R) (v : R) : ℤ := ∑ x,if q x=v then 1 else 0

theorem distribution_equiv (q : Y→R) (E : X≃Y) :
    distribution (q ∘ E)=distribution q := by
  funext v
  exact Equiv.sum_comp E (fun y=>if q y=v then (1:ℤ) else 0)

theorem distribution_sum_prod (f : X→R) (g : Y→R) :
    distribution (fun z : X×Y=>f z.1+g z.2)=convolution (distribution f) (distribution g) := by
  classical
  funext v
  unfold convolution
  change _=∑ a,(∑ x,if f x=a then (1:ℤ) else 0)*distribution g (v-a)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (x : X) : (∑ a,(if f x=a then (1:ℤ) else 0)*distribution g (v-a))=distribution g (v-f x) := by
    simp_rw [ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  simp_rw [h]
  unfold distribution
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have he : f x+g y=v ↔ g y=v-f x := by rw [add_comm,eq_sub_iff_add_eq]
  change (if f x+g y=v then (1:ℤ) else 0)=_
  by_cases hh : g y=v-f x <;> simp [hh,he]
end Product

theorem normDistribution_distribution {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (l c : R) : normDistribution l c=distribution (fun x : R×R=>c*normQuad l x) := by
  funext v
  unfold normDistribution distribution
  rw [Fintype.card_subtype,←Finset.sum_filter]
  simp

theorem sumContrast_distribution {M R : Type*} [Fintype M] [AddCommGroup M] [DecidableEq M]
    [AddCommGroup R] [Fintype R] [DecidableEq R] (q : M→R) (h : R) :
    sumContrast q h=contrast h (distribution q) := by
  unfold sumContrast contrast distribution pointContrast
  rw [Finset.sum_sub_distrib]

theorem fin_plane_product (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r)
    (hp : r.w.q.Prime) (N : ℕ) (hN : 0<N) [NeZero (r.w.q^N)] (m : ℕ)
    (c : Fin m→ZMod (r.w.q^N)) :
    contrast ((r.w.q:ZMod (r.w.q^N))^(N-1))
      (distribution (fun x : Fin m→ZMod (r.w.q^N)×ZMod (r.w.q^N)=>∑ i,c i*normQuad (r.l:ZMod (r.w.q^N)) (x i)))=
        ∏ i,contrast ((r.w.q:ZMod (r.w.q^N))^(N-1)) (normDistribution (r.l:ZMod (r.w.q^N)) (c i)) := by
  let R := ZMod (r.w.q^N)
  let h : R := (r.w.q:R)^(N-1)
  induction m with
  | zero =>
    have hh := topLayer_nonzero hp hN
    unfold contrast distribution
    simp [hh.symm]
  | succ m ih =>
    let E := Fin.consEquiv (fun _ : Fin (m+1)=>R×R)
    have he : distribution (fun x : Fin (m+1)→R×R=>∑ i,c i*normQuad (r.l:R) (x i)) =
      distribution (fun y : (R×R)×(Fin m→R×R)=>c 0*normQuad (r.l:R) y.1+
        ∑ i,c i.succ*normQuad (r.l:R) (y.2 i)) := by
      rw [←distribution_equiv (E:=E)]
      congr 1
      funext y
      change (∑ i,c i*normQuad (r.l:R) ((E y) i))=_
      rw [Fin.sum_univ_succ]
      simp [E,Fin.consEquiv_apply]
    rw [he,distribution_sum_prod (fun y : R×R=>c 0*normQuad (r.l:R) y) (fun y : Fin m→R×R=>∑ i,c i.succ*normQuad (r.l:R) (y i)),←normDistribution_distribution,Fin.prod_univ_succ,←ih]
    have hu := unitInvariant_contrast_mul hp hN
      (distribution (fun x : Fin m→R×R=>∑ i,c i.succ*normQuad (r.l:R) (x i)))
      (normDistribution (r.l:R) (c 0))
      (fun u v=>norm_distribution_invariant r hr hv hp N hN (c 0) v u)
    -- convolution is commutative
    have hcomm (f g : R→ℤ) : convolution f g=convolution g f := by
      funext v
      unfold convolution
      let E' : R ≃ R := Equiv.subLeft v
      have he' := Equiv.sum_comp E' (fun x=>f x*g (v-x))
      change (∑ x,f (v-x)*g (v-(v-x)))=∑ x,f x*g (v-x) at he'
      simp_rw [sub_sub_cancel] at he'
      rw [←he']
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hcomm,hu,mul_comm]
theorem weighted_plane_flip (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r)
    (hp : r.w.q.Prime) (N e j : ℕ) (hj : e+j<N) (he : Odd e) [NeZero (r.w.q^N)]
    (u v : (ZMod (r.w.q^N))ˣ)
    (a c : ZMod (r.w.q^N)) (ha : a=(r.w.q:ZMod (r.w.q^N))^e*u) (hc : c=(r.w.q:ZMod (r.w.q^N))^j*v) :
    contrast ((r.w.q:ZMod (r.w.q^N))^(N-1))
      (normDistribution (r.l:ZMod (r.w.q^N)) (a*c))=
      -((r.w.q:ℤ)^e)*contrast ((r.w.q:ZMod (r.w.q^N))^(N-1))
      (normDistribution (r.l:ZMod (r.w.q^N)) c) := by
  rw [ha,hc]
  have hmul : (r.w.q:ZMod (r.w.q^N))^e*(u:ZMod (r.w.q^N)) * ((r.w.q:ZMod (r.w.q^N))^j*(v:ZMod (r.w.q^N))) =
      (r.w.q:ZMod (r.w.q^N))^(e+j)*(↑(u*v):ZMod (r.w.q^N)) := by simp [pow_add]; ring
  rw [hmul,weighted_plane_contrast r hr hv hp N (e+j) hj (u*v),weighted_plane_contrast r hr hv hp N j (by omega) v]
  rw [show N-j=(N-(e+j))+e by omega,pow_add (-(r.w.q:ℤ)),he.neg_pow]
  rw [show 2*(e+j)=2*e+2*j by omega,pow_add,show 2*e=e+e by omega,pow_add]
  ring

theorem fin_plane_sign (r : TraceWitness) (hr : r∈traceWitnesses) (hv : traceWitnessValid r)
    (hp : r.w.q.Prime) (N e m : ℕ) (hN : 0<N) (he : Odd e) (hm : Odd m)
    [NeZero (r.w.q^N)] (a : ZMod (r.w.q^N)) (u : (ZMod (r.w.q^N))ˣ)
    (ha : a=(r.w.q:ZMod (r.w.q^N))^e*u)
    (c : Fin m→ZMod (r.w.q^N)) (j : Fin m→ℕ) (v : Fin m→(ZMod (r.w.q^N))ˣ)
    (hc : ∀ i,c i=(r.w.q:ZMod (r.w.q^N))^(j i)*v i)
    (hj : ∀ i,e+j i<N) :
    let q := fun x : Fin m→ZMod (r.w.q^N)×ZMod (r.w.q^N)=>∑ i,c i*normQuad (r.l:ZMod (r.w.q^N)) (x i)
    let h := (r.w.q:ZMod (r.w.q^N))^(N-1)
    sumContrast q h≠0 ∧ sumContrast (fun x=>a*q x) h= -((r.w.q:ℤ)^(e*m))*sumContrast q h := by
  classical
  dsimp only
  rw [sumContrast_distribution,fin_plane_product r hr hv hp N hN m c]
  constructor
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [hc i,weighted_plane_contrast r hr hv hp N (j i) (by have := hj i; omega) (v i)]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr (by exact_mod_cast hp.ne_zero)))
  · have hsum (x : Fin m→ZMod (r.w.q^N)×ZMod (r.w.q^N)) :
        a*(∑ i,c i*normQuad (r.l:ZMod (r.w.q^N)) (x i)) =
          ∑ i,(a*c i)*normQuad (r.l:ZMod (r.w.q^N)) (x i) := by
      rw [Finset.mul_sum]
      simp_rw [mul_assoc]
    simp_rw [hsum]
    rw [sumContrast_distribution,fin_plane_product r hr hv hp N hN m (fun i=>a*c i)]
    simp_rw [weighted_plane_flip r hr hv hp N e _ (hj _) he u (v _) a (c _) ha (hc _)]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hm.neg_pow,←pow_mul]

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.distribution_sum_prod
#print axioms SymconfGeneral.FiniteTrace.fin_plane_product
#print axioms SymconfGeneral.FiniteTrace.weighted_plane_flip
#print axioms SymconfGeneral.FiniteTrace.fin_plane_sign

