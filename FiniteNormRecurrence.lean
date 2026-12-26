module
public import FiniteNormScale

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators

theorem mul_eq_iff_reduce_eq_of_eq (m b n : ℕ) (h : n=m*b) [NeZero m] [NeZero b] [NeZero n]
    (x y : ZMod n) :
    (b:ZMod n)*x=(b:ZMod n)*y ↔
      ZMod.castHom (show m∣n from ⟨b,h⟩) (ZMod m) x=ZMod.castHom (show m∣n from ⟨b,h⟩) (ZMod m) y := by
  subst n
  exact mul_eq_iff_reduce_eq m b x y

theorem unscaled_count_step (p m : ℕ) [NeZero p] [NeZero m] [NeZero (m*p)] [NeZero (p*(m*p))]
    (l : ℤ) (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0)
    (v : ZMod m) :
    normDistribution (l:ZMod (p*(m*p))) 1 ((p:ZMod (p*(m*p)))^2*v.val) =
       (p:ℤ)^2 * normDistribution (l:ZMod m) 1 v := by
  classical
  let b := m*p
  let n := p*b
  let hmb : m∣b := dvd_mul_right m p
  let hpb : p∣n := dvd_mul_right p b
  have hn : n=m*p^2 := by unfold n b; ring
  let hmn : m∣n := ⟨p^2,hn⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  let E := divisiblePair p b
  have hdiv (x : ZMod n×ZMod n) (hx : normQuad (l:ZMod n) x=(p:ZMod n)^2*v.val) :
      pairReduce p n hpb x=0 := by
    apply (norm_residue_zero_iff p b l ha x).mp
    rw [hx,map_mul,map_pow,map_natCast,map_natCast,ZMod.natCast_self,zero_pow (by decide),zero_mul]
  have he (y : ZMod b×ZMod b) :
      normQuad (l:ZMod n) (E.symm y).val=(p:ZMod n)^2*v.val ↔
        normQuad (l:ZMod m) (pairReduce m b hmb y)=v := by
    change normQuad (l:ZMod (p*b)) ((divisiblePair p b).symm y).val= _ ↔ _
    rw [divisiblePair_norm]
    rw [←Nat.cast_pow]
    rw [mul_eq_iff_reduce_eq_of_eq m (p^2) n hn,norm_reduce]
    have hp : pairReduce m n hmn ((y.1.val:ZMod n),(y.2.val:ZMod n))=pairReduce m b hmb y := by
      apply Prod.ext
      · change ZMod.castHom hmn (ZMod m) (y.1.val:ZMod n)=ZMod.castHom hmb (ZMod m) y.1
        rw [map_natCast,←congrArg (ZMod.castHom hmb (ZMod m)) (ZMod.natCast_zmod_val y.1),map_natCast]
      · change ZMod.castHom hmn (ZMod m) (y.2.val:ZMod n)=ZMod.castHom hmb (ZMod m) y.2
        rw [map_natCast,←congrArg (ZMod.castHom hmb (ZMod m)) (ZMod.natCast_zmod_val y.2),map_natCast]
    rw [hp,map_natCast,ZMod.natCast_zmod_val]
  let e : {x : ZMod n×ZMod n // normQuad (l:ZMod n) x=(p:ZMod n)^2*v.val} ≃
    {y : ZMod b×ZMod b // normQuad (l:ZMod m) (pairReduce m b hmb y)=v} :=
    { toFun := fun x=>⟨E ⟨x.val,hdiv _ x.property⟩,(he _).mp (by rw [E.symm_apply_apply]; exact x.property)⟩
      invFun := fun y=>⟨(E.symm y.val).val,(he _).mpr y.property⟩
      left_inv := fun x=>by
        apply Subtype.ext
        change (E.symm (E ⟨x.val,hdiv x.val x.property⟩)).val=x.val
        rw [E.symm_apply_apply]
      right_inv := fun y=>by
        apply Subtype.ext
        exact E.apply_symm_apply _ }
  unfold normDistribution
  simp only [one_mul]
  change (Fintype.card {x : ZMod n×ZMod n // normQuad (l:ZMod n) x=(p:ZMod n)^2*v.val}:ℤ)=_
  rw [Fintype.card_congr e,pair_reduce_count m b hmb (fun y=>normQuad (l:ZMod m) y=v)]
  change (↑((m*p/m)^2*Fintype.card {y : ZMod m×ZMod m // normQuad (l:ZMod m) y=v}):ℤ)=_
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne m))]
  push_cast
  rfl

noncomputable def plainNormCount (m : ℕ) [NeZero m] (l : ℤ) (v : ℕ) : ℤ :=
  normDistribution (l:ZMod m) 1 (v:ZMod m)

theorem plain_count_step (p m : ℕ) [NeZero p] [NeZero m] (l : ℤ)
    (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0)
    (v : ℕ) (hv : v<m) :
    plainNormCount (m*p^2) l (p^2*v)=(p:ℤ)^2*plainNormCount m l v := by
  let : NeZero (m*p) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let : NeZero (p*(m*p)) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have h := unscaled_count_step p m l ha (v:ZMod m)
  rw [ZMod.val_natCast_of_lt hv,←Nat.cast_pow,←Nat.cast_mul] at h
  change plainNormCount (p*(m*p)) l (p^2*v)=_ at h
  convert h using 1 <;> first | rfl | ring

theorem normCount_zero_prime (p : ℕ) [NeZero p] (l : ℤ)
    (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0) :
    plainNormCount p l 0=1 := by
  unfold plainNormCount normDistribution
  simp only [Nat.cast_zero,one_mul]
  have e : {x : ZMod p×ZMod p // normQuad (l:ZMod p) x=0} ≃ PUnit.{1} :=
    { toFun := fun _=>PUnit.unit
      invFun := fun _=>⟨0,by simp [normQuad]⟩
      left_inv := fun x=>Subtype.ext (ha x.val x.property).symm
      right_inv := fun x=>by cases x; rfl }
  rw [Fintype.card_congr e]
  simp

theorem normCount_one_prime (p : ℕ) (hp : p.Prime) (l : ℤ)
    (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0)
    (hn : (2:ZMod p)≠0 ∨ (l:ZMod p)≠0) :
    let : NeZero p := ⟨hp.ne_zero⟩
    plainNormCount p l 1=p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  change plainNormCount p l 1=_
  unfold plainNormCount normDistribution
  simp only [Nat.cast_one,one_mul]
  rw [norm_fiber_card (l:ZMod p) ha hn 1 one_ne_zero,ZMod.card]
  push_cast
  rfl

theorem normCount_zero_unitMod (l : ℤ) : plainNormCount 1 l 0=1 := by
  unfold plainNormCount normDistribution
  simp only [Nat.cast_zero,one_mul]
  have e : {x : ZMod 1×ZMod 1 // normQuad (l:ZMod 1) x=0} ≃ PUnit.{1} :=
    { toFun := fun _=>PUnit.unit
      invFun := fun _=>⟨0,by simp [normQuad]⟩
      left_inv := fun x=>Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun x=>by cases x; rfl }
  rw [Fintype.card_congr e]
  simp

theorem normCount_top_square (p : ℕ) (hp : p.Prime) (l : ℤ)
    (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0) :
    let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    plainNormCount (p^2) l p=0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p*p) := ⟨mul_ne_zero hp.ne_zero hp.ne_zero⟩
  have he : plainNormCount (p*p) l p=0 := by
    unfold plainNormCount normDistribution
    simp only [one_mul]
    have hn (x : ZMod (p*p)×ZMod (p*p)) (hx : normQuad (l:ZMod (p*p)) x=(p:ZMod (p*p))) : False := by
      have hdiv : pairReduce p (p*p) (dvd_mul_right p p) x=0 := by
        apply (norm_residue_zero_iff p p l ha x).mp
        rw [hx,map_natCast,ZMod.natCast_self]
      let E := divisiblePair p p
      have hnorm := divisiblePair_norm p p l (E ⟨x,hdiv⟩)
      change normQuad (l:ZMod (p*p)) (E.symm (E ⟨x,hdiv⟩)).val=_ at hnorm
      rw [E.symm_apply_apply,hx] at hnorm
      have hz : (p:ZMod (p*p))^2=0 := by rw [pow_two,←Nat.cast_mul,ZMod.natCast_self]
      rw [hz,zero_mul] at hnorm
      have hd := (ZMod.natCast_eq_zero_iff p (p*p)).mp hnorm
      have hle := Nat.le_of_dvd hp.pos hd
      nlinarith [hp.one_lt]
    have : IsEmpty {x : ZMod (p*p)×ZMod (p*p) // normQuad (l:ZMod (p*p)) x=(p:ZMod (p*p))} :=
      ⟨fun x=>hn x.val x.property⟩
    rw [Fintype.card_eq_zero]
    rfl
  simpa [pow_two] using he

noncomputable def plainContrast (p N : ℕ) [NeZero (p^N)] (l : ℤ) : ℤ :=
  plainNormCount (p^N) l 0 - plainNormCount (p^N) l (p^(N-1))

theorem plainContrast_one (p : ℕ) (hp : p.Prime) (l : ℤ)
    (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0)
    (hn : (2:ZMod p)≠0 ∨ (l:ZMod p)≠0) :
    let : NeZero (p^1) := ⟨pow_ne_zero _ hp.ne_zero⟩
    plainContrast p 1 l=-(p:ℤ) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have h : plainNormCount p l 0 - plainNormCount p l 1=-(p:ℤ) := by
    rw [normCount_zero_prime p l ha,normCount_one_prime p hp l ha hn]
    ring
  simpa [plainContrast] using h

theorem plainContrast_two (p : ℕ) (hp : p.Prime) (l : ℤ)
    (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0) :
    let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    plainContrast p 2 l=(p:ℤ)^2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hs := plain_count_step p 1 l ha 0 (by decide)
  simp only [one_mul,mul_zero,normCount_zero_unitMod,mul_one] at hs
  have htop := normCount_top_square p hp l ha
  unfold plainContrast
  simp only [show 2-1=(1:ℕ) by decide,pow_one]
  rw [hs,htop,sub_zero]

theorem plainContrast_step (p N : ℕ) (hp : p.Prime) (hN : 0<N) (l : ℤ)
    (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0) :
    let : NeZero (p^N) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let : NeZero (p^(N+2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    plainContrast p (N+2) l=(p:ℤ)^2*plainContrast p N l := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^N) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p^(N+2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h0 := plain_count_step p (p^N) l ha 0 (Nat.pow_pos hp.pos)
  have htop : p^(N-1)<p^N := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have h1 := plain_count_step p (p^N) l ha (p^(N-1)) htop
  have he : (N+2)-1=(N-1)+2 := by omega
  unfold plainContrast
  change plainNormCount (p^(N+2)) l 0-plainNormCount (p^(N+2)) l (p^(N+2-1))=_
  have h0' : plainNormCount (p^(N+2)) l 0=(p:ℤ)^2*plainNormCount (p^N) l 0 := by
    simpa only [pow_add p N 2,mul_zero] using h0
  have h1' : plainNormCount (p^(N+2)) l (p^(N+2-1))=(p:ℤ)^2*plainNormCount (p^N) l (p^(N-1)) := by
    simpa only [pow_add p N 2,he,pow_add p (N-1) 2,mul_comm (p^(N-1))] using h1
  rw [h0',h1']
  ring

theorem plainContrast_exact (p N : ℕ) (hp : p.Prime) (hN : 0<N) (l : ℤ)
    (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0)
    (hn : (2:ZMod p)≠0 ∨ (l:ZMod p)≠0) :
    let : NeZero (p^N) := ⟨pow_ne_zero _ hp.ne_zero⟩
    plainContrast p N l=(-(p:ℤ))^N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases he : N=1
    · subst N
      simpa using plainContrast_one p hp l ha hn
    by_cases he' : N=2
    · subst N
      simpa using plainContrast_two p hp l ha
    have hlt : 0<N-2 := by omega
    have hN' : N=(N-2)+2 := by omega
    have hi := ih (N-2) (by omega) hlt
    have hs := plainContrast_step p (N-2) hp hlt l ha
    let : NeZero (p^((N-2)+2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have ht : plainContrast p ((N-2)+2) l=(-(p:ℤ))^((N-2)+2) := by
      rw [hs,hi,pow_add]
      ring
    simpa only [←hN'] using ht

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.plainContrast_exact
#print axioms SymconfGeneral.FiniteTrace.unscaled_count_step
#print axioms SymconfGeneral.FiniteTrace.plainContrast_one
#print axioms SymconfGeneral.FiniteTrace.plainContrast_two
#print axioms SymconfGeneral.FiniteTrace.plainContrast_step

