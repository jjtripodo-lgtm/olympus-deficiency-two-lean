module
public import FiniteNormSplit

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators

theorem norm_reduce (m n : ℕ) (h : m∣n) (l : ℤ) (x : ZMod n×ZMod n) :
    ZMod.castHom h (ZMod m) (normQuad (l:ZMod n) x) =
      normQuad (l:ZMod m) (pairReduce m n h x) := by
  simp [normQuad,pairReduce,map_add,map_sub,map_mul,map_pow,map_intCast]

theorem mul_eq_iff_reduce_eq (m b : ℕ) [NeZero m] [NeZero b] [NeZero (m*b)]
    (x y : ZMod (m*b)) :
    (b:ZMod (m*b))*x=(b:ZMod (m*b))*y ↔
      ZMod.castHom (dvd_mul_right m b) (ZMod m) x=ZMod.castHom (dvd_mul_right m b) (ZMod m) y := by
  let X : ℤ := x.val
  let Y : ℤ := y.val
  have hx : (X:ZMod (m*b))=x := by simp [X]
  have hy : (Y:ZMod (m*b))=y := by simp [Y]
  rw [←hx,←hy,map_intCast,map_intCast,←sub_eq_zero,←mul_sub,
      ←Int.cast_natCast b,←Int.cast_sub,←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    have hb : (b:ℤ)≠0 := by exact_mod_cast NeZero.ne b
    apply mul_left_cancel₀ hb
    linear_combination hz
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hz]
    ring

theorem normDistribution_reduce (m b : ℕ) [NeZero m] [NeZero b] [NeZero (m*b)]
    (l : ℤ) (c : ZMod (m*b)) (v : ZMod m) :
    normDistribution (l:ZMod (m*b)) ((b:ZMod (m*b))*c) ((b:ZMod (m*b))*(v.val:ZMod (m*b)))=
      (b:ℤ)^2*normDistribution (l:ZMod m) (ZMod.castHom (dvd_mul_right m b) (ZMod m) c) v := by
  classical
  have he (x : ZMod (m*b)×ZMod (m*b)) : (b:ZMod (m*b))*c*normQuad (l:ZMod (m*b)) x=(b:ZMod (m*b))*(v.val:ZMod (m*b)) ↔
      ZMod.castHom (dvd_mul_right m b) (ZMod m) c * normQuad (l:ZMod m) (pairReduce m (m*b) (dvd_mul_right m b) x)=v := by
    rw [mul_assoc,mul_eq_iff_reduce_eq,map_mul,norm_reduce,map_natCast,ZMod.natCast_zmod_val]
  let E : {x : ZMod (m*b)×ZMod (m*b) // (b:ZMod (m*b))*c*normQuad (l:ZMod (m*b)) x=(b:ZMod (m*b))*(v.val:ZMod (m*b))} ≃
      {x : ZMod (m*b)×ZMod (m*b) // ZMod.castHom (dvd_mul_right m b) (ZMod m) c * normQuad (l:ZMod m) (pairReduce m (m*b) (dvd_mul_right m b) x)=v} :=
    (Equiv.refl _).subtypeEquiv (fun x=>he x)
  unfold normDistribution
  rw [Fintype.card_congr E,pair_reduce_count m (m*b) (dvd_mul_right m b) (fun y=>ZMod.castHom (dvd_mul_right m b) (ZMod m) c * normQuad (l:ZMod m) y=v)]
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne m))]
  push_cast
  rfl
/-- Restrict the high-modulus pair to those whose residue mod p is zero.
The remaining coordinate pair is obtained by dividing both entries by p. -/
def divisiblePair (p b : ℕ) [NeZero p] [NeZero b] [NeZero (p*b)] :
    {x : ZMod (p*b)×ZMod (p*b) // pairReduce p (p*b) (dvd_mul_right p b) x=0} ≃
    ZMod b×ZMod b :=
  let E := pairSplit p b
  { toFun := fun x=>(E x.val).2
    invFun := fun y=>⟨E.symm (0,y),by rw [←pairSplit_fst]; change (E (E.symm (0,y))).1=0; simp⟩
    left_inv := fun x=>by
      apply Subtype.ext
      change E.symm (0,(E x.val).2)=x.val
      have h := pairSplit_fst p b x.val
      change (E x.val).1=_ at h
      rw [x.property] at h
      calc
        E.symm (0,(E x.val).2)=E.symm (E x.val) := congrArg E.symm (Prod.ext h.symm rfl)
        _=x.val := E.symm_apply_apply _
    right_inv := fun y=>by change (E (E.symm (0,y))).2=y; simp }

theorem divisiblePair_symm_val (p b : ℕ) [NeZero p] [NeZero b] [NeZero (p*b)]
    (x : ZMod b×ZMod b) :
    ((divisiblePair p b).symm x).val =
      ((p:ZMod (p*b))*x.1.val,(p:ZMod (p*b))*x.2.val) := by
  change ((residueSplit p b).symm (0,x.1),(residueSplit p b).symm (0,x.2))=_
  ext <;> simp [residueSplit]

theorem divisiblePair_norm (p b : ℕ) [NeZero p] [NeZero b] [NeZero (p*b)] (l : ℤ) (x : ZMod b×ZMod b) :
    normQuad (l:ZMod (p*b)) ((divisiblePair p b).symm x).val =
      (p:ZMod (p*b))^2 * normQuad (l:ZMod (p*b)) ((x.1.val:ZMod (p*b)),(x.2.val:ZMod (p*b))) := by
  rw [divisiblePair_symm_val]
  simp [normQuad]
  ring

theorem norm_residue_zero_iff (p b : ℕ) [NeZero p] [NeZero b] [NeZero (p*b)] (l : ℤ)
    (ha : ∀ x : ZMod p×ZMod p, normQuad (l:ZMod p) x=0→x=0)
    (x : ZMod (p*b)×ZMod (p*b)) :
    ZMod.castHom (dvd_mul_right p b) (ZMod p) (normQuad (l:ZMod (p*b)) x)=0 ↔
      pairReduce p (p*b) (dvd_mul_right p b) x=0 := by
  rw [norm_reduce]
  exact ⟨ha _,fun h=>by rw [h]; simp [normQuad]⟩

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.normDistribution_reduce
#print axioms SymconfGeneral.FiniteTrace.divisiblePair_norm

