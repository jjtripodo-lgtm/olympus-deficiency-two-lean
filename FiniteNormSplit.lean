module
public import FiniteNormUnit

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators

theorem zmod_cast_val {m n : ℕ} [NeZero m] [NeZero n] (h : m∣n) (x : ZMod n) :
    (ZMod.castHom h (ZMod m) x).val=x.val%m := by
  conv_lhs => rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast]

/-- Euclidean quotient/remainder gives a finite set bijection, regardless of
whether the two moduli are coprime. -/
def residueSplit (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)] :
    ZMod (m*n) ≃ ZMod m × ZMod n where
  toFun x := (x.val%m,x.val/m)
  invFun x := (x.1.val+m*x.2.val:ℕ)
  left_inv x := by
    have hm : 0<m := Nat.pos_of_ne_zero (NeZero.ne _)
    have h1 : x.val%m<m := Nat.mod_lt _ hm
    have h2 : x.val/m<n := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using ZMod.val_lt x)
    dsimp only
    rw [ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2,add_comm,Nat.div_add_mod,ZMod.natCast_zmod_val]
  right_inv x := by
    have hm : 0<m := Nat.pos_of_ne_zero (NeZero.ne _)
    have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne _)
    have hx : x.1.val+m*x.2.val<m*n := by
      calc
        x.1.val+m*x.2.val<m+m*x.2.val := Nat.add_lt_add_right (ZMod.val_lt x.1) _
        _=m*(x.2.val+1) := by ring
        _≤m*n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (ZMod.val_lt x.2))
    dsimp only
    rw [ZMod.val_natCast_of_lt hx]
    have hmod : (x.1.val+m*x.2.val)%m=x.1.val := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ZMod.val_lt x.1)]
    have hdiv : (x.1.val+m*x.2.val)/m=x.2.val := by
      rw [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt (ZMod.val_lt x.1),zero_add]
    rw [hmod,hdiv,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem residueSplit_fst (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)] (x : ZMod (m*n)) :
    (residueSplit m n x).1=ZMod.castHom (dvd_mul_right m n) (ZMod m) x := by
  apply ZMod.val_injective
  rw [zmod_cast_val]
  change ((x.val%m:ℕ):ZMod m).val=_
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m)))]

theorem residue_fiber_card (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m*n)] (v : ZMod m) :
    Fintype.card {x : ZMod (m*n) // ZMod.castHom (dvd_mul_right m n) (ZMod m) x=v}=n := by
  classical
  let E := residueSplit m n
  let e : {x : ZMod (m*n) // ZMod.castHom (dvd_mul_right m n) (ZMod m) x=v} ≃ ZMod n := {
    toFun x := (E x.val).2
    invFun y := ⟨E.symm (v,y),by rw [←residueSplit_fst]; change (E (E.symm (v,y))).1=v; simp⟩
    left_inv x := by
      apply Subtype.ext
      change E.symm (v,(E x.val).2)=x.val
      have h := residueSplit_fst m n x.val
      change (E x.val).1= _ at h
      rw [x.property] at h
      calc
        E.symm (v,(E x.val).2)=E.symm (E x.val) := congrArg E.symm (Prod.ext h.symm rfl)
        _=x.val := E.symm_apply_apply _
    right_inv y := by change (E (E.symm (v,y))).2=y; simp }
  rw [Fintype.card_congr e,ZMod.card]

def pairReduce (m n : ℕ) (h : m∣n) (x : ZMod n×ZMod n) : ZMod m×ZMod m :=
  (ZMod.castHom h (ZMod m) x.1,ZMod.castHom h (ZMod m) x.2)

def pairSplit (m b : ℕ) [NeZero m] [NeZero b] [NeZero (m*b)] :
    (ZMod (m*b)×ZMod (m*b)) ≃ (ZMod m×ZMod m)×(ZMod b×ZMod b) where
  toFun x := (((residueSplit m b x.1).1,(residueSplit m b x.2).1),
    ((residueSplit m b x.1).2,(residueSplit m b x.2).2))
  invFun x := ((residueSplit m b).symm (x.1.1,x.2.1),(residueSplit m b).symm (x.1.2,x.2.2))
  left_inv x := by simp
  right_inv x := by simp

theorem pairSplit_fst (m b : ℕ) [NeZero m] [NeZero b] [NeZero (m*b)] (x : ZMod (m*b)×ZMod (m*b)) :
    (pairSplit m b x).1=pairReduce m (m*b) (dvd_mul_right m b) x := by
  ext <;> simp [pairSplit,pairReduce,residueSplit_fst]

theorem pair_reduce_count (m n : ℕ) [NeZero m] [NeZero n] (h : m∣n)
    (P : ZMod m×ZMod m → Prop) [DecidablePred P] :
    Fintype.card {x : ZMod n×ZMod n // P (pairReduce m n h x)} =
      (n/m)^2*Fintype.card {y : ZMod m×ZMod m // P y} := by
  classical
  obtain ⟨b,hb⟩ := h
  subst n
  let : NeZero b := ⟨by intro h; subst b; simp at *⟩
  let E := pairSplit m b
  let e : {x : ZMod (m*b)×ZMod (m*b) // P (pairReduce m (m*b) (dvd_mul_right m b) x)} ≃
    {y : ZMod m×ZMod m // P y} × (ZMod b×ZMod b) :=
      { toFun := fun x=> (⟨(E x.val).1,by rw [pairSplit_fst]; exact x.property⟩,(E x.val).2)
        invFun := fun y=>⟨E.symm (y.1.val,y.2),by rw [←pairSplit_fst]; change P (E (E.symm (y.1.val,y.2))).1; simpa using y.1.property⟩
        left_inv := fun x=>Subtype.ext (E.symm_apply_apply _)
        right_inv := fun y=>by
          ext
          · change (E (E.symm (y.1.val,y.2))).1.1=y.1.val.1
            simp
          · change (E (E.symm (y.1.val,y.2))).1.2=y.1.val.2
            simp
          · change (E (E.symm (y.1.val,y.2))).2.1=y.2.1
            simp
          · change (E (E.symm (y.1.val,y.2))).2.2=y.2.2
            simp }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,ZMod.card,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne m)),pow_two,mul_comm]

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.residueSplit_fst
#print axioms SymconfGeneral.FiniteTrace.residue_fiber_card
#print axioms SymconfGeneral.FiniteTrace.pair_reduce_count

