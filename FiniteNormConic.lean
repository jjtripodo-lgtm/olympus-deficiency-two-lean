module
public import FiniteNormResidue

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators
section RingNorm
variable {F : Type*} [CommRing F]
def normMul (l : F) (x y : F×F) : F×F :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-l*x.2*y.2)
def normConj (l : F) (x : F×F) : F×F :=
  (x.1-l*x.2,-x.2)

theorem normMul_composition (l : F) (x y : F×F) :
    normQuad l (normMul l x y)=normQuad l x*normQuad l y := by
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  simp [normQuad,normMul]
  ring

theorem normMul_assoc (l : F) (x y z : F×F) :
    normMul l (normMul l x y) z=normMul l x (normMul l y z) := by
  ext <;> simp [normMul] <;> ring

theorem normMul_conj (l : F) (x : F×F) :
    normMul l x (normConj l x)=(normQuad l x,0) := by
  ext <;> simp [normMul,normConj,normQuad] <;> ring

theorem normMul_comm (l : F) (x y : F×F) : normMul l x y=normMul l y x := by
  ext <;> simp [normMul] <;> ring

end RingNorm

section Conic
variable {F : Type*} [Field F]
def conicDir : Option F → F×F
| none => (0,1)
| some m => (1,m)

def polarBase (l : F) (w : F×F) : F := 2*w.1-l*w.2
def conicScale (l : F) (d : Option F) : F := -polarBase l (conicDir d)/normQuad l (conicDir d)
def conicPoint (l : F) (d : Option F) : F×F :=
  (1+conicScale l d*(conicDir d).1,conicScale l d*(conicDir d).2)

theorem conicDir_ne_zero (d : Option F) : conicDir d≠0 := by cases d <;> simp [conicDir]

theorem conic_line (l t : F) (w : F×F) :
    normQuad l (1+t*w.1,t*w.2)=1+t*polarBase l w+t^2*normQuad l w := by
  simp [normQuad,polarBase]
  ring

theorem conicPoint_norm (l : F) (ha : ∀ x : F×F, normQuad l x=0 → x=0) (d : Option F) :
    normQuad l (conicPoint l d)=1 := by
  have hn : normQuad l (conicDir d)≠0 := fun h=>conicDir_ne_zero d (ha _ h)
  unfold conicPoint
  rw [conic_line]
  unfold conicScale
  field_simp
  ring

theorem conicScale_zero_iff (l : F) (ha : ∀ x : F×F, normQuad l x=0 → x=0) (d : Option F) :
    conicScale l d=0 ↔ polarBase l (conicDir d)=0 := by
  have hn : normQuad l (conicDir d)≠0 := fun h=>conicDir_ne_zero d (ha _ h)
  simp [conicScale,hn]

theorem conic_tangent_unique (l : F) (hn : (2:F)≠0 ∨ l≠0) (d e : Option F)
    (hd : polarBase l (conicDir d)=0) (he : polarBase l (conicDir e)=0) : d=e := by
  cases d <;> cases e <;> simp [polarBase,conicDir] at hd he ⊢
  · subst l
    exact False.elim ((hn.resolve_right (by simp)) (by simpa using he))
  · subst l
    exact False.elim ((hn.resolve_right (by simp)) (by simpa using hd))
  · rename_i m n
    have hl : l≠0 := by
      intro hz
      subst l
      exact (hn.resolve_right (by simp)) (by simpa using hd)
    apply mul_left_cancel₀ hl
    linear_combination he-hd

theorem conicPoint_base_iff (l : F) (d : Option F) :
    conicPoint l d=(1,0) ↔ conicScale l d=0 := by
  constructor
  · intro h
    cases d
    · simpa [conicPoint,conicDir] using congrArg Prod.snd h
    · simpa [conicPoint,conicDir] using congrArg Prod.fst h
  · intro h
    simp [conicPoint,h]

theorem conicPoint_injective (l : F) (ha : ∀ x : F×F, normQuad l x=0 → x=0)
    (hn : (2:F)≠0 ∨ l≠0) : Function.Injective (conicPoint l) := by
  intro d e he
  by_cases hb : conicScale l d=0
  · have hc : conicScale l e=0 := (conicPoint_base_iff l e).mp (he.symm.trans ((conicPoint_base_iff l d).mpr hb))
    exact conic_tangent_unique l hn _ _ ((conicScale_zero_iff l ha d).mp hb) ((conicScale_zero_iff l ha e).mp hc)
  · have hc : conicScale l e≠0 := by
      intro h
      exact hb ((conicPoint_base_iff l d).mp (he.trans ((conicPoint_base_iff l e).mpr h)))
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    cases d <;> cases e <;> simp [conicPoint,conicDir] at h1 h2 ⊢
    · exact hc h1
    · exact hb h1
    · rename_i m n
      rw [←h1] at h2
      exact mul_left_cancel₀ hb h2

theorem conicPoint_surjective (l : F) (ha : ∀ x : F×F, normQuad l x=0 → x=0)
    (_hn : (2:F)≠0 ∨ l≠0) (x : F×F) (hx : normQuad l x=1) :
    ∃ d : Option F, conicPoint l d=x := by
  by_cases hb : x=(1,0)
  · subst x
    by_cases hl : l=0
    · refine ⟨none,(conicPoint_base_iff l none).mpr ((conicScale_zero_iff l ha none).mpr ?_)⟩
      simp [polarBase,conicDir,hl]
    · refine ⟨some (2/l),(conicPoint_base_iff l _).mpr ((conicScale_zero_iff l ha _).mpr ?_)⟩
      simp [polarBase,conicDir]
      field_simp
      ring
  · classical
    let d : Option F := if x.1=1 then none else some (x.2/(x.1-1))
    let t : F := if x.1=1 then x.2 else x.1-1
    classical
    have ht : t≠0 := by
      by_cases h : x.1=1
      · intro hz
        exact hb (Prod.ext h (by simpa [t,h] using hz))
      · simp [t,h,sub_ne_zero]
    have hrep : x=(1+t*(conicDir d).1,t*(conicDir d).2) := by
      by_cases h : x.1=1
      · ext <;> simp [d,t,h,conicDir]
      · have hne : x.1-1≠0 := sub_ne_zero.mpr h
        ext <;> simp [d,t,h,conicDir]
        field_simp
    have hnq : normQuad l (conicDir d)≠0 := fun h=>conicDir_ne_zero d (ha _ h)
    have he : t*polarBase l (conicDir d)+t^2*normQuad l (conicDir d)=0 := by
      rw [hrep,conic_line] at hx
      linear_combination hx
    have hs : polarBase l (conicDir d)+t*normQuad l (conicDir d)=0 := by
      apply (mul_left_cancel₀ ht)
      calc
        t*(polarBase l (conicDir d)+t*normQuad l (conicDir d))=t*polarBase l (conicDir d)+t^2*normQuad l (conicDir d) := by ring
        _=0:=he
        _=t*0:=by ring
    have hscale : conicScale l d=t := by
      unfold conicScale
      apply (div_eq_iff hnq).mpr
      linear_combination -hs
    exact ⟨d,by unfold conicPoint; rw [hscale]; exact hrep.symm⟩

noncomputable def normOneEquiv (l : F) (ha : ∀ x : F×F, normQuad l x=0 → x=0)
    (hn : (2:F)≠0 ∨ l≠0) : Option F ≃ {x : F×F // normQuad l x=1} :=
  Equiv.ofBijective (fun d=>⟨conicPoint l d,conicPoint_norm l ha d⟩)
    ⟨fun _ _ h=>conicPoint_injective l ha hn (congrArg Subtype.val h),
      fun x=>by obtain ⟨d,he⟩ := conicPoint_surjective l ha hn x.val x.property
                exact ⟨d,Subtype.ext he⟩⟩
theorem normMul_left_inverse (l : F) (x : F×F) (hx : normQuad l x≠0) (y : F×F) :
    normMul l ((normQuad l x)⁻¹ • normConj l x) (normMul l x y)=y := by
  rw [←normMul_assoc]
  have he : normMul l ((normQuad l x)⁻¹ • normConj l x) x=((1:F),0) := by
    have h : normMul l ((normQuad l x)⁻¹ • normConj l x) x=(normQuad l x)⁻¹ • normMul l (normConj l x) x := by
      ext <;> simp [normMul,smul_eq_mul] <;> ring
    rw [h,normMul_comm l (normConj l x),normMul_conj]
    ext <;> simp [smul_eq_mul,hx]
  rw [he]
  ext <;> simp [normMul]

theorem normMul_scale (l : F) (a : F) (x : F×F) :
    normQuad l (a • x)=a^2*normQuad l x := by
  simp [normQuad,smul_eq_mul]
  ring

noncomputable def normFiberEquiv (l : F) (x : F×F) (hx : normQuad l x≠0) :
    {y : F×F // normQuad l y=1} ≃ {y : F×F // normQuad l y=normQuad l x} where
  toFun y := ⟨normMul l x y.val,by simp [normMul_composition,y.property]⟩
  invFun y := ⟨normMul l ((normQuad l x)⁻¹ • normConj l x) y.val,by
    rw [normMul_composition,normMul_scale,y.property]
    have hc : normQuad l (normConj l x)=normQuad l x := by simp [normQuad,normConj]; ring
    rw [hc]
    field_simp⟩
  left_inv y := Subtype.ext (normMul_left_inverse l x hx y.val)
  right_inv y := by
    apply Subtype.ext
    change normMul l x (normMul l ((normQuad l x)⁻¹ • normConj l x) y.val)=y.val
    rw [←normMul_assoc,normMul_comm l x,normMul_assoc,normMul_left_inverse l x hx]

end Conic

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.normOneEquiv
#print axioms SymconfGeneral.FiniteTrace.normFiberEquiv

