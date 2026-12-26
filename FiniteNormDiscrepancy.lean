module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteNorm
open scoped BigOperators

section convolution
variable {R : Type*} [AddCommGroup R] [Fintype R] [DecidableEq R]

def contrast (h : R) (f : R→ℤ) : ℤ := f 0-f h

def convolution (f g : R→ℤ) (a : R) : ℤ := ∑ x,f x*g (a-x)

/-- Integer-only primitive contrast multiplication. The displayed
shift-invariance hypotheses follow from the unit-orbits at the top
prime-power residue layer; no complex characters are required. -/
theorem contrast_convolution (h : R) (hh : h≠0) (f g : R→ℤ)
    (hneg : g (-h)=g h)
    (hshift : ∀ x, x≠0 → x≠h → g (-x)=g (h-x)) :
    contrast h (convolution f g)=contrast h f*contrast h g := by
  classical
  unfold contrast convolution
  rw [←Finset.sum_sub_distrib]
  have he (x : R) :
      f x*g (0-x)-f x*g (h-x) =
        (if x=0 then f 0*(g 0-g h) else 0) +
        (if x=h then f h*(g h-g 0) else 0) := by
    by_cases hx : x=0
    · subst x
      simp [hh.symm]
      ring
    · by_cases hx' : x=h
      · subst x
        simp [hh,hneg]
        ring
      · simp [hx,hx',hshift x hx hx']
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp
  ring
end convolution

section cancellation
variable {M R : Type*} [AddCommGroup M] [Fintype M] [DecidableEq M]
    [AddCommGroup R] [DecidableEq R]

def fiberCount (q : M→R) (a : R) : ℕ := (Finset.univ.filter (fun x=>q x=a)).card

def pointContrast (h a : R) : ℤ := (if a=0 then 1 else 0)-(if a=h then 1 else 0)

def sumContrast (q : M→R) (h : R) : ℤ := ∑ x,pointContrast h (q x)

theorem sumContrast_eq_count (q : M→R) (h : R) :
    sumContrast q h=(fiberCount q 0:ℤ)-fiberCount q h := by
  unfold sumContrast pointContrast fiberCount
  rw [Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter]
  simp

/-- Sum invariance under translation of finite additive group. -/
theorem sum_translate {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (f : G→ℤ) :
    (∑ x, f (x+a))=∑ x,f x := by
  exact Equiv.sum_comp (Equiv.addRight a) f

/-- If each outside small coset has a translation sending the zero
fiber to the top-layer fiber, its signed count vanishes. All sums are
integers, not numerical Fourier amplitudes. -/
theorem outside_contrast_zero (B : M→+M) (H : AddSubgroup M) [Fintype H]
    (hHL : H≤B.range) (q : M→R) (h : R)
    (htrans : ∀ y : M, y∉B.range →
      ∃ z : H, ∀ x : H, q (y+((x+z : H):M))=q (y+(x:M))+h) :
    (∑ y : M, if y∈B.range then 0 else pointContrast h (q y))=0 := by
  classical
  let f (y : M) : ℤ := if y∈B.range then 0 else pointContrast h (q y)
  change (∑ y,f y)=0
  have hm (y : M) (z : H) : y+(z:M)∈B.range ↔ y∈B.range := by
    constructor
    · intro hy
      have he := B.range.sub_mem hy (hHL z.property)
      simpa using he
    · intro hy
      exact B.range.add_mem hy (hHL z.property)
  have hf (y : M) : (∑ z : H,f (y+(z:M)))=0 := by
    by_cases hy : y∈B.range
    · apply Finset.sum_eq_zero
      intro z _
      unfold f
      rw [ite_eq_left ((hm y z).mpr hy)]
    · have he (z : H) : f (y+(z:M))=pointContrast h (q (y+(z:M))) := by
        unfold f
        rw [ite_eq_right (fun hh => hy ((hm y z).mp hh))]
      simp_rw [he]
      unfold pointContrast
      rw [Finset.sum_sub_distrib]
      obtain ⟨z,hz⟩ := htrans y hy
      have hs := sum_translate z (fun x : H => if q (y+(x:M))=h then (1:ℤ) else 0)
      change (∑ x : H, if q (y+((x+z : H):M))=h then (1:ℤ) else 0)=_ at hs
      simp_rw [hz] at hs
      have hiff (x : H) : q (y+(x:M))+h=h ↔ q (y+(x:M))=0 := by
        constructor
        · intro hh
          exact add_right_cancel (hh.trans (zero_add h).symm)
        · intro hh
          rw [hh,zero_add]
      simp_rw [hiff] at hs
      exact sub_eq_zero.mpr hs
  have hsum : (∑ y : M, ∑ z : H,f (y+(z:M)))=0 := by simp [hf]
  rw [Finset.sum_comm] at hsum
  have hfix (z : H) : (∑ y : M,f (y+(z:M)))=∑ y,f y := sum_translate _ _
  simp_rw [hfix] at hsum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hcard : (Fintype.card H:ℤ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  exact (mul_eq_zero.mp hsum).resolve_left hcard

/-- Positive ratio from actual image counts, expressed without Smith
form or explicit kernel cardinality. -/
theorem image_contrast_ratio (B : M→+M) [Fintype B.range] (H : AddSubgroup M) [Fintype H]
    (hHL : H≤B.range) (q : M→R) (h : R)
    (htrans : ∀ y : M, y∉B.range →
      ∃ z : H, ∀ x : H, q (y+((x+z : H):M))=q (y+(x:M))+h) :
    (Fintype.card M:ℤ)*sumContrast q h =
      (Fintype.card B.range:ℤ)*sumContrast (q ∘ B) h := by
  classical
  let f (y : M) := pointContrast h (q y)
  have hz := outside_contrast_zero B H hHL q h htrans
  change (∑ y, if y∈B.range then 0 else f y)=0 at hz
  have hpart : (∑ y : M,f y) = ∑ y : B.range, f y.val := by
    have he (y : M) : f y=(if y∈B.range then f y else 0)+(if y∈B.range then 0 else f y) := by
      split_ifs <;> simp
    rw [show (∑ y : M,f y) = ∑ y : M,((if y∈B.range then f y else 0)+(if y∈B.range then 0 else f y)) from Finset.sum_congr rfl (fun y _=>he y)]
    rw [Finset.sum_add_distrib,hz,add_zero,←Finset.sum_filter]
    exact Finset.sum_subtype (p:=fun y : M=>y∈B.range) (Finset.univ.filter (fun y=>y∈B.range))
      (fun y=>by rw [Finset.mem_filter]; simp only [Finset.mem_univ,true_and]) f
  have hshift (x : M) : (∑ y : B.range,f (y.val+B x))=∑ y : B.range,f y.val := by
    let z : B.range := ⟨B x,⟨x,rfl⟩⟩
    exact sum_translate z (fun y : B.range=>f y.val)
  have hshift' (y : B.range) : (∑ x : M,f (y.val+B x))=∑ x : M,f (B x) := by
    obtain ⟨z,hz⟩ := y.property
    rw [←hz]
    have he (x : M) : f (B z+B x)=f (B (x+z)) := by rw [map_add,add_comm (B x)]
    simp_rw [he]
    exact sum_translate z (fun x=>f (B x))
  change (Fintype.card M:ℤ)*(∑ y : M,f y)=(Fintype.card B.range:ℤ)*(∑ x : M,f (B x))
  rw [hpart]
  calc
    _ = ∑ x : M,∑ y : B.range,f (y.val+B x) := by simp_rw [hshift]; simp
    _ = ∑ y : B.range,∑ x : M,f (y.val+B x) := Finset.sum_comm
    _ = _ := by simp_rw [hshift']; simp

/-- A nonzero signed contrast cannot reverse sign under the integral
image ratio. The multiplier may be any positive integer. -/
theorem contrast_sign_obstruction (B : M→+M) [Fintype B.range] (H : AddSubgroup M) [Fintype H]
    (hHL : H≤B.range) (q : M→R) (h : R)
    (htrans : ∀ y : M, y∉B.range →
      ∃ z : H, ∀ x : H, q (y+((x+z : H):M))=q (y+(x:M))+h)
    (c : ℕ) (hc : 0<c) (hn : sumContrast q h≠0)
    (hflip : sumContrast (q ∘ B) h=-(c:ℤ)*sumContrast q h) : False := by
  have hr := image_contrast_ratio B H hHL q h htrans
  rw [hflip] at hr
  have he : ((Fintype.card M:ℤ)+(c:ℤ)*(Fintype.card B.range:ℤ))*sumContrast q h=0 := by linarith
  have hpos : (0:ℤ)<(Fintype.card M:ℤ) := by exact_mod_cast Fintype.card_pos
  have hnr : 0≤(Fintype.card B.range:ℤ) := by positivity
  have hnc : 0≤(c:ℤ) := by positivity
  have he' : 0<(Fintype.card M:ℤ)+(c:ℤ)*(Fintype.card B.range:ℤ) :=
    add_pos_of_pos_of_nonneg hpos (mul_nonneg hnc hnr)
  exact hn ((mul_eq_zero.mp he).resolve_left (ne_of_gt he'))
end cancellation

end SymconfGeneral.FiniteNorm
#print axioms SymconfGeneral.FiniteNorm.contrast_convolution
#print axioms SymconfGeneral.FiniteNorm.outside_contrast_zero
#print axioms SymconfGeneral.FiniteNorm.image_contrast_ratio
#print axioms SymconfGeneral.FiniteNorm.contrast_sign_obstruction

