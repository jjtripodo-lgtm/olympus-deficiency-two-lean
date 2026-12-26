module
public import FiniteNormProduct

@[expose] public section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators
open FiniteNorm
variable {p N m : ℕ} [NeZero (p^N)]
local notation "R" => ZMod (p^N)
local notation "M" => Fin m→R×R

def scalarSubgroup (a : R) : AddSubgroup M :=
  (show M→+M from {toFun := fun x : M=>a • x, map_zero' := by simp, map_add' := fun x y=>smul_add _ _ _}).range

theorem scalarSubgroup_mem (a : R) (x : M) :
    x∈scalarSubgroup a ↔ ∃ y : M,a • y=x := Iff.rfl

def planePoly (l : R) (c : Fin m→R) (x : M) : R :=
  ∑ i,c i*normQuad l (x i)

def deriv1 (l : R) (x : R×R) : R := 2*x.1-l*x.2
def deriv2 (l : R) (x : R×R) : R := 2*x.2-l*x.1

theorem scalar_in_range (B B' : M→ₗ[R]M) (a : R) (u : Rˣ) (e : ℕ)
    (ha : a=(p:R)^e*u) (hcomp : ∀ x,B (B' x)=a • x) :
    scalarSubgroup ((p:R)^e)≤B.toAddMonoidHom.range := by
  intro x hx
  obtain ⟨z,rfl⟩ := (scalarSubgroup_mem _ _).mp hx
  refine ⟨(↑u⁻¹:R) • B' z,?_⟩
  change B ((↑u⁻¹:R) • B' z)=_
  rw [map_smul,hcomp,smul_smul,ha]
  have he : (↑u⁻¹:R)*((p:R)^e*(u:R))=(p:R)^e := by rw [mul_comm _ ((p:R)^e*(u:R)),mul_assoc]; simp
  rw [he]

theorem scalarSubgroup_le_of_le (e s : ℕ) (hes : e≤s) :
    scalarSubgroup (m:=m) ((p:R)^s : R)≤scalarSubgroup (m:=m) ((p:R)^e : R) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (scalarSubgroup_mem _ _).mp hx
  refine (scalarSubgroup_mem _ _).mpr ⟨(p:R)^(s-e) • y,?_⟩
  rw [smul_smul,←pow_add,Nat.add_sub_of_le hes]

theorem scalarSubgroup_components (e : ℕ) (x : M) :
    x∈scalarSubgroup ((p:R)^e) ↔
      ∀ i, ((p:R)^e∣(x i).1) ∧ ((p:R)^e∣(x i).2) := by
  constructor
  · intro h i
    obtain ⟨z,rfl⟩ := (scalarSubgroup_mem _ _).mp h
    exact ⟨⟨(z i).1,rfl⟩,⟨(z i).2,rfl⟩⟩
  · intro h
    classical
    choose a ha using (fun i=>(h i).1)
    choose b hb using (fun i=>(h i).2)
    refine (scalarSubgroup_mem _ _).mpr ⟨fun i=>(a i,b i),?_⟩
    funext i
    exact Prod.ext (ha i).symm (hb i).symm

theorem outside_derivative (l : R) (hl : IsUnit (4-l^2)) (e : ℕ) (x : M)
    (hx : x∉scalarSubgroup ((p:R)^e)) :
    ∃ i, ¬((p:R)^e∣deriv1 l (x i)) ∨ ¬((p:R)^e∣deriv2 l (x i)) := by
  by_contra! h
  apply hx
  apply (scalarSubgroup_components e x).mpr
  intro i
  obtain ⟨a,ha⟩ := (h i).1
  obtain ⟨b,hb⟩ := (h i).2
  rcases hl with ⟨u,hu⟩
  have h1 : (u:R)*(x i).1=(p:R)^e*(2*a+l*b) := by
    rw [hu]
    unfold deriv1 at ha
    unfold deriv2 at hb
    linear_combination 2*ha+l*hb
  have h2 : (u:R)*(x i).2=(p:R)^e*(l*a+2*b) := by
    rw [hu]
    unfold deriv1 at ha
    unfold deriv2 at hb
    linear_combination l*ha+2*hb
  constructor
  · refine ⟨(↑u⁻¹:R)*(2*a+l*b),?_⟩
    calc
      _ = (↑u⁻¹:R)*((u:R)*(x i).1) := by simp [←mul_assoc]
      _ = _ := by rw [h1]; ring
  · refine ⟨(↑u⁻¹:R)*(l*a+2*b),?_⟩
    calc
      _ = (↑u⁻¹:R)*((u:R)*(x i).2) := by simp [←mul_assoc]
      _ = _ := by rw [h2]; ring

theorem factor_not_dvd (hp : p.Prime) (hN : 0<N) (e : ℕ) (x : R)
    (hx : ¬(p:R)^e∣x) : ∃ j<e, ∃ u : Rˣ,x=(p:R)^j*u := by
  have hn : x≠0 := fun h=>hx (by rw [h]; exact dvd_zero _)
  obtain ⟨j,hj,u,hu⟩ := pow_unit_factor hp hN x hn
  refine ⟨j,?_,u,hu⟩
  by_contra! h
  apply hx
  refine ⟨(p:R)^(j-e)*u,?_⟩
  rw [hu,←mul_assoc,←pow_add,Nat.add_sub_of_le h]

def polyPolar (l : R) (c : Fin m→R) (x y : M) : R :=
  ∑ i,c i*(deriv1 l (x i)*(y i).1+deriv2 l (x i)*(y i).2)

theorem planePoly_add (l : R) (c : Fin m→R) (x y : M) :
    planePoly l c (x+y)=planePoly l c x+planePoly l c y+polyPolar l c x y := by
  unfold planePoly polyPolar
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [normQuad,deriv1,deriv2,Pi.add_apply]
  ring

theorem planePoly_smul (l : R) (c : Fin m→R) (a : R) (x : M) :
    planePoly l c (a • x)=a^2*planePoly l c x := by
  unfold planePoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [normQuad,Pi.smul_apply,smul_eq_mul]
  ring

theorem polyPolar_smul_left (l : R) (c : Fin m→R) (a : R) (x y : M) :
    polyPolar l c (a • x) y=a*polyPolar l c x y := by
  unfold polyPolar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [deriv1,deriv2,Pi.smul_apply,smul_eq_mul]
  ring

theorem polyPolar_smul_right (l : R) (c : Fin m→R) (a : R) (x y : M) :
    polyPolar l c x (a • y)=a*polyPolar l c x y := by
  unfold polyPolar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [deriv1,deriv2,Pi.smul_apply,smul_eq_mul]
  ring

theorem polyPolar_add_left (l : R) (c : Fin m→R) (x y z : M) :
    polyPolar l c (x+y) z=polyPolar l c x z+polyPolar l c y z := by
  unfold polyPolar
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [deriv1,deriv2,Pi.add_apply]
  ring

def single1 (i : Fin m) (a : R) : M := fun k=>if k=i then (a,0) else 0
def single2 (i : Fin m) (a : R) : M := fun k=>if k=i then (0,a) else 0
theorem polar_single1 (l : R) (c : Fin m→R) (x : M) (i : Fin m) (a : R) :
    polyPolar l c x (single1 i a)=c i*deriv1 l (x i)*a := by
  unfold polyPolar
  have h (k : Fin m) : c k*(deriv1 l (x k)*(single1 i a k).1 + deriv2 l (x k)*(single1 i a k).2)=
      if k=i then c i*deriv1 l (x i)*a else 0 := by
    by_cases hk : k=i
    · subst k; simp [single1]; ring
    · simp [single1,hk]
  simp_rw [h]
  simp

theorem polar_single2 (l : R) (c : Fin m→R) (x : M) (i : Fin m) (a : R) :
    polyPolar l c x (single2 i a)=c i*deriv2 l (x i)*a := by
  unfold polyPolar
  have h (k : Fin m) : c k*(deriv1 l (x k)*(single2 i a k).1 + deriv2 l (x k)*(single2 i a k).2)=
      if k=i then c i*deriv2 l (x i)*a else 0 := by
    by_cases hk : k=i
    · subst k; simp [single2]; ring
    · simp [single2,hk]
  simp_rw [h]
  simp

theorem power_zero_ge (j : ℕ) (hj : N≤j) : (p:R)^j=0 := by
  have h : (p:R)^N=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  rw [←Nat.add_sub_of_le hj,pow_add,h,zero_mul]

theorem polar_outside_translation (hp : p.Prime) (hN : 0<N) (l : R) (hl : IsUnit (4-l^2))
    (c : Fin m→R) (j : Fin m→ℕ) (v : Fin m→Rˣ) (hc : ∀ i,c i=(p:R)^(j i)*v i)
    (e t s : ℕ) (hs : s+e+t=N) (hzero : N≤2*s) (ht : ∀ i,j i≤t)
    (y : M) (hy : y∉scalarSubgroup ((p:R)^e)) :
    ∃ z : scalarSubgroup (m:=m) ((p:R)^s), ∀ x : scalarSubgroup (m:=m) ((p:R)^s),
      planePoly l c (y+((x+z : scalarSubgroup ((p:R)^s)):M)) =
        planePoly l c (y+(x:M))+(p:R)^(N-1) := by
  obtain ⟨i,hi⟩ := outside_derivative l hl e y hy
  have han (z' : M) (hz : polyPolar l c y ((p:R)^s • z')=(p:R)^(N-1)) :
      ∃ z : scalarSubgroup (m:=m) ((p:R)^s), ∀ x : scalarSubgroup (m:=m) ((p:R)^s),
      planePoly l c (y+((x+z : scalarSubgroup ((p:R)^s)):M)) =
        planePoly l c (y+(x:M))+(p:R)^(N-1) := by
    let z : scalarSubgroup (m:=m) ((p:R)^s) := ⟨(p:R)^s • z', (scalarSubgroup_mem _ _).mpr ⟨z',rfl⟩⟩
    refine ⟨z,?_⟩
    intro x
    obtain ⟨x',hx'⟩ := (scalarSubgroup_mem _ _).mp x.property
    change planePoly l c (y+((x:M)+((p:R)^s • z')))=_
    rw [←add_assoc,planePoly_add,polyPolar_add_left,hz,←hx',planePoly_smul,polyPolar_smul_left,polyPolar_smul_right]
    have hzz : ((p:R)^s)^2=0 := by rw [←pow_mul,mul_comm]; exact power_zero_ge _ hzero
    rw [hzz,zero_mul,add_zero,←mul_assoc,←pow_add,show s+s=2*s by omega,power_zero_ge _ hzero,zero_mul,add_zero]
  rcases hi with h1|h2
  · obtain ⟨k,hk,u,hu⟩ := factor_not_dvd hp hN e (deriv1 l (y i)) h1
    let w : R := (p:R)^(e+t-1-k-j i) * (↑((v i*u)⁻¹):R)
    have hx : s+j i+k+(e+t-1-k-j i)=N-1 := by have := ht i; omega
    apply han (single1 i w)
    rw [polyPolar_smul_right,polar_single1,hc i,hu]
    unfold w
    calc
      _ = (p:R)^(s+j i+k+(e+t-1-k-j i))*((v i*u:Rˣ):R)*(↑((v i*u)⁻¹):R) := by simp only [pow_add,Units.val_mul]; ring
      _ = _ := by
        rw [hx,mul_assoc]
        change (p:R)^(N-1)*((↑(v i*u):R)*(↑((v i*u)⁻¹):R))=_
        rw [(v i*u).mul_inv,mul_one]
  · obtain ⟨k,hk,u,hu⟩ := factor_not_dvd hp hN e (deriv2 l (y i)) h2
    let w : R := (p:R)^(e+t-1-k-j i) * (↑((v i*u)⁻¹):R)
    have hx : s+j i+k+(e+t-1-k-j i)=N-1 := by have := ht i; omega
    apply han (single2 i w)
    rw [polyPolar_smul_right,polar_single2,hc i,hu]
    unfold w
    calc
      _ = (p:R)^(s+j i+k+(e+t-1-k-j i))*((v i*u:Rˣ):R)*(↑((v i*u)⁻¹):R) := by simp only [pow_add,Units.val_mul]; ring
      _ = _ := by
        rw [hx,mul_assoc]
        change (p:R)^(N-1)*((↑(v i*u):R)*(↑((v i*u)⁻¹):R))=_
        rw [(v i*u).mul_inv,mul_one]

/-- The completed finite-ring obstruction, with exactly the
weighted-plane/linear-similarity assumptions needed for incidence. -/
theorem finite_norm_similarity_impossible (r : TraceWitness) (hr : r∈traceWitnesses)
    (hv : traceWitnessValid r) (hp : r.w.q.Prime) (N e t m : ℕ)
    (hN : 2*(e+t)+1≤N) (he : Odd e) (hm : Odd m)
    [NeZero (r.w.q^N)]
    (l : ZMod (r.w.q^N)) (hll : l=(r.l:ZMod (r.w.q^N))) (hl : IsUnit (4-l^2))
    (a : ZMod (r.w.q^N)) (u : (ZMod (r.w.q^N))ˣ) (ha : a=(r.w.q:ZMod (r.w.q^N))^e*u)
    (c : Fin m→ZMod (r.w.q^N)) (j : Fin m→ℕ) (v : Fin m→(ZMod (r.w.q^N))ˣ)
    (hc : ∀ i,c i=(r.w.q:ZMod (r.w.q^N))^(j i)*v i) (ht : ∀ i,j i≤t)
    (B B' : (Fin m→ZMod (r.w.q^N)×ZMod (r.w.q^N))→ₗ[ZMod (r.w.q^N)](Fin m→ZMod (r.w.q^N)×ZMod (r.w.q^N)))
    (hcomp : ∀ x,B (B' x)=a • x)
    (hsim : ∀ x,planePoly l c (B x)=a*planePoly l c x) : False := by
  classical
  let p := r.w.q
  let U := ZMod (p^N)
  let V := Fin m→U×U
  let s := N-e-t
  let H := scalarSubgroup (m:=m) ((p:U)^s)
  have hH0 : H≤scalarSubgroup (m:=m) ((p:U)^e) := scalarSubgroup_le_of_le e s (by dsimp [s]; omega)
  have hH : H≤B.toAddMonoidHom.range := hH0.trans (scalar_in_range B B' a u e ha hcomp)
  have htrans (y : V) (hy : y∉B.toAddMonoidHom.range) :
      ∃ z : H, ∀ x : H,planePoly l c (y+((x+z:H):V))=planePoly l c (y+(x:V))+(p:U)^(N-1) := by
    apply polar_outside_translation hp (by omega) l hl c j v hc e t s (by dsimp [s]; omega) (by dsimp [s]; omega) ht y
    exact fun hx=>hy ((scalar_in_range B B' a u e ha hcomp) hx)
  have hsign := fin_plane_sign r hr hv hp N e m (by omega) he hm a u ha c j v hc (fun i=>by have := ht i; omega)
  have hnon : sumContrast (planePoly l c) ((p:U)^(N-1))≠0 := by
    rw [hll]
    exact hsign.1
  have hflip : sumContrast ((planePoly l c) ∘ B.toAddMonoidHom) ((p:U)^(N-1)) =
      -((p^(e*m):ℕ):ℤ)*sumContrast (planePoly l c) ((p:U)^(N-1)) := by
    have hh : (planePoly l c) ∘ B.toAddMonoidHom = fun x=>a*planePoly l c x := by funext x; exact hsim x
    rw [hh]
    push_cast
    rw [hll]
    exact hsign.2
  let : Fintype H := Fintype.ofFinite H
  let : Fintype B.toAddMonoidHom.range := Fintype.ofFinite _
  exact contrast_sign_obstruction B.toAddMonoidHom H hH (planePoly l c) ((p:U)^(N-1)) htrans _ (Nat.pow_pos hp.pos) hnon hflip

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.scalar_in_range
#print axioms SymconfGeneral.FiniteTrace.outside_derivative
#print axioms SymconfGeneral.FiniteTrace.polar_outside_translation
#print axioms SymconfGeneral.FiniteTrace.finite_norm_similarity_impossible

