module
public import Solution

@[expose] public section

section
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- Degree from a literal whole graph-cycle (not the entire length stratum)
is constant along the opposite leave. -/
theorem component_degree_rotate {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) 
    (c : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (y : I) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    (∑ i : Fin (L.len c), A (L.allSites ⟨c,i⟩) (R.rotation y)) =
      ∑ i : Fin (L.len c), A (L.allSites ⟨c,i⟩) y := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let : NeZero (L.len c) := ⟨by have := L.minLen c; omega⟩
  let p : Equiv.Perm (Fin (L.len c)) := Equiv.addRight 1
  have hp (i : Fin (L.len c)) : p i=Symconf59.cnext i := rfl
  have hp' (i : Fin (L.len c)) : p⁻¹ i=Symconf59.cprev i := by
    apply p.injective
    rw [show p (p⁻¹ i)=i from p.apply_symm_apply i,hp,Symconf59.cnext_prev]
  let g (y : I) : ℤ := ∑ i : Fin (L.len c), A (L.allSites ⟨c,i⟩) y
  have hs := leave_matrix_from_rotation (rowLeave k A) _ _ (rowLeave_binary hA) L
  have ht := leave_matrix_from_rotation (colLeave k A) _ _ (rowLeave_binary hA.transpose) R
  have hg (z : I) : g (R.rotation z)+g (R.rotation⁻¹ z)=2*g z := by
    unfold g
    rw [←Finset.sum_add_distrib]
    trans (∑ i : Fin (L.len c), (A (L.allSites ⟨c,p i⟩) z+A (L.allSites ⟨c,p⁻¹ i⟩) z))
    · apply Finset.sum_congr rfl
      intro i _
      have hw := original_power_wave hA L.rotation R.rotation hs ht 1 (L.allSites ⟨c,i⟩) z
      simp only [pow_one,L.rotation_forward,L.rotation_backward] at hw
      rw [hp,hp']
      exact hw.symm
    rw [Finset.sum_add_distrib]
    rw [Equiv.sum_comp p (fun i => A (L.allSites ⟨c,i⟩) z), Equiv.sum_comp p⁻¹ (fun i => A (L.allSites ⟨c,i⟩) z),two_mul]
  exact harmonic_perm_step R.rotation g hg y (pointLength R y)
    (by have := pointLength_ge_three R y; omega) ((pointLength_fixed R y _).mpr (dvd_refl _))

/-- Two particular components of distinct divisor-minimal lengths have
exactly the product of their lengths of shared actual columns. -/
theorem actual_component_cross_card {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (c d : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (hne : (originalRowLayout hA hsize).len c ≠ (originalRowLayout hA hsize).len d)
    (hmc : ∀ x, pointLength (originalRowLayout hA hsize) x∣(originalRowLayout hA hsize).len c →
      (originalRowLayout hA hsize).len c≤pointLength (originalRowLayout hA hsize) x)
    (hmd : ∀ x, pointLength (originalRowLayout hA hsize) x∣(originalRowLayout hA hsize).len d →
      (originalRowLayout hA hsize).len d≤pointLength (originalRowLayout hA hsize) x) :
    let L := originalRowLayout hA hsize
    ∃ U : Finset I, U.card=L.len c*L.len d ∧
      (∀ y, y∈U ↔ ∃ i : Fin (L.len c), ∃ j : Fin (L.len d),
        A (L.allSites ⟨c,i⟩) y=1 ∧ A (L.allSites ⟨d,j⟩) y=1) ∧
      (∀ y∈U, pointLength (originalRowLayout hA.transpose hsize) y=Nat.lcm (L.len c) (L.len d)) := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let a := L.len c
  let b := L.len d
  let n := Nat.lcm a b
  let X (i : Fin a) := L.allSites ⟨c,i⟩
  let Z (j : Fin b) := L.allSites ⟨d,j⟩
  let U := Finset.univ.filter (fun y => ∃ i : Fin a, ∃ j : Fin b, A (X i) y=1 ∧ A (Z j) y=1)
  have hX (i : Fin a) : pointLength L (X i)=a := pointLength_chart L c i
  have hZ (j : Fin b) : pointLength L (Z j)=b := pointLength_chart L d j
  have hXZ (i : Fin a) (j : Fin b) : X i≠Z j := by
    intro h
    apply hne
    change a=b
    rw [←hX i,←hZ j,h]
  have hXi : Function.Injective X := fun i j h => eq_of_heq (Sigma.mk.inj_iff.mp (L.allSites.injective h)).2
  have hZi : Function.Injective Z := fun i j h => eq_of_heq (Sigma.mk.inj_iff.mp (L.allSites.injective h)).2
  have hna : ¬ n∣a := by
    intro h
    have hd := (Nat.dvd_lcm_right a b).trans h
    let j : Fin b := ⟨0,by have := L.minLen d; omega⟩
    have hh := hmc (Z j) (by rw [hZ j]; exact hd)
    change a≤pointLength L (Z j) at hh
    rw [hZ j] at hh
    exact hne (le_antisymm hh (Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0<3) (L.minLen c)) hd))
  have hnb : ¬ n∣b := by
    intro h
    have hd := (Nat.dvd_lcm_left a b).trans h
    let i : Fin a := ⟨0,by have := L.minLen c; omega⟩
    have hh := hmd (X i) (by rw [hX i]; exact hd)
    change b≤pointLength L (X i) at hh
    rw [hX i] at hh
    exact hne (le_antisymm (Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0<3) (L.minLen d)) hd) hh)
  have hu (y : I) : y∈U ↔ ∃ i : Fin a, ∃ j : Fin b, A (X i) y=1 ∧ A (Z j) y=1 := by simp [U]
  have hchoose (ij : Fin a × Fin b) : ∃ y : U, A (X ij.1) y.val=1 ∧ A (Z ij.2) y.val=1 := by
    obtain ⟨y,hy,h1,h2⟩ := actual_cross_lcm hA hk hsize a b hne hmc hmd (X ij.1) (Z ij.2) (hX _) (hZ _)
    exact ⟨⟨y,(hu y).mpr ⟨ij.1,ij.2,h1,h2⟩⟩,h1,h2⟩
  choose f hf using hchoose
  have htype (y : I) (hy : y∈U) : pointLength R y=n := by
    obtain ⟨i,j,h1,h2⟩ := (hu y).mp hy
    obtain ⟨z,hz,hz1,hz2⟩ := actual_cross_lcm hA hk hsize a b hne hmc hmd (X i) (Z j) (hX _) (hZ _)
    have he : y=z := by
      by_contra hh
      exact hA.no_rectangle (hXZ i j) hh h1 hz1 h2 hz2
    rwa [he]
  have hinj : Function.Injective f := by
    intro ij ij' he
    have hL := htype (f ij).val (f ij).property
    have hi : ij.1=ij'.1 := by
      by_contra hh
      have q := actual_selected_outside_single hA hsize a (X ij.1) (X ij'.1) (f ij).val
        (fun h => hh (hXi h)) (hX _) (hX _) (by rw [hL]; exact hna)
      exact q ⟨(hf ij).1,by rw [he]; exact (hf ij').1⟩
    have hj : ij.2=ij'.2 := by
      by_contra hh
      have q := actual_selected_outside_single hA hsize b (Z ij.2) (Z ij'.2) (f ij).val
        (fun h => hh (hZi h)) (hZ _) (hZ _) (by rw [hL]; exact hnb)
      exact q ⟨(hf ij).2,by rw [he]; exact (hf ij').2⟩
    exact Prod.ext hi hj
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨i,j,h1,h2⟩ := (hu y.val).mp y.property
    refine ⟨(i,j),Subtype.ext ?_⟩
    by_contra hh
    exact hA.no_rectangle (hXZ i j) hh (hf (i,j)).1 h1 (hf (i,j)).2 h2
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  refine ⟨U,?_,hu,htype⟩
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using he.symm

end SymconfGeneral
#print axioms SymconfGeneral.component_degree_rotate
#print axioms SymconfGeneral.actual_component_cross_card

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

theorem positive_binary_sum {J : Type*} [Fintype J] (f : J→ℤ)
    (hb : ∀i, f i=0 ∨ f i=1) : 0<∑ i,f i ↔ ∃i,f i=1 := by
  classical
  constructor
  · intro h
    by_contra hh
    have hz : ∑i,f i=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases hb i with e|e
      · exact e
      · exact False.elim (hh ⟨i,e⟩)
    omega
  · rintro ⟨i,hi⟩
    have hh := Finset.single_le_sum (s:=Finset.univ) (f:=f)
      (fun j _ => by rcases hb j with e|e <;> omega) (Finset.mem_univ i)
    omega

/-- Exact whole-component strengthening of cross-minimal-stratum LCM:
a pair of particular row components consumes exactly gcd(a,b) entire
column components of length lcm(a,b). No arbitrary block model. -/
theorem actual_component_cross_cycles {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (c d : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (hne : (originalRowLayout hA hsize).len c ≠ (originalRowLayout hA hsize).len d)
    (hmc : ∀ x, pointLength (originalRowLayout hA hsize) x∣(originalRowLayout hA hsize).len c →
      (originalRowLayout hA hsize).len c≤pointLength (originalRowLayout hA hsize) x)
    (hmd : ∀ x, pointLength (originalRowLayout hA hsize) x∣(originalRowLayout hA hsize).len d →
      (originalRowLayout hA hsize).len d≤pointLength (originalRowLayout hA hsize) x) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    ∃ V : Finset (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose)
                      (rowLeave_symm Aᵀ)).ConnectedComponent,
      V.card=Nat.gcd (L.len c) (L.len d) ∧
      (∀ e∈V, R.len e=Nat.lcm (L.len c) (L.len d)) ∧
      ∀ e (i : Fin (R.len e)), e∈V ↔
        ∃ j : Fin (L.len c), ∃ j' : Fin (L.len d),
          A (L.allSites ⟨c,j⟩) (R.allSites ⟨e,i⟩)=1 ∧
          A (L.allSites ⟨d,j'⟩) (R.allSites ⟨e,i⟩)=1 := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let a := L.len c
  let b := L.len d
  let n := Nat.lcm a b
  let : Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨U,hcard,hu,htype⟩ := actual_component_cross_card hA hk hsize c d hne hmc hmd
  have hm (y : I) : y∈U ↔
      (0<∑ i : Fin a,A (L.allSites ⟨c,i⟩) y) ∧
      (0<∑ i : Fin b,A (L.allSites ⟨d,i⟩) y) := by
    rw [positive_binary_sum _ (fun i => hA.binary (L.allSites ⟨c,i⟩) y),
        positive_binary_sum _ (fun i => hA.binary (L.allSites ⟨d,i⟩) y)]
    constructor
    · intro h
      obtain ⟨i,j,h1,h2⟩ := (hu y).mp h
      exact ⟨⟨i,h1⟩,⟨j,h2⟩⟩
    · rintro ⟨⟨i,h1⟩,⟨j,h2⟩⟩
      exact (hu y).mpr ⟨i,j,h1,h2⟩
  have hrot (y : I) : R.rotation y∈U ↔ y∈U := by
    rw [hm,hm,component_degree_rotate hA hsize c y,component_degree_rotate hA hsize d y]
  have hpow (y : I) (m : ℕ) : (R.rotation^m) y∈U ↔ y∈U := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply,hrot,ih]
  let zero (e : _) : Fin (R.len e) := ⟨0, Nat.lt_of_lt_of_le (by decide : 0<3) (R.minLen e)⟩
  let V := Finset.univ.filter (fun e => R.allSites ⟨e,zero e⟩∈U)
  have hv (e : _) (i : Fin (R.len e)) : R.allSites ⟨e,i⟩∈U ↔ e∈V := by
    let : NeZero (R.len e) := ⟨by have := R.minLen e; omega⟩
    have h := hpow (R.allSites ⟨e,zero e⟩) i.val
    rw [R.rotation_pow] at h
    have h0 : zero e=0 := rfl
    rw [h0,zero_add] at h
    have hc : Fin.ofNat (R.len e) i.val=i := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
    change R.allSites ⟨e,Fin.ofNat (R.len e) i.val⟩∈U ↔ R.allSites ⟨e,0⟩∈U at h
    rw [hc] at h
    simpa [V,h0] using h
  have hlen (e : _) (he : e∈V) : R.len e=n := by
    have h := htype (R.allSites ⟨e,zero e⟩) ((hv e (zero e)).mpr he)
    rw [pointLength_chart] at h
    exact h
  have hvcard : U.card=n*V.card := by
    let f (y : I) : ℕ := if y∈U then 1 else 0
    calc
      U.card = ∑ y : I,f y := by
        unfold f
        rw [←Finset.sum_filter]
        simp
      _ = ∑ e, ∑ i : Fin (R.len e), f (R.allSites ⟨e,i⟩) := by
        rw [←Equiv.sum_comp R.allSites f,Fintype.sum_sigma]
      _ = ∑ e, if e∈V then R.len e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        unfold f
        simp only [hv]
        split_ifs <;> simp
      _ = ∑ e, if e∈V then n else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        split_ifs with he
        · exact hlen e he
        · rfl
      _ = n*V.card := by rw [←Finset.sum_filter]; simp [Nat.mul_comm]
  refine ⟨V,?_,hlen,fun e i => (hv e i).symm.trans (hu _)⟩
  have hn : 0<n := Nat.lcm_pos (Nat.lt_of_lt_of_le (by decide : 0<3) (L.minLen c))
    (Nat.lt_of_lt_of_le (by decide : 0<3) (L.minLen d))
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [←hvcard,hcard,Nat.mul_comm n,Nat.gcd_mul_lcm]
end SymconfGeneral
#print axioms SymconfGeneral.actual_component_cross_cycles

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- An outside column cannot be linked to two distinct components of the
same selected length. In particular the column-component sets counted by
actual_component_cross_cycles for different ordered pairs are disjoint. -/
theorem outside_component_unique {A : IMat I} (hA : Incidence k A)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3)
    (c d : (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent)
    (hlen : (originalRowLayout hA hsize).len c=(originalRowLayout hA hsize).len d)
    (y : I) (hy : ¬ pointLength (originalRowLayout hA.transpose hsize) y∣(originalRowLayout hA hsize).len c)
    (i : Fin ((originalRowLayout hA hsize).len c))
    (j : Fin ((originalRowLayout hA hsize).len d))
    (hi : A ((originalRowLayout hA hsize).allSites ⟨c,i⟩) y=1)
    (hj : A ((originalRowLayout hA hsize).allSites ⟨d,j⟩) y=1) : c=d := by
  let L := originalRowLayout hA hsize
  let x := L.allSites ⟨c,i⟩
  let z := L.allSites ⟨d,j⟩
  by_contra h
  have hne : x≠z := fun he => h (Sigma.mk.inj_iff.mp (L.allSites.injective he)).1
  have hh := actual_selected_outside_single hA hsize (L.len c) x z y hne
    (pointLength_chart L c i) ((pointLength_chart L d j).trans hlen.symm) hy
  exact hh ⟨hi,hj⟩
end SymconfGeneral
#print axioms SymconfGeneral.outside_component_unique

namespace SymconfGeneral
open Matrix SimpleGraph
open scoped Matrix BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℤ}

/-- Convert the literal physical column budget to the exact cycle-normalized
budget without any rounding or profile assumptions. -/
theorem normalized_budget {G H : SimpleGraph I} [Fintype G.ConnectedComponent]
    [Fintype H.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (R : Symconf59.CycleLayout H)
    (a : ℕ) (ha : 0<a) (k t : ℤ)
    (hcap : ((pointsOfLength L a).card:ℤ)*(k-t)≤(eligiblePoints R a).card) :
    (Symconf59.lengthCount L.len a : ℤ)*(k-t) ≤
      ∑ c : H.ConnectedComponent, if a<R.len c ∧ a∣R.len c then
        ((R.len c / a : ℕ):ℤ) else 0 := by
  classical
  have hS := points_multiplicity L a
  have hU := eligible_cardinality R a
  have hsa : ((pointsOfLength L a).card:ℤ)=(a:ℤ)*(Symconf59.lengthCount L.len a:ℤ) := by exact_mod_cast hS
  have hua : ((eligiblePoints R a).card:ℤ)=
      ∑ c : H.ConnectedComponent, if a<R.len c ∧ a∣R.len c then (R.len c:ℤ) else 0 := by
    rw [hU,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp
  have hnorm : (a:ℤ)*(∑ c : H.ConnectedComponent, if a<R.len c ∧ a∣R.len c then
        ((R.len c/a:ℕ):ℤ) else 0)=(eligiblePoints R a).card := by
    rw [Finset.mul_sum,hua]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs with hc
    · exact_mod_cast (Nat.mul_div_cancel' hc.2)
    · simp
  apply (Int.mul_le_mul_left (by exact_mod_cast ha : (0:ℤ)<a)).mp
  rw [←mul_assoc,←hsa,hnorm]
  exact hcap

/-- Actual minimal stratum, the exact normalized inequality and the
original literal common degree; no arithmetic surrogate. -/
theorem actual_normalized_capacity {A : IMat I} (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x=a)
    (hmin : ∀ x, pointLength (originalRowLayout hA hsize) x∣a →
      a≤pointLength (originalRowLayout hA hsize) x) :
    let L := originalRowLayout hA hsize
    let R := originalRowLayout hA.transpose hsize
    let : Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
    let : Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent := Fintype.ofFinite _
    ∃ t : ℤ, (∀ i : pointsOfLength L a, ∑ j : pointsOfLength R a, A i.val j.val=t) ∧
      (Symconf59.lengthCount L.len a : ℤ)*(k-t) ≤
        ∑ c, if a<R.len c ∧ a∣R.len c then ((R.len c/a:ℕ):ℤ) else 0 := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let : Fintype (leaveGraph (rowLeave k A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (leaveGraph (rowLeave k Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent := Fintype.ofFinite _
  have ha : 0<a := by
    obtain ⟨x,hx⟩ := hfound
    have h := pointLength_ge_three L x
    change pointLength L x=a at hx
    omega
  obtain ⟨t,hr,hc,hR,hC,hs,ht,h0,h1,hcap,hgap,hu⟩ := actual_Cstar hA hk hsize a hfound hmin
  exact ⟨t,hr,normalized_budget L R a ha k t hcap⟩
end SymconfGeneral
#print axioms SymconfGeneral.normalized_budget
#print axioms SymconfGeneral.actual_normalized_capacity
