module
public import FiniteTraceGram
public import ActualTransition

@[expose] public section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral.FiniteTrace
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {G : SimpleGraph I}

def selectedCycles (L : Symconf59.CycleLayout G) (d : ℕ) :=
  {c : G.ConnectedComponent // d∣L.len c}

def zeroIndex (L : Symconf59.CycleLayout G) (c : G.ConnectedComponent) : Fin (L.len c) :=
  ⟨0,by have := L.minLen c; omega⟩
def oneIndex (L : Symconf59.CycleLayout G) (c : G.ConnectedComponent) : Fin (L.len c) :=
  ⟨1,by have := L.minLen c; omega⟩

noncomputable def startSite (L : Symconf59.CycleLayout G) (c : G.ConnectedComponent) : I :=
  L.allSites ⟨c,zeroIndex L c⟩

noncomputable def pairAt (L : Symconf59.CycleLayout G) {R : Type*} (x : I→R) (c : G.ConnectedComponent) : R×R :=
  (startSite L c |> x, x (L.allSites ⟨c,oneIndex L c⟩))

theorem rotation_start (L : Symconf59.CycleLayout G) (c : G.ConnectedComponent)
    (i : Fin (L.len c)) :
    (L.rotation^i.val) (startSite L c)=L.allSites ⟨c,i⟩ := by
  let : NeZero (L.len c) := ⟨by have := L.minLen c; omega⟩
  unfold startSite
  rw [L.rotation_pow,show zeroIndex L c=0 from rfl,zero_add]
  have hc : Fin.ofNat (L.len c) i.val=i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  change L.allSites ⟨c,Fin.ofNat (L.len c) i.val⟩=L.allSites ⟨c,i⟩
  rw [hc]

theorem rotation_period_start (L : Symconf59.CycleLayout G) (c : G.ConnectedComponent) :
    (L.rotation^(L.len c)) (startSite L c)=startSite L c := by
  apply (pointLength_fixed L _ _).mpr
  unfold startSite
  rw [pointLength_chart]

theorem rotation_one_start (L : Symconf59.CycleLayout G) (c : G.ConnectedComponent) :
    L.rotation (startSite L c)=L.allSites ⟨c,oneIndex L c⟩ := by
  have h := rotation_start L c (oneIndex L c)
  simpa [oneIndex] using h

def wave {R : Type*} [CommRing R] (L : Symconf59.CycleLayout G) (l : R) (x : I→R) : Prop :=
  ∀ i, x (L.rotation i)+x (L.rotation⁻¹ i)=l*x i

/-- The actual cyclic wave completely determines every point from the
first two entries, by the certified base companion recurrence. -/
theorem wave_pair_iterate (r : TraceWitness) (L : Symconf59.CycleLayout G)
    (x : I→ZMod (traceMod r)) (hx : wave L (r.l:ZMod (traceMod r)) x)
    (c : G.ConnectedComponent) (j : ℕ) :
    ((advance (r.l:ZMod (traceMod r)))^j) (pairAt L x c) =
      (x ((L.rotation^j) (startSite L c)),x ((L.rotation^(j+1)) (startSite L c))) := by
  induction j with
  | zero => simp [pairAt,rotation_one_start]
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change (_,_) = _
    apply Prod.ext
    · rfl
    · have he := hx ((L.rotation^(j+1)) (startSite L c))
      have hfw : L.rotation ((L.rotation^(j+1)) (startSite L c)) =
          (L.rotation^(j+2)) (startSite L c)  := by simp only [pow_succ',Equiv.Perm.mul_apply]
      have hbw : L.rotation⁻¹ ((L.rotation^(j+1)) (startSite L c)) =
          (L.rotation^j) (startSite L c) := by
        rw [pow_succ',Equiv.Perm.mul_apply]
        simp
      rw [hfw,hbw] at he
      change (r.l:ZMod (traceMod r))*x ((L.rotation^(j+1)) (startSite L c))-
          x ((L.rotation^j) (startSite L c))=x ((L.rotation^(j+2)) (startSite L c))
      exact eq_sub_of_add_eq he |>.symm

theorem wave_reconstruct_chart (r : TraceWitness) (L : Symconf59.CycleLayout G)
    (x : I→ZMod (traceMod r)) (hx : wave L (r.l:ZMod (traceMod r)) x)
    (c : G.ConnectedComponent) (i : Fin (L.len c)) :
    x (L.allSites ⟨c,i⟩)=traceSeq r (pairAt L x c) i.val := by
  have h := congrArg Prod.fst (wave_pair_iterate r L x hx c i.val)
  rw [rotation_start L c i] at h
  exact h.symm

theorem wave_pair_fixed (r : TraceWitness) (L : Symconf59.CycleLayout G)
    (x : I→ZMod (traceMod r)) (hx : wave L (r.l:ZMod (traceMod r)) x)
    (c : G.ConnectedComponent) :
    ((advance (r.l:ZMod (traceMod r)))^(L.len c)) (pairAt L x c)=pairAt L x c := by
  rw [wave_pair_iterate r L x hx c (L.len c),rotation_period_start]
  rw [pow_succ',Equiv.Perm.mul_apply,rotation_period_start,rotation_one_start]
  rfl

theorem wave_absent_pair_zero (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (L : Symconf59.CycleLayout G) (x : I→ZMod (traceMod r)) (hx : wave L (r.l:ZMod (traceMod r)) x)
    (c : G.ConnectedComponent) (hc : ¬r.w.d∣L.len c) : pairAt L x c=0 :=
  ((fixed_iff_period r hv hw _ _).mp (wave_pair_fixed r L x hx c)).resolve_left hc

abbrev Coordinates (r : TraceWitness) (L : Symconf59.CycleLayout G) :=
  selectedCycles L r.w.d → (ZMod (traceMod r)×ZMod (traceMod r))

noncomputable def basePair (r : TraceWitness) (L : Symconf59.CycleLayout G)
    (C : Coordinates r L) (c : G.ConnectedComponent) : ZMod (traceMod r)×ZMod (traceMod r) := by
  classical
  exact if h : r.w.d∣L.len c then C ⟨c,h⟩ else 0

noncomputable def expand (r : TraceWitness) (L : Symconf59.CycleLayout G)
    (C : Coordinates r L) (i : I) : ZMod (traceMod r) :=
  traceSeq r (basePair r L C (L.allSites.symm i).1) (L.allSites.symm i).2.val

noncomputable def extract (r : TraceWitness) (L : Symconf59.CycleLayout G)
    (x : I→ZMod (traceMod r)) : Coordinates r L :=
  fun c=>pairAt L x c.val

theorem expand_chart (r : TraceWitness) (L : Symconf59.CycleLayout G) (C : Coordinates r L)
    (c : G.ConnectedComponent) (j : Fin (L.len c)) :
    expand r L C (L.allSites ⟨c,j⟩)=traceSeq r (basePair r L C c) j.val := by
  unfold expand
  rw [Equiv.symm_apply_apply]

theorem traceSeq_zero (r : TraceWitness) (j : ℕ) : traceSeq r 0 j=0 := by
  rw [traceSeq_formula]
  simp

theorem traceSeq_recurrence (r : TraceWitness) (p : ZMod (traceMod r)×ZMod (traceMod r)) (j : ℕ) :
    traceSeq r p (j+2)= (r.l:ZMod (traceMod r))*traceSeq r p (j+1)-traceSeq r p j := by
  unfold traceSeq
  simp only [pow_succ',Equiv.Perm.mul_apply]
  rfl

theorem basePair_fixed (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (L : Symconf59.CycleLayout G) (C : Coordinates r L) (c : G.ConnectedComponent) :
    ((advance (r.l:ZMod (traceMod r)))^(L.len c)) (basePair r L C c)=basePair r L C c := by
  classical
  apply (fixed_iff_period r hv hw _ _).mpr
  by_cases h : r.w.d∣L.len c
  · exact Or.inl h
  · exact Or.inr (by unfold basePair; rw [dite_eq_right h])

theorem traceSeq_mod_of_fixed (r : TraceWitness) (p : ZMod (traceMod r)×ZMod (traceMod r))
    (l j : ℕ) (h : ((advance (r.l:ZMod (traceMod r)))^l) p=p) :
    traceSeq r p (j%l)=traceSeq r p j := by
  let A := advance (r.l:ZMod (traceMod r))
  have hp (m : ℕ) : ((A^l)^m) p=p := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply,ih]; exact h
  have he : (A^j) p=(A^(j%l)) p := by
    conv_lhs => rw [←Nat.mod_add_div j l,pow_add,pow_mul,Equiv.Perm.mul_apply,hp]
  exact (congrArg Prod.fst he).symm

theorem expand_rot_pow (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (L : Symconf59.CycleLayout G) (C : Coordinates r L) (c : G.ConnectedComponent) (j : ℕ) :
    expand r L C ((L.rotation^j) (startSite L c))=traceSeq r (basePair r L C c) j := by
  let : NeZero (L.len c) := ⟨by have := L.minLen c; omega⟩
  have hc : (L.rotation^j) (startSite L c)=L.allSites ⟨c,Fin.ofNat (L.len c) j⟩ := by
    unfold startSite
    rw [L.rotation_pow,show zeroIndex L c=0 from rfl,zero_add]
    rfl
  rw [hc,expand_chart]
  change traceSeq r (basePair r L C c) (j%(L.len c))=_
  exact traceSeq_mod_of_fixed r _ _ _ (basePair_fixed r hv hw L C c)

theorem expand_wave (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (L : Symconf59.CycleLayout G) (C : Coordinates r L) :
    wave L (r.l:ZMod (traceMod r)) (expand r L C) := by
  intro y
  obtain ⟨⟨c,i⟩,hy⟩ := L.allSites.surjective y
  let j := i.val+L.len c-1
  have hj : j+1=i.val+L.len c := by have := L.minLen c; omega
  have he : (L.rotation^(j+1)) (startSite L c)=y := by
    rw [hj,pow_add,Equiv.Perm.mul_apply,rotation_period_start,rotation_start L c i,hy]
  have hf : L.rotation y=(L.rotation^(j+2)) (startSite L c) := by
    rw [←he]
    simp only [pow_succ',Equiv.Perm.mul_apply]
  have hb : L.rotation⁻¹ y=(L.rotation^j) (startSite L c) := by
    rw [←he,pow_succ',Equiv.Perm.mul_apply]
    simp
  rw [hf,hb,←he]
  simp_rw [expand_rot_pow r hv hw L C c]
  rw [traceSeq_recurrence]
  ring

theorem extract_expand (r : TraceWitness) (L : Symconf59.CycleLayout G) (C : Coordinates r L) :
    extract r L (expand r L C)=C := by
  classical
  funext c
  unfold extract pairAt startSite
  rw [expand_chart,expand_chart]
  simp [zeroIndex,oneIndex,traceSeq,advance,basePair,c.property]
  congr

theorem expand_extract (r : TraceWitness) (hv : traceWitnessValid r) (hw : inertWitnessValid r.w)
    (L : Symconf59.CycleLayout G) (x : I→ZMod (traceMod r)) (hx : wave L (r.l:ZMod (traceMod r)) x) :
    expand r L (extract r L x)=x := by
  classical
  funext i
  obtain ⟨⟨c,j⟩,he⟩ := L.allSites.surjective i
  rw [←he,expand_chart,wave_reconstruct_chart r L x hx c j]
  unfold basePair
  by_cases h : r.w.d∣L.len c
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h,wave_absent_pair_zero r hv hw L x hx c h]

def coordNorm (r : TraceWitness) (L : Symconf59.CycleLayout G) [Fintype (selectedCycles L r.w.d)]
    (C : Coordinates r L) : ZMod (traceMod r) :=
  ∑ c,(L.len c.val:ZMod (traceMod r))*(r.g:ZMod (traceMod r))*normQuad (r.l:ZMod (traceMod r)) (C c)

theorem expand_sum_zero (r : TraceWitness) (hv : traceWitnessValid r)
    (L : Symconf59.CycleLayout G) [Fintype G.ConnectedComponent] (C : Coordinates r L) :
    ∑ i : I,expand r L C i=0 := by
  classical
  rw [←Equiv.sum_comp L.allSites (expand r L C),Fintype.sum_sigma]
  simp_rw [expand_chart]
  apply Finset.sum_eq_zero
  intro c _
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : r.w.d∣L.len c
  · obtain ⟨m,hm⟩ := h
    -- The coefficient p is fixed while the period length is rewritten.
    have he := trace_cycle_sum r hv (basePair r L C c) m
    rw [←hm] at he
    exact he
  · unfold basePair
    rw [dite_eq_right h]
    simp [traceSeq_zero]

theorem expand_gram (r : TraceWitness) (hv : traceWitnessValid r)
    (L : Symconf59.CycleLayout G) [Fintype G.ConnectedComponent] [Fintype (selectedCycles L r.w.d)]
    (C : Coordinates r L) :
    ∑ i : I,(expand r L C i)^2=2*coordNorm r L C := by
  classical
  rw [←Equiv.sum_comp L.allSites (fun i=> (expand r L C i)^2),Fintype.sum_sigma]
  simp_rw [expand_chart]
  have he (c : G.ConnectedComponent) :
      (∑ j : Fin (L.len c), (traceSeq r (basePair r L C c) j.val)^2)=
        2*(L.len c:ZMod (traceMod r))*(r.g:ZMod (traceMod r))*normQuad (r.l:ZMod (traceMod r)) (basePair r L C c) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (traceSeq r (basePair r L C c) j)^2)]
    by_cases h : r.w.d∣L.len c
    · obtain ⟨m,hm⟩ := h
      have he := trace_cycle_gram r hv (basePair r L C c) m
      rw [←hm] at he
      exact he
    · unfold basePair
      rw [dite_eq_right h]
      simp [traceSeq_zero,normQuad]
  simp_rw [he]
  unfold coordNorm
  rw [Finset.mul_sum]
  let f : G.ConnectedComponent → ZMod (traceMod r) := fun c => 2*(L.len c:ZMod (traceMod r))*(r.g:ZMod (traceMod r))*normQuad (r.l:ZMod (traceMod r)) (basePair r L C c)
  have hz (c : G.ConnectedComponent) (hc : c ∉ Finset.univ.filter (fun c=>r.w.d∣L.len c)) : f c=0 := by
    have hh : ¬ r.w.d∣L.len c := by simpa using hc
    simp [f,basePair,hh,normQuad]
  change ∑ c,f c = _
  rw [←Finset.sum_subset (Finset.filter_subset _ _) (fun c _ hc=>hz c hc)]
  rw [Finset.sum_subtype (Finset.univ.filter (fun c=>r.w.d∣L.len c))
    (p := fun c => r.w.d ∣ L.len c) (fun c=>by simp) f]
  apply Finset.sum_congr rfl
  intro c _
  have hbc : basePair r L C c.val=C c := by
    unfold basePair
    simp only [dite_eq_left c.property]
  rw [show f c.val=2*(L.len c.val:ZMod (traceMod r))*(r.g:ZMod (traceMod r))*normQuad (r.l:ZMod (traceMod r)) (C c) by unfold f; rw [hbc]]
  ring

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.wave_pair_iterate
#print axioms SymconfGeneral.FiniteTrace.wave_reconstruct_chart
#print axioms SymconfGeneral.FiniteTrace.wave_absent_pair_zero

#print axioms SymconfGeneral.FiniteTrace.expand_wave
#print axioms SymconfGeneral.FiniteTrace.extract_expand
#print axioms SymconfGeneral.FiniteTrace.expand_extract
#print axioms SymconfGeneral.FiniteTrace.expand_sum_zero
#print axioms SymconfGeneral.FiniteTrace.expand_gram

