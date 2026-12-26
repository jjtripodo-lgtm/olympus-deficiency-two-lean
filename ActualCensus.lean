module
public import CensusCompleteness
public import ActualTransition

@[expose] public section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
section
namespace SymconfGeneral
open Matrix SimpleGraph
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Count all actual periods in a bounded range, with no loss from
cycles outside it when the tested weight vanishes. -/
theorem sum_range_cycle_fibers {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (f : ℕ→ℕ) (m : ℕ)
    (hout : ∀ c, ¬ L.len c<m → f (L.len c)=0) :
    (∑ a∈Finset.range m, Symconf59.lengthCount L.len a*f a) =
      ∑ c,f (L.len c) := by
  classical
  have he (a : ℕ) : Symconf59.lengthCount L.len a*f a =
      ∑ c : G.ConnectedComponent, if L.len c=a then f a else 0 := by
    unfold Symconf59.lengthCount
    rw [←Finset.sum_filter]
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have hf (a : ℕ) : (if L.len c=a then f a else 0) =
      if L.len c=a then f (L.len c) else 0 := by split_ifs with hh <;> simp [hh]
  simp_rw [hf]
  rw [Finset.sum_ite_eq]
  by_cases h : L.len c<m
  · rw [ite_eq_left (Finset.mem_range.mpr h)]
  · rw [ite_eq_right (fun hm=>h (Finset.mem_range.mp hm)),hout c h]

theorem lengthCount_positive_iff {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) :
    0<Symconf59.lengthCount L.len a ↔ a∈presentPeriods L := by
  classical
  rw [presentPeriods_iff_length]
  unfold Symconf59.lengthCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,(Finset.mem_filter.mp hc).2⟩
  · rintro ⟨c,hc⟩
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩

theorem lengthCount_bound {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) (ha : 0<Symconf59.lengthCount L.len a) :
    a≤Fintype.card I := by
  classical
  have h := points_multiplicity L a
  have he : (pointsOfLength L a).card≤Fintype.card I := Finset.card_le_univ _
  have hh : a*1≤a*Symconf59.lengthCount L.len a := Nat.mul_le_mul_left _ (by omega)
  omega

theorem actualCoreDegree_spec {k : ℤ} {A : IMat I}
    (hA : Incidence k A) (hk : k≠0)
    (hsize : (Fintype.card I : ℤ)=k*(k-1)+3) (a : ℕ)
    (hfound : ∃ x, pointLength (originalRowLayout hA hsize) x∣a) :
    let t := actualCoreDegree hA hk hsize a
    (↑(pointsDividing (originalRowLayout hA hsize) a).card : ℤ)=t*(t-1)+3 ∧
    0≤t ∧ t≤k ∧ (t=k ∨ (t-1)^2≤k-3) ∧
      (t=k ↔ ∀ x, pointLength (originalRowLayout hA hsize) x∣a) := by
  classical
  dsimp only
  unfold actualCoreDegree
  rw [dite_eq_left hfound]
  let t := Classical.choose (actual_regular_core hA hk hsize a hfound)
  have hs := Classical.choose_spec (actual_regular_core hA hk hsize a hfound)
  change _=t*(t-1)+3 ∧ _
  have hc := actual_core_capacity hA hk hsize a hfound t hs.1 hs.2.2.2.2.1 hs.2.2.2.2.2
  exact ⟨hs.2.2.2.2.1,hc.1,hc.2.1,hc.2.2.2.1,hc.2.2.2.2⟩

/-- Actual core degree cast to Nat, with size equation exact at zero too. -/
theorem natConfigOrder_cast (k : ℕ) :
    (configOrder k:ℤ)=(k:ℤ)*((k:ℤ)-1)+3 := by
  cases k with
  | zero => decide
  | succ k => simp [configOrder,Nat.cast_mul,Nat.cast_succ]; ring

/-- Weighted principal core size as a finite period sum. -/
theorem actual_core_card_range {G : SimpleGraph I} [Fintype G.ConnectedComponent]
    (L : Symconf59.CycleLayout G) (a : ℕ) (ha : 0<a) :
    (pointsDividing L a).card =
      ∑ c∈Finset.range (a+1), if c∣a then c*Symconf59.lengthCount L.len c else 0 := by
  classical
  have hsum := sum_range_cycle_fibers L (fun c=>if c∣a then c else 0) (a+1) (by
    intro c hout
    split_ifs with hd
    · have he := Nat.le_of_dvd ha hd
      omega
    · rfl)
  rw [pointsDividing,point_count_by_cycle L (fun c=>c∣a),←hsum]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp [Nat.mul_comm]

/-- A chosen literal maximum period and its degree-labelled census rows.
All physical constraints are derived from the actual incidence matrix. -/
theorem actual_census_rows {k : ℕ} {A : IMat I}
    (hA : Incidence (k:ℤ) A)
    (hk : k=15 ∨ k=18 ∨ k=24 ∨ k=34)
    (hsize : (Fintype.card I : ℤ)=(k:ℤ)*((k:ℤ)-1)+3) :
    let L := originalRowLayout hA hsize
    let : Fintype (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
    ∃ (M : ℕ) (rs : List CensusRow), rs∈candidateRows k M ∧
      ∀ d, ((rowKey rs).map (fun r=>if d∣r.1 then r.2 else 0)).sum =
        (Finset.univ.filter (fun c => d∣L.len c)).card := by
  classical
  dsimp only
  let L := originalRowLayout hA hsize
  let R := originalRowLayout hA.transpose hsize
  let : Fintype (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (leaveGraph (rowLeave (k:ℤ) Aᵀ) (rowLeave_diag hA.transpose) (rowLeave_symm Aᵀ)).ConnectedComponent := Fintype.ofFinite _
  have hk0 : (k:ℤ)≠0 := by rcases hk with h|h|h|h <;> simp [h]
  have hk34 : k≤34 := by rcases hk with h|h|h|h <;> omega
  have hcard : Fintype.card I=configOrder k := by
    exact_mod_cast hsize.trans (natConfigOrder_cast k).symm
  let : Nonempty I := Fintype.card_pos_iff.mp (by rw [hcard]; unfold configOrder; omega)
  obtain ⟨x,hx⟩ := actual_lengths_maximum hA hk0 hsize
  let M := pointLength L x
  let mult (a : ℕ) := Symconf59.lengthCount L.len a
  let n (a : ℕ) := if a<M then mult a else 0
  let t (a : ℕ) := (actualCoreDegree hA hk0 hsize a).toNat
  let P := presentPeriods L
  have hM : M∈P := (presentPeriods_iff_point L M).mpr ⟨x,rfl⟩
  have hMp : 0<M := presentPeriods_positive L M hM
  have hmpos : 0<mult M := (lengthCount_positive_iff L M).mpr hM
  have hMrange : 3≤M ∧ M≤configOrder k :=
    ⟨pointLength_ge_three L x, (lengthCount_bound L M hmpos).trans_eq hcard⟩
  have hdiv (a : ℕ) (ha : a∈P) : a∣M := by
    obtain ⟨y,hy⟩ := (presentPeriods_iff_point L a).mp ha
    rw [←hy]
    exact hx y
  have hpos (a : ℕ) : 0<mult a ↔ a∈P := lengthCount_positive_iff L a
  have hf (a : ℕ) (ha : a∈P) : ∃ y, pointLength L y∣a := by
    obtain ⟨y,hy⟩ := (presentPeriods_iff_point L a).mp ha
    exact ⟨y,by rw [hy]⟩
  have hspec (a : ℕ) (ha : a∈P) := actualCoreDegree_spec hA hk0 hsize a (hf a ha)
  have htcast (a : ℕ) (ha : a∈P) : (t a:ℤ)=actualCoreDegree hA hk0 hsize a :=
    Int.toNat_of_nonneg (hspec a ha).2.1
  have htsize (a : ℕ) (ha : a∈P) : (pointsDividing L a).card=configOrder (t a) := by
    have hh := (hspec a ha).1
    change ((pointsDividing L a).card:ℤ)=_ at hh
    have he := natConfigOrder_cast (t a)
    rw [htcast a ha] at he
    exact_mod_cast hh.trans he.symm
  have htM : t M=k := by
    have he := (hspec M hM).2.2.2.2.mpr hx
    change actualCoreDegree hA hk0 hsize M=(k:ℤ) at he
    exact_mod_cast (htcast M hM).trans he
  have hproper (a : ℕ) (ha : a∈P) (hlt : a<M) :
      a≤33 ∧ t a≤6 ∧ (t a-1)^2≤k-3 := by
    have hno : actualCoreDegree hA hk0 hsize a≠(k:ℤ) := by
      intro he
      have hall := (hspec a ha).2.2.2.2.mp he
      have hma := hall x
      change M∣a at hma
      have := Nat.le_of_dvd (presentPeriods_positive L a ha) hma
      omega
    have hg := (hspec a ha).2.2.2.1.resolve_left hno
    change (actualCoreDegree hA hk0 hsize a-1)^2≤(k:ℤ)-3 at hg
    rw [←htcast a ha] at hg
    have htle : t a≤6 := by
      by_contra! ht
      have h7 : (7:ℤ)≤t a := by exact_mod_cast ht
      have h34 : (k:ℤ)≤34 := by exact_mod_cast hk34
      nlinarith only [hg,h7,h34,sq_nonneg ((t a:ℤ)-7)]
    have hgap : (t a-1)^2≤k-3 := by
      by_cases hta : t a=0
      · simp [hta]
      · have hta' : 1≤t a := by omega
        have hk' : 3≤k := by rcases hk with h|h|h|h <;> omega
        exact_mod_cast (show (((t a-1:ℕ):ℤ)^2)≤((k-3:ℕ):ℤ) by
          rw [Nat.cast_sub hta',Nat.cast_sub hk']; exact hg)
    have hsmall : configOrder (t a)≤33 := by
      unfold configOrder
      have hm := Nat.mul_le_mul htle (show t a-1≤5 by omega)
      omega
    have hsub : pointsOfLength L a ⊆ pointsDividing L a := by
      intro y hy
      have hh : pointLength L y=a := by simpa [pointsOfLength] using hy
      exact (mem_pointsDividing L a y).mpr (by rw [hh])
    have hle := Finset.card_le_card hsub
    rw [points_multiplicity L a,htsize a ha] at hle
    change a*mult a≤configOrder (t a) at hle
    have hmul : a*1≤a*mult a := Nat.mul_le_mul_left _ (by have := (hpos a).mpr ha; omega)
    exact ⟨by omega,htle,hgap⟩
  have hrows (a : ℕ) (ha : a<34) (hn : 0<n a) :
      3≤a ∧ a<M ∧ a∣M ∧ t a≤6 ∧ (t a-1)^2≤k-3 ∧
      (∑ c∈Finset.range (a+1), if c∣a then c*n c else 0)=configOrder (t a) := by
    have hlt : a<M := by by_contra h; simp [n,h] at hn
    have hpa : a∈P := (hpos a).mp (by simpa [n,hlt] using hn)
    obtain ⟨c,hc⟩ := (presentPeriods_iff_length L a).mp hpa
    have ha3 : 3≤a := hc ▸ L.minLen c
    refine ⟨ha3,hlt,hdiv a hpa,(hproper a hpa hlt).2.1,(hproper a hpa hlt).2.2,?_⟩
    rw [←htsize a hpa,actual_core_card_range L a (by omega)]
    apply Finset.sum_congr rfl
    intro b hb
    have hble := Finset.mem_range.mp hb
    have hbM : b<M := by omega
    simp [n,mult,hbM]
  let rs := rowsBefore n t 34++[⟨M,mult M,k⟩]
  have hmem (r : CensusRow) : r∈rs ↔ r.a∈P ∧ r.n=mult r.a ∧ r.t=t r.a := by
    change r∈rowsBefore n t 34++[⟨M,mult M,k⟩] ↔ _
    rw [List.mem_append,rowsBefore_mem]
    constructor
    · rintro (⟨ha,hn,hcount,ht⟩|hh)
      · have hlt : r.a<M := by by_contra H; simp [n,H] at hn
        have hpa : r.a∈P := (hpos r.a).mp (by simpa [n,hlt] using hn)
        exact ⟨hpa,by simpa [n,hlt] using hcount,ht⟩
      · simp only [List.mem_singleton] at hh
        subst r
        exact ⟨hM,rfl,htM.symm⟩
    · rintro ⟨ha,hn,ht⟩
      have hle := Nat.le_of_dvd hMp (hdiv r.a ha)
      by_cases he : r.a=M
      · right
        apply List.mem_singleton.mpr
        cases r
        simp_all
      · left
        have hlt : r.a<M := lt_of_le_of_ne hle he
        exact ⟨by have := (hproper r.a ha hlt).1; omega,by simpa [n,hlt] using (hpos r.a).mpr ha,
          by simpa [n,hlt] using hn,ht⟩
  have hcomponent (c : _) : L.len c≤M :=
    Nat.le_of_dvd hMp (hdiv _ ((presentPeriods_iff_length L _).mpr ⟨c,rfl⟩))
  have hra := sum_range_cycle_fibers L (fun a=>if a<M then a else 0) 34 (by
    intro c hc
    by_cases hh : L.len c<M
    · have := (hproper _ ((presentPeriods_iff_length L _).mpr ⟨c,rfl⟩) hh).1
      omega
    · simp [hh])
  have hrord : rowOrder (rowsBefore n t 34) =
      ∑ c, if L.len c<M then L.len c else 0 := by
    rw [rowOrder_rowsBefore,←hra]
    apply Finset.sum_congr rfl
    intro a _
    unfold n
    split_ifs <;> simp [mult,Nat.mul_comm]
  have hfull : (∑ c,L.len c)=Fintype.card I := by
    have h := point_count_by_cycle L (fun _ => True)
    simpa using h.symm
  have hlcount : M*mult M=∑ c, if L.len c=M then L.len c else 0 := by
    unfold mult Symconf59.lengthCount
    rw [←Finset.sum_filter]
    have hs : (∑ c∈Finset.univ.filter (fun c=>L.len c=M),L.len c)=
        ∑ _c∈Finset.univ.filter (fun c=>L.len c=M),M := by
      apply Finset.sum_congr rfl
      intro c hc
      exact (Finset.mem_filter.mp hc).2
    rw [hs]
    simp [Nat.mul_comm]
  have horder : rowOrder (rowsBefore n t 34)+M*mult M=configOrder k := by
    rw [hrord,hlcount,←hcard,←hfull,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    have hle := hcomponent c
    by_cases he : L.len c=M
    · simp [he]
    · have hlt := lt_of_le_of_ne hle he
      simp [he,hlt]
  have hcount (p : ℕ → Prop) [DecidablePred p] : ((rs.filter (fun r=>p r.a)).map (·.n)).sum=
      (Finset.univ.filter (fun c=>p (L.len c))).card := by
    have hp := sum_range_cycle_fibers L (fun a=>if a<M ∧ p a then 1 else 0) 34 (by
      intro c hc
      by_cases hh : L.len c<M
      · have := (hproper _ ((presentPeriods_iff_length L _).mpr ⟨c,rfl⟩) hh).1
        omega
      · simp [hh])
    have hsum : (∑ a∈Finset.range 34, if p a then n a else 0)=
        ∑ c, if L.len c<M ∧ p (L.len c) then 1 else 0 := by
      rw [←hp]
      apply Finset.sum_congr rfl
      intro a _
      unfold n
      by_cases ha : a<M <;> by_cases hd : p a <;> simp [mult,ha,hd]
    have hMsum : (if p M then mult M else 0)=∑ c, if L.len c=M ∧ p (L.len c) then 1 else 0 := by
      by_cases hd : p M
      · rw [ite_eq_left hd]
        unfold mult Symconf59.lengthCount
        have he (c : _) : (if L.len c=M ∧ p (L.len c) then (1:ℕ) else 0) =
            if L.len c=M then 1 else 0 := by
          by_cases hh : L.len c=M <;> simp [hh,hd]
        simp_rw [he]
        rw [←Finset.sum_filter]
        simp
      · rw [ite_eq_right hd]
        symm
        apply Finset.sum_eq_zero
        intro c _
        by_cases hh : L.len c=M <;> simp [hh,hd]
    dsimp only [rs]
    rw [List.filter_append,List.map_append,List.sum_append,countRowsBefore,hsum]
    rw [show ((([({ a:=M,n:=mult M,t:=k } : CensusRow)]:List CensusRow).filter (fun r=>p r.a)).map (·.n)).sum =
        if p M then mult M else 0 from by by_cases hd : p M <;> simp [hd],hMsum,←Finset.sum_add_distrib]
    calc
      (∑ c, ((if L.len c<M ∧ p (L.len c) then 1 else 0)+(if L.len c=M ∧ p (L.len c) then 1 else 0))) =
          ∑ c, if p (L.len c) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        have hle := hcomponent c
        by_cases he : L.len c=M
        · simp [he]
        · have hlt := lt_of_le_of_ne hle he
          by_cases hd : p (L.len c) <;> simp [he,hlt,hd]
      _ = _ := by rw [←Finset.sum_filter]; simp
  have hpar : cumulativeParityOK rs=true := by
    unfold cumulativeParityOK
    apply List.all_eq_true.mpr
    intro r hr
    have hpa := (hmem r).mp hr
    rw [decide_eq_true_eq,hcount (fun a=>a∣r.a)]
    by_cases he : Even (selectedComponentCount L r.a)
    · right
      obtain ⟨ha,p,q,hne,hp,hq,hall⟩ := actual_even_principal_exception hA hk0 hsize r.a hpa.1 he
      refine ⟨ha,?_⟩
      let D := {c : (leaveGraph (rowLeave (k:ℤ) A) (rowLeave_diag hA) (rowLeave_symm A)).ConnectedComponent // L.len c∣r.a}
      have hu : (Finset.univ : Finset D)={p,q} := by
        ext b
        simp [hall b]
      have hd : Fintype.card D=2 := by rw [←Finset.card_univ,hu]; simp [hne]
      exact (Fintype.card_subtype (fun c => L.len c∣r.a)).symm.trans hd
    · left
      change selectedComponentCount L r.a % 2=1
      rw [Nat.even_iff] at he
      omega
  have hcommon := (actual_transition_common_periods hA hk0 hsize).1
  change P=presentPeriods R at hcommon
  have htrans : shortTransitionOK rs=true := by
    unfold shortTransitionOK
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    by_cases hl : a.a<b.a ∧ a.a∣b.a
    · rw [ite_eq_left hl]
      have hpa := (hmem a).mp ha
      have hpb := (hmem b).mp hb
      have hbR : b.a∈presentPeriods R := hcommon ▸ hpb.1
      let Q := (presentPeriods R).filter (fun c=>a.a<c ∧ c<b.a ∧ a.a∣c ∧ c∣b.a)
      let w := transitionWeight A L R
      let T := actualCoreDegree hA hk0 hsize
      have hr := actual_transition_recursion hA hk0 hsize a.a b.a ((presentPeriods_iff_point L _).mp hpa.1) hbR hl.1 hl.2
      change w a.a b.a=T b.a-T a.a-∑ c∈Q,w a.a c at hr
      have hn := (actual_transition_normalization hA hk0 hsize a.a b.a hpa.1 hbR hl.1 hl.2).2
      change (a.a:ℤ)*w a.a b.a=(b.a:ℤ)*transitionLinks A L R a.a b.a at hn
      have hdvd : (b.a:ℤ)∣(a.a:ℤ)*w a.a b.a := ⟨_,hn⟩
      have hfilt (c : ℕ) : c∈Q ↔ ∃ r∈betweenRows rs a.a b.a,r.a=c := by
        unfold Q betweenRows
        rw [Finset.mem_filter]
        constructor
        · intro h
          have hp : c∈P := hcommon.symm ▸ h.1
          let r : CensusRow := ⟨c,mult c,t c⟩
          have hm : r∈rs := (hmem r).mpr ⟨hp,rfl,rfl⟩
          exact ⟨r,List.mem_filter.mpr ⟨hm,decide_eq_true h.2⟩,rfl⟩
        · rintro ⟨r,hm,hr⟩
          have hh := List.mem_filter.mp hm
          have hp := (hmem r).mp hh.1
          subst c
          exact ⟨hcommon ▸ hp.1,decide_eq_true_eq.mp hh.2⟩
      cases hq : betweenRows rs a.a b.a with
      | nil =>
        have hQ : Q=∅ := by ext c; rw [hfilt,hq]; simp
        rw [hQ,Finset.sum_empty,sub_zero] at hr
        rw [hr] at hdvd
        change (b.a:ℤ)∣(a.a:ℤ)*(actualCoreDegree hA hk0 hsize b.a-actualCoreDegree hA hk0 hsize a.a) at hdvd
        rw [←htcast b.a hpb.1,←htcast a.a hpa.1,←hpb.2.2,←hpa.2.2] at hdvd
        exact decide_eq_true hdvd
      | cons z zs =>
        cases zs with
        | nil =>
          have hQ : Q={z.a} := by
            ext c
            rw [hfilt,hq]
            simp [eq_comm]
          have hzQ : z.a∈Q := by rw [hQ]; simp
          have hz := Finset.mem_filter.mp hzQ
          have hzP : z.a∈P := hcommon.symm ▸ hz.1
          have hzrow : z∈rs := by
            have hh : z∈betweenRows rs a.a b.a := by rw [hq]; simp
            exact (List.mem_filter.mp hh).1
          have hzp := (hmem z).mp hzrow
          have hQa : ((presentPeriods R).filter (fun c=>a.a<c ∧ c<z.a ∧ a.a∣c ∧ c∣z.a))=∅ := by
            ext c
            simp only [Finset.notMem_empty,iff_false]
            intro hc
            have hh := Finset.mem_filter.mp hc
            have hcQ : c∈Q := Finset.mem_filter.mpr ⟨hh.1,hh.2.1,
              lt_trans hh.2.2.1 hz.2.2.1,hh.2.2.2.1,dvd_trans hh.2.2.2.2 hz.2.2.2.2⟩
            rw [hQ,Finset.mem_singleton] at hcQ
            omega
          have hzrec := actual_transition_recursion hA hk0 hsize a.a z.a
            ((presentPeriods_iff_point L _).mp hpa.1) hz.1 hz.2.1 hz.2.2.2.1
          change w a.a z.a=T z.a-T a.a-∑ c∈(presentPeriods R).filter
            (fun c=>a.a<c ∧ c<z.a ∧ a.a∣c ∧ c∣z.a),w a.a c at hzrec
          rw [hQa,Finset.sum_empty,sub_zero] at hzrec
          rw [hQ,Finset.sum_singleton,hzrec] at hr
          have hwr : w a.a b.a=T b.a-T z.a := by omega
          rw [hwr] at hdvd
          change (b.a:ℤ)∣(a.a:ℤ)*(actualCoreDegree hA hk0 hsize b.a-actualCoreDegree hA hk0 hsize z.a) at hdvd
          rw [←htcast b.a hpb.1,←htcast z.a hzP,←hpb.2.2,←hzp.2.2] at hdvd
          exact decide_eq_true hdvd
        | cons q qs => rfl
    · rw [ite_eq_right hl]
  refine ⟨M,rs,candidateRows_complete k M n t (mult M) hMrange hmpos hrows horder hpar htrans,?_⟩
  intro d
  have hc := hcount (fun a=>d∣a)
  change (((rowKey rs).map (fun r=>if d∣r.1 then r.2 else 0)).sum)=_
  unfold rowKey
  rw [List.map_map]
  have he (rs' : List CensusRow) :
      (rs'.map (fun r => if d∣r.a then r.n else 0)).sum =
        ((rs'.filter (fun r=>d∣r.a)).map (·.n)).sum := by
    induction rs' with
    | nil => rfl
    | cons r rs' ih => by_cases hd : d∣r.a <;> simp [hd,ih]
  exact (he rs).trans hc
end SymconfGeneral

#print axioms SymconfGeneral.actual_census_rows

