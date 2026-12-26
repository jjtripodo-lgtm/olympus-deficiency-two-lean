module
public import FiniteNormConic

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
section
namespace SymconfGeneral.FiniteTrace
open scoped BigOperators
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem norm_nonzero_fiber_card (l : F) (ha : ∀ x : F×F, normQuad l x=0 → x=0)
    (hn : (2:F)≠0 ∨ l≠0) (x : F×F) (hx : normQuad l x≠0) :
    Fintype.card {y : F×F // normQuad l y=normQuad l x}=Fintype.card F+1 := by
  rw [←Fintype.card_congr (normFiberEquiv l x hx),←Fintype.card_congr (normOneEquiv l ha hn),Fintype.card_option]

theorem norm_surjective (l : F) (ha : ∀ x : F×F, normQuad l x=0 → x=0)
    (hn : (2:F)≠0 ∨ l≠0) : Function.Surjective (normQuad l) := by
  classical
  let s : Finset F := Finset.univ.image (normQuad l)
  let q := Fintype.card F
  have hzero : (0:F)∈s := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simp [normQuad]⟩
  have hcard := Finset.card_eq_sum_card_image (normQuad l) (Finset.univ : Finset (F×F))
  change (Finset.univ : Finset (F×F)).card=∑ b∈s,(Finset.univ.filter (fun a : F×F=>normQuad l a=b)).card at hcard
  have hpos : 0<s.card := Finset.card_pos.mpr ⟨0,hzero⟩
  have hf (b : F) (hb : b∈s.erase 0) :
      (Finset.univ.filter (fun a : F×F=>normQuad l a=b)).card=q+1 := by
    obtain ⟨hb0,hbs⟩ := Finset.mem_erase.mp hb
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hbs
    rw [←he,←Fintype.card_subtype]
    exact norm_nonzero_fiber_card l ha hn x (he ▸ hb0)
  have hf0 : (Finset.univ.filter (fun a : F×F=>normQuad l a=0)).card=1 := by
    have he : Finset.univ.filter (fun a : F×F=>normQuad l a=0) = {0} := by
      ext z
      simp
      exact ⟨ha z,fun h=>by rw [h];simp [normQuad]⟩
    rw [he,Finset.card_singleton]
  have hs : s.card≤q := Finset.card_le_univ _
  rw [←Finset.insert_erase hzero,Finset.sum_insert (Finset.notMem_erase _ _)] at hcard
  rw [hf0,Finset.sum_congr rfl hf,Finset.sum_const,Finset.card_erase_of_mem hzero,
      Finset.card_univ,Fintype.card_prod] at hcard
  have hc : q*q=1+(s.card-1)*(q+1) := by simpa [q,nsmul_eq_mul] using hcard
  have hq : 0<q := Fintype.card_pos
  have hq' : q*q=1+(q-1)*(q+1) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    rw [hm]
    simp
    ring
  have he : (s.card-1)*(q+1)=(q-1)*(q+1) := by omega
  have he' : s.card-1=q-1 := Nat.eq_of_mul_eq_mul_right (by omega) he
  have hsc : s.card=Fintype.card F := by change s.card=q; omega
  have hu : s=Finset.univ := Finset.eq_univ_of_card s hsc
  intro u
  have h : u∈s := by rw [hu]; simp
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
  exact ⟨x,hx⟩

theorem norm_fiber_card (l : F) (ha : ∀ x : F×F, normQuad l x=0 → x=0)
    (hn : (2:F)≠0 ∨ l≠0) (u : F) (hu : u≠0) :
    Fintype.card {y : F×F // normQuad l y=u}=Fintype.card F+1 := by
  obtain ⟨x,hx⟩ := norm_surjective l ha hn u
  rw [←hx]
  exact norm_nonzero_fiber_card l ha hn x (hx ▸ hu)

end SymconfGeneral.FiniteTrace
#print axioms SymconfGeneral.FiniteTrace.norm_surjective
#print axioms SymconfGeneral.FiniteTrace.norm_fiber_card

