import CompactDemandToggleMonotone
import Mathlib.Combinatorics.Additive.CauchyDavenport
open scoped BigOperators Pointwise
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def subsetWeights {α:Type*} [DecidableEq α] (p:ℕ) (F:Finset α) (w:α→ℕ):Finset (ZMod p):=
  F.powerset.image (fun U=>((∑ x∈U,w x:ℕ):ZMod p))

def witnessAnchors {α:Type*} [DecidableEq α] (p:ℕ) (D F:Finset α)
    (w:α→ℕ) (T:α→Finset α):Finset (ZMod p):=
  D.image (fun d=>(((∑ x∈D,w x)+(∑ x∈T d\F,w x):ℕ):ZMod p))

theorem demand_toggle_replace {α:Type*} [DecidableEq α] (T F U:Finset α)
    (hU:U⊆F):demandToggle T (demandToggle (T∩F) U)=T\F∪U := by
  ext x
  have hh: x∈U→x∈F:=fun h=>hU h
  simp only [demandToggle,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

theorem demand_anchor_sum_subset {α:Type*} [DecidableEq α] (p:ℕ) [Fact p.Prime]
    (R D F:Finset α) (w:α→ℕ) (T:α→Finset α)
    (hT:∀ d∈D,T d⊆R\D) (hF:F⊆R\D):
    witnessAnchors p D F w T + subsetWeights p F w ⊆
      (shiftedDemandResidues R D w p).image (fun r:ℕ=>(r:ZMod p)) := by
  classical
  intro r hr
  obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hr
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hb
  have hUF:U⊆F:=Finset.mem_powerset.mp hU
  let V:=T d\F∪U
  have hV:V⊆R\D:=Finset.union_subset (Finset.sdiff_subset.trans (hT d hd)) (hUF.trans hF)
  let N:ℕ:=(∑ x∈D,w x)+(∑ x∈V,w x)
  refine Finset.mem_image.mpr ⟨N%p,Finset.mem_image.mpr ⟨V,Finset.mem_powerset.mpr hV,rfl⟩,?_⟩
  rw [ZMod.natCast_mod]
  have hdj:Disjoint (T d\F) U:=Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp hx).2 (hUF hy))
  dsimp [N,V]
  rw [Finset.sum_union hdj]
  push_cast
  ring

theorem demand_anchor_reflection_subset {α:Type*} [DecidableEq α] (p:ℕ) [Fact p.Prime]
    (R D F:Finset α) (w:α→ℕ) (T:α→Finset α)
    (hD:D⊆R) (hT:∀ d∈D,T d⊆R\D) (hF:F⊆R\D):
    (witnessAnchors p D F w T ∪
      (witnessAnchors p D F w T).image (fun a=>(demandCentre R D w:ZMod p)-
        ((∑ x∈F,w x:ℕ):ZMod p)-a)) + subsetWeights p F w ⊆
      (shiftedDemandResidues R D w p).image (fun r:ℕ=>(r:ZMod p)) := by
  classical
  intro r hr
  obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hr
  rcases Finset.mem_union.mp ha with ha|ha
  · exact demand_anchor_sum_subset p R D F w T hT hF (Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩)
  · obtain ⟨a',ha',rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hb
    have hUF:U⊆F:=Finset.mem_powerset.mp hU
    let V:=F\U
    have hV:V⊆F:=Finset.sdiff_subset
    have hsum:(∑ x∈U,w x)+(∑ x∈V,w x)=∑ x∈F,w x:=by
      rw [←Finset.sum_union (Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp hy).2 hx))]
      congr 1
      ext x
      simp only [V,Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (h|h);exact hUF h;exact h.1
      · intro hx;by_cases h:x∈U
        · exact Or.inl h
        · exact Or.inr ⟨hx,h⟩
    have hval:((∑ x∈V,w x:ℕ):ZMod p)∈subsetWeights p F w:=
      Finset.mem_image.mpr ⟨V,Finset.mem_powerset.mpr hV,rfl⟩
    have hz:=demand_anchor_sum_subset p R D F w T hT hF
      (Finset.mem_add.mpr ⟨a',ha',_,hval,rfl⟩)
    obtain ⟨q,hq,hEq⟩:=Finset.mem_image.mp hz
    have hp:0 < p:=(Fact.out : p.Prime).pos
    have hqlt:q < p:=by
      obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hq
      exact Nat.mod_lt _ hp
    have hqr:=shifted_reflect_mem R D w p hp hD q hq
    refine Finset.mem_image.mpr ⟨demandReflect p (demandCentre R D w) q,hqr,?_⟩
    have hh:=congrArg (fun n:ℕ=>(n:ZMod p)) (demand_reflect_mod p (demandCentre R D w) q hp hqlt)
    rw [ZMod.natCast_mod,ZMod.natCast_mod,Nat.cast_add,hEq] at hh
    have hs:((∑ x∈U,w x:ℕ):ZMod p)+((∑ x∈V,w x:ℕ):ZMod p)=((∑ x∈F,w x:ℕ):ZMod p):=by rw [←Nat.cast_add,hsum]
    linear_combination hh - hs

#print axioms demand_toggle_replace
#print axioms demand_anchor_sum_subset
#print axioms demand_anchor_reflection_subset
end Erdos287
