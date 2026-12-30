import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Once a set of demanded sites is fixed, completing the row is
exactly a subset-sum question on its complement. -/
theorem demand_completion_iff {α:Type*} [DecidableEq α] (R D:Finset α)
    (w:α→ℕ) (m:ℕ) (hD:D⊆R):
    (∃ S⊆R,D⊆S ∧ m∣∑ d∈S,w d) ↔
      ∃ T⊆R\D,m∣(∑ d∈D,w d)+(∑ d∈T,w d) := by
  classical
  constructor
  · rintro ⟨S,hS,hDS,h⟩
    refine ⟨S\D,?_,?_⟩
    · intro x hx
      obtain ⟨hxS,hxD⟩:=Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hS hxS,hxD⟩
    · have hd:Disjoint D (S\D):=Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
      have he:D∪(S\D)=S:=by
        ext x
        simp only [Finset.mem_union,Finset.mem_sdiff]
        constructor
        · rintro (h|h);exact hDS h;exact h.1
        · intro hx;by_cases hh:x∈D
          · exact Or.inl hh
          · exact Or.inr ⟨hx,hh⟩
      rw [←Finset.sum_union hd,he]
      exact h
  · rintro ⟨T,hT,h⟩
    have hd:Disjoint D T:=Finset.disjoint_left.mpr (fun x hx hy=>(Finset.mem_sdiff.mp (hT hy)).2 hx)
    refine ⟨D∪T,?_,Finset.subset_union_left,?_⟩
    · exact Finset.union_subset hD (hT.trans (Finset.sdiff_subset))
    · rw [Finset.sum_union hd];exact h

def rankTenRow : Finset ℕ := {51,68,85,102,119,136,153,170,187,204,221,238,255,272}
def rankTenDemand : Finset ℕ := {68,85,119,136,170,187,221,238,255,272}
def rankTenWeight (d:ℕ):ℕ := ([6,13,7,3,5,15,2,12,14,10,4,11,8,16]:List ℕ)[d/17-3]!

theorem rank_ten_impossible :
    ¬∃ S⊆rankTenRow,rankTenDemand⊆S ∧ 17∣∑ d∈S,rankTenWeight d := by
  rw [demand_completion_iff _ _ _ _ (by decide : rankTenDemand⊆rankTenRow)]
  decide +kernel

theorem rank_ten_weight_inverse :
    ∀ d∈rankTenRow, d%17=0 ∧ (d/17*rankTenWeight d)%17=1 := by decide +kernel

def rankTenWitness (d:ℕ):Finset ℕ :=
  if d=68 then {85,119,136,170,187,204,221,238,255,272}
  else if d=85 then {51,68,102,119,136,153,170,187,204,221,238,255,272}
  else if d=119 then {68,85,136,153,170,187,221,238,255,272}
  else if d=136 then {68,85,119,153,170,187,204,221,238,255,272}
  else if d=170 then {51,68,85,102,119,136,187,221,238,255,272}
  else if d=187 then {51,68,85,102,119,136,153,170,221,238,255,272}
  else if d=221 then {51,68,85,119,136,153,170,187,204,238,255,272}
  else if d=238 then {51,68,85,119,136,153,170,187,221,255,272}
  else if d=255 then {68,85,102,119,136,153,170,187,221,238,272}
  else {68,85,102,119,136,170,187,204,221,238,255}

theorem rank_ten_deleted_possible :
    ∀ d∈rankTenDemand,rankTenWitness d⊆rankTenRow ∧
       rankTenDemand.erase d⊆rankTenWitness d ∧ 17∣∑ x∈rankTenWitness d,rankTenWeight x := by decide +kernel
theorem rank_ten_card : rankTenDemand.card=10 := by decide +kernel
#print axioms demand_completion_iff
#print axioms rank_ten_impossible
#print axioms rank_ten_weight_inverse
#print axioms rank_ten_deleted_possible
end Erdos287
