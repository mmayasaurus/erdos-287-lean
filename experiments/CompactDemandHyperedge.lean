import CompactDemandRank
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- An impossible demand set transfers to a positive disjunction
on the neighbors: if each demanded site has a neighbor, at least
one of those neighbors must be selected. -/
theorem demand_neighbor_clause (R D S:Finset ℕ) (w:ℕ→ℕ) (m:ℕ) (choose neighbor:ℕ→ℕ)
    (hS:S⊆R) (hm:m∣∑ d∈S,w d)
    (hbad:¬∃ T⊆R,D⊆T ∧ m∣∑ d∈T,w d)
    (hgap:∀ d∈D,d∈S ∨ choose (neighbor d)=1):
    ∃ d∈D,choose (neighbor d)=1 := by
  classical
  by_contra! h
  have hD:D⊆S:=by
    intro d hd
    exact (hgap d hd).resolve_right (h d hd)
  exact hbad ⟨S,hS,hD,hm⟩

theorem rank_ten_neighbor_clause (S:Finset ℕ) (choose neighbor:ℕ→ℕ)
    (hS:S⊆rankTenRow) (hm:17∣∑ d∈S,rankTenWeight d)
    (hgap:∀ d∈rankTenDemand,d∈S ∨ choose (neighbor d)=1):
    ∃ d∈rankTenDemand,choose (neighbor d)=1 :=
  demand_neighbor_clause rankTenRow rankTenDemand S rankTenWeight 17 choose neighbor hS hm rank_ten_impossible hgap

/-- A family of demand clauses can be charged to distinct neighbors
using a capacity budget; weighted overlaps may be counted separately. -/
theorem demand_clause_cover_budget {ι:Type*} [DecidableEq ι]
    (I B:Finset ι) (D:ι→Finset ι) (k:ℕ)
    (h:∀ i∈I,∃ x∈D i,x∈B)
    (hcap:∀ x∈B,(I.filter (fun i=>x∈D i)).card≤k):
    I.card≤B.card*k := by
  classical
  have h1:∀ i∈I,1≤(B.filter (fun x=>x∈D i)).card:=by
    intro i hi
    obtain ⟨x,hx,hB⟩:=h i hi
    exact Finset.one_le_card.mpr ⟨x,Finset.mem_filter.mpr ⟨hB,hx⟩⟩
  calc
    I.card=∑ i∈I,1:=by simp
    _≤∑ i∈I,(B.filter (fun x=>x∈D i)).card:=Finset.sum_le_sum h1
    _=∑ x∈B,(I.filter (fun i=>x∈D i)).card:=by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _≤∑ x∈B,k:=Finset.sum_le_sum hcap
    _=B.card*k:=by simp
#print axioms demand_neighbor_clause
#print axioms rank_ten_neighbor_clause
#print axioms demand_clause_cover_budget
end Erdos287
