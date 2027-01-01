import CompactCoverProduct
namespace Erdos287.CompactPole
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def contact1000Triples:List (ℕ×ℕ×ℕ):=
 [(151,907,906),(181,151,905),(193,773,772),(241,181,723),(241,193,964),
  (257,193,771),(271,181,542),(541,271,541),(907,227,907)]
def contact1000Edges:List (ℕ×ℕ) := contact1000Triples.map fun x=>(x.1,x.2.1)
def contact1000Vertices:Finset ℕ := {151,181,193,227,241,257,271,541,773,907}
theorem contact1000_optimum:
    ∀ C∈coverChoices contact1000Edges,8586426601≤∏ p∈C,p := by decide +kernel
theorem contact1000_debt (S:Finset ℕ) (a:ℕ) (ha:0<a) (ha':a≤500)
    (hS:S⊆Finset.Icc a 1000) (hg:compactGapSafe S a 1000):
    8586426601≤(gridMass S).den := by
  have hE:∀ e∈contact1000Edges,e.1∣(gridMass S).den∨e.2∣(gridMass S).den:=by
    intro e he
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp he
    have h:∀ t∈contact1000Triples,t.1.Prime∧t.2.1.Prime∧
      poleBudget (1000/t.1)<t.1∧poleBudget (1000/t.2.1)<t.2.1∧
      500≤t.2.2∧t.2.2<1000∧t.1∣t.2.2∧t.2.1∣t.2.2+1:=by decide +kernel
    obtain ⟨hp,hq,hbp,hbq,hlo,hhi,hl,hr⟩:=h t ht
    exact grid_contact_prime_factor S a 1000 _ _ _ _ t.2.2
      hp hq le_rfl le_rfl hbp hbq
      (fun d hd=>by have hh:=Finset.mem_Icc.mp (hS hd);omega) hg
      (ha'.trans hlo) hhi hl hr
  have h:=contact_cover_bound contact1000Edges contact1000Vertices (gridMass S).den 8586426601
    hE (by decide +kernel) contact1000_optimum (by decide +kernel)
  have hd:=distinct_primes_product_dvd contact1000Vertices (gridMass S).den (by decide +kernel)
  exact h.trans (Nat.le_of_dvd (Rat.den_pos _) hd)
#print axioms contact1000_optimum
#print axioms contact1000_debt
end Erdos287.CompactPole
