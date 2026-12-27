import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- If the total blocked incidence budget is small, most rows retain
at least a specified number of available sites. -/
theorem protected_contact_average (Q:Finset ℕ) (J:ℕ→Finset ℕ)
    (bad:ℕ→ℕ→Prop) [DecidableRel bad] (K B:ℕ)
    (hsize:∀ q∈Q,2*K≤(J q).card)
    (hbudget:∑ q∈Q,((J q).filter (bad q)).card≤B):
    (Q.filter (fun q=>((J q).filter (fun j=>¬bad q j)).card<K)).card*K≤B := by
  classical
  let E:=Q.filter (fun q=>((J q).filter (fun j=>¬bad q j)).card<K)
  have hE:∀ q∈E,K≤((J q).filter (bad q)).card:=by
    intro q hq
    obtain ⟨hqQ,hsmall⟩:=Finset.mem_filter.mp hq
    have he:=Finset.card_filter_add_card_filter_not (s:=J q) (p:=bad q)
    have hs:=hsize q hqQ
    omega
  calc
    E.card*K = ∑ _q∈E,K := by simp
    _ ≤ ∑ q∈E,((J q).filter (bad q)).card := Finset.sum_le_sum hE
    _ ≤ ∑ q∈Q,((J q).filter (bad q)).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ B := hbudget

/-- A protected site's two neighbors never belong to a second row's
reserve if all reserve sites have one common parity. -/
theorem common_parity_separated (Q:Finset ℕ) (J:ℕ→Finset ℕ) (ε:ℕ)
    (h:∀ q∈Q,∀ d∈J q,d%2=ε):
    ∀ d∈Q.biUnion J,d+1∉Q.biUnion J := by
  classical
  intro d hd hu
  obtain ⟨q,hq,hqd⟩:=Finset.mem_biUnion.mp hd
  obtain ⟨r,hr,hrd⟩:=Finset.mem_biUnion.mp hu
  have h1:=h q hq d hqd
  have h2:=h r hr (d+1) hrd
  omega

#print axioms protected_contact_average
#print axioms common_parity_separated
end Erdos287
