import ProtectedCarrierLCM
open scoped BigOperators
namespace Erdos287
/-- Counting elimination: choose a surviving carrier in each
base-digit fiber even if the blocked set is large globally. -/
theorem per_digit_surviving_carrier {ι:Type*} [DecidableEq ι]
    (P:Finset ι) (C:ι→Finset ℕ) (F:Finset ℕ) (K:ℕ)
    (h:∀ q∈P,((C q).filter (fun d=>K*d∈F∨K*d-1∈F∨K*d+1∈F)).card<(C q).card):
    ∀ q∈P,∃ d∈C q,K*d∉F∧K*d-1∉F∧K*d+1∉F := by
  classical
  intro q hq
  by_contra! hn
  have he:(C q).filter (fun d=>K*d∈F∨K*d-1∈F∨K*d+1∈F)=C q:=by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · exact fun hh=>hh.1
    · intro hd
      exact ⟨hd,by tauto⟩
  have hh:=h q hq
  rw [he] at hh
  omega
/-- If each digit's candidate carrier set has a strict local loss
budget, then the whole required LCM grid survives. -/
theorem per_digit_lcm_survives (P U F:Finset ℕ) (C:ℕ→Finset ℕ) (K Q:ℕ)
    (hQ:Q∣P.lcm id) (hC:∀ q∈P,C q⊆U)
    (hd:∀ q∈P,∀ d∈C q,q∣d)
    (h:∀ q∈P,((C q).filter (fun d=>K*d∈F∨K*d-1∈F∨K*d+1∈F)).card<(C q).card):
    Q∣(U.filter (fun d=>K*d∉F∧K*d-1∉F∧K*d+1∉F)).lcm id := by
  apply protected_grid_lcm Q P U F K hQ
  intro q hq
  obtain ⟨d,hm,h0,h1,h2⟩:=per_digit_surviving_carrier P C F K h q hq
  exact ⟨d,hC q hq hm,hd q hq d hm,h0,h1,h2⟩
/-- Exact mass correction from a residue mod the common grid is
valid when both candidate numerator and target are less than the
grid modulus. There is no ambiguity from integer translates. -/
theorem exact_grid_remainder_unique (Q x t:ℕ)
    (hx:x<Q) (ht:t<Q) (hm:x%Q=t%Q):x=t:=by
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt ht] at hm
#print axioms per_digit_surviving_carrier
#print axioms per_digit_lcm_survives
#print axioms exact_grid_remainder_unique
end Erdos287

