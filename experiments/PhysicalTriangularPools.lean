import ProtectedLCMDigit
open scoped BigOperators
namespace Erdos287
/-- A genuine denominator pool produced from columns with one shared
multiplier supplies the next digit for the universal LCM. -/
theorem physical_lcm_digit_menu (M p j s:ℕ) (hp:p.Prime) (hj:0<j)
    (hs:0<s) (hje:j≤Nat.log p M) (J:Finset ℕ)
    (hJ:∀ q∈J,0<q∧(s*q).Coprime p∧p^j*(s*q)≤M)
    (h:∀ t:ZMod (p^j),∃ S⊆J,(∑ q∈S,((s*q:ℕ):ZMod (p^j))⁻¹)=t):
    ∀ t:ZMod p,∃ S⊆J.image (fun q=>p^j*(s*q)),
      (∑ d∈S,((Nat.lcmUpto M/d/p^(Nat.log p M-j):ℕ):ZMod p))=t := by
  intro t
  obtain ⟨S,hS,hSum⟩:=protected_actual_digit_pool M p j hp hj hje J (fun q=>s*q)
    (fun q hq=>⟨Nat.mul_pos hs (hJ q hq).1,(hJ q hq).2⟩) h t
  refine ⟨S.image (fun q=>p^j*(s*q)),Finset.image_subset_image hS,?_⟩
  rw [Finset.sum_image]
  · exact hSum
  · intro a ha b hb he
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) he)

/-- Actual pools sorted by greatest prime-power layer are
automatically disjoint, and every subsequent pool's cleared
weights preserve the digits already corrected. -/
theorem physical_triangular_layer_pools (M n:ℕ) (P:Fin n→Finset ℕ) (p j:Fin n→ℕ)
    (hp:∀ i,(p i).Prime) (hj:∀ i,0<j i∧j i≤Nat.log (p i) M)
    (horder:∀ i k:Fin n,i<k→p k^j k<p i^j i)
    (hgeo:∀ i,∀ d∈P i,0<d∧d≤M∧d.factorization (p i)=j i∧
      ∀ r:ℕ,r.Prime → r ≠ p i → r^(d.factorization r)<p i^j i):
    (∀ i k,i≠k→Disjoint (P i) (P k)) ∧
    (∀ i,∀ d∈P i,p i^(Nat.log (p i) M-j i)∣Nat.lcmUpto M/d) ∧
    (∀ i k,i<k→∀ d∈P k,p i^(Nat.log (p i) M-j i+1)∣Nat.lcmUpto M/d) := by
  refine ⟨?_,?_,?_⟩
  · intro i k hne
    apply Finset.disjoint_left.mpr
    intro d hdi hdk
    obtain ⟨_,_,hvi,hsmalli⟩:=hgeo i d hdi
    obtain ⟨_,_,hvk,hsmallk⟩:=hgeo k d hdk
    obtain ⟨he1,he2⟩:=protected_layer_unique d (p i) (p k) (j i) (j k) (hp i) (hp k) hvi hvk hsmalli hsmallk
    rcases lt_or_gt_of_ne hne with h|h
    · have hh:=horder i k h
      rw [he1,he2] at hh
      omega
    · have hh:=horder k i h
      rw [he1,he2] at hh
      omega
  · intro i d hd
    obtain ⟨h0,hM,he,_⟩:=hgeo i d hd
    exact protected_lcm_weight_dvd M (p i) d (j i) (hp i) ⟨h0,hM⟩ he.le
  · intro i k hik d hd
    obtain ⟨h0,hM,he,hsmall⟩:=hgeo k d hd
    have hval:=protected_earlier_power_absent d (p i) (p k) (j i) (j k) (hp k) he (horder i k hik) hsmall (hp i)
    have hdiv:=protected_lcm_weight_dvd M (p i) d (j i-1) (hp i) ⟨h0,hM⟩ (by omega)
    have hh:Nat.log (p i) M-(j i-1)=Nat.log (p i) M-j i+1:=by have :=hj i;omega
    rwa [hh] at hdiv

#print axioms physical_lcm_digit_menu
#print axioms physical_triangular_layer_pools
end Erdos287
