import PengPrimeAnchorCRT
namespace Erdos287
/-- For any modulus, every residue class except one is an
independent set in a compatible translated contact graph.
This applies to composite moduli as well as prime powers. -/
theorem peng_nonzero_residue_independent (A:Finset ℕ) (E:ℕ→ℕ→Prop)
    (u q r:ℕ) (hq:0<q)
    (hdiv:∀ a∈A,∀ b∈A,a<b→E a b→b-a∣u+a)
    (hsym:∀ a∈A,∀ b∈A,E a b→E b a)
    (hcap:∀ S⊆A,(∀ a∈S,∀ b∈S,a≠b→¬E a b)→S.card≤r)
    (c:ℕ) (hc:c≠0):
    (A.filter (fun a=>(u+a)%q=c)).card≤r := by
  apply hcap _ (Finset.filter_subset _ _)
  intro a ha b hb hne he
  obtain ⟨haA,haC⟩:=Finset.mem_filter.mp ha
  obtain ⟨hbA,hbC⟩:=Finset.mem_filter.mp hb
  have heq:u+a≡u+b [MOD q]:=haC.trans hbC.symm
  have hab:a≡b [MOD q]:=Nat.ModEq.add_left_cancel' u heq
  rcases lt_or_gt_of_ne hne with h|h
  · have hqD:q∣b-a:=(Nat.modEq_iff_dvd' h.le).mp hab
    have hd:=hqD.trans (hdiv a haA b hbA h he)
    exact hc (haC.symm.trans (Nat.mod_eq_zero_of_dvd hd))
  · have hqD:q∣a-b:=(Nat.modEq_iff_dvd' h.le).mp hab.symm
    have hd:=hqD.trans (hdiv b hbA a haA h (hsym a haA b hbA he))
    exact hc (hbC.symm.trans (Nat.mod_eq_zero_of_dvd hd))
#print axioms peng_nonzero_residue_independent
end Erdos287
