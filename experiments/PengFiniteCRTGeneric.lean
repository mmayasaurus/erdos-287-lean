import PengGcdLcmGeneric
namespace Erdos287
/-- Pairwise gcd compatibility is both necessary and sufficient
for an arbitrarily large finite collection of noncoprime congruences. -/
theorem peng_finset_modEq_lcm_generic {ι:Type*} [DecidableEq ι] (E:Finset ι) (d:ι→ℕ) (x y:ℕ)
  (h:∀ i∈E,x≡y [MOD d i]):x≡y [MOD E.lcm d] := by
  induction E using Finset.induction_on with
  | empty=>simpa using (Nat.modEq_one : x≡y [MOD 1])
  | @insert i E hi ih=>
    rw [Finset.lcm_insert]
    exact Nat.mod_lcm (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem peng_finite_crt_generic {ι:Type*} [DecidableEq ι] (E:Finset ι) (a d:ι→ℕ)
    (hD:∀ i∈E,0<d i)
    (hpair:∀ i∈E,∀ j∈E,a i≡a j [MOD Nat.gcd (d i) (d j)]):
    ∃ x:ℕ,∀ i∈E,x≡a i [MOD d i] := by
  induction E using Finset.induction_on with
  | empty=>exact ⟨0,by simp⟩
  | @insert i E hi ih=>
    have hd:0<d i:=hD i (Finset.mem_insert_self _ _)
    have he:∀ j∈E,0<d j:=fun j hj=>hD j (Finset.mem_insert_of_mem hj)
    obtain ⟨x,hx⟩:=ih he (fun j hj k hk=>hpair j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    have hxc:x≡a i [MOD Nat.gcd (E.lcm d) (d i)] := by
      rw [peng_gcd_finset_lcm_generic E d (d i) hd he]
      apply peng_finset_modEq_lcm_generic
      intro j hj
      exact ((hx j hj).of_dvd (Nat.gcd_dvd_left (d j) (d i))).trans
        (hpair j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _))
    let y:=Nat.chineseRemainder' hxc
    refine ⟨y,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact y.prop.2
    · exact (y.prop.1.of_dvd (Finset.dvd_lcm hj)).trans (hx j hj)
#print axioms peng_finset_modEq_lcm_generic
#print axioms peng_finite_crt_generic
end Erdos287
