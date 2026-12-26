import WeightedContactReduction
open scoped BigOperators
namespace Erdos287

/-- An actual prime label on a contact is not a free hypothesis: at most
    K sites can be divisible by a given prime with M<p*(K+1). -/
theorem left_contact_fiber_bound (C : Finset ℕ) (f : ℕ→ℕ) (M K p : ℕ)
    (hp : 0<p) (hcut : M<p*(K+1))
    (hC : ∀ n∈C,0<n ∧ n≤M)
    (hf : ∀ n∈C,f n∣n) :
    (C.filter (fun n=>f n=p)).card≤K := by
  have hs : C.filter (fun n=>f n=p)⊆(Finset.Icc 1 M).filter (fun n=>p∣n) := by
    intro n hn
    obtain ⟨hnC,hnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := hC n hnC
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hhi⟩,hnp ▸ hf n hnC⟩
  have hmul := multiple_sites_bound M p hp
  have hdiv : M/p≤K := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p (show K+1≤M/p by omega)
    have hh' := Nat.div_mul_le_self M p
    rw [Nat.mul_comm p (M/p)] at hh
    omega
  exact (Finset.card_le_card hs).trans (hmul.trans hdiv)

theorem right_contact_fiber_bound (C : Finset ℕ) (g : ℕ→ℕ) (M K p : ℕ)
    (hp : 0<p) (hcut : M<p*(K+1))
    (hC : ∀ n∈C,n+1≤M)
    (hg : ∀ n∈C,g n∣n+1) :
    (C.filter (fun n=>g n=p)).card≤K := by
  classical
  let S := C.filter (fun n=>g n=p)
  let F := (Finset.Icc 1 M).filter (fun n=>p∣n)
  have hs : S.card≤F.card := by
    apply Finset.card_le_card_of_injOn (fun n:ℕ=>n+1)
    · intro n hn
      obtain ⟨hnC,hnp⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos n,hC n hnC⟩,hnp ▸ hg n hnC⟩
    · intro a ha b hb he
      dsimp at he
      omega
  have hdiv : M/p≤K := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p (show K+1≤M/p by omega)
    have hh' := Nat.div_mul_le_self M p
    rw [Nat.mul_comm p (M/p)] at hh
    omega
  exact hs.trans ((multiple_sites_bound M p hp).trans hdiv)

#print axioms left_contact_fiber_bound
#print axioms right_contact_fiber_bound
end Erdos287
