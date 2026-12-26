import ShortPoolForcedOmission
open scoped BigOperators
namespace Erdos287

/-- A deletion-only gap-preserving sequence cannot begin with two
neighboring sites both excluded by the high-factor filter. This
is exactly the missing local geometric hypothesis in a Croot-style
descending correction sweep. -/
theorem deletion_contact_permanent (S A:Finset ℕ) (a M d:ℕ)
    (hA:A⊆S) (hno:d∉S) (hno₂:d+1∉S)
    (had:a≤d) (hdM:d<M) : ¬gapSafe A a M := by
  intro hg
  exact (hg.2.2 d had hdM).elim (fun h=>hno (hA h)) (fun h=>hno₂ (hA h))

theorem large_factor_deletion_contact (S A:Finset ℕ) (a M Y p q d:ℕ)
    (hA:A⊆S) (hfilter:∀ n∈S,∀ r:ℕ,r.Prime → r∣n → r≤Y)
    (hp:p.Prime) (hq:q.Prime) (hpY:Y<p) (hqY:Y<q)
    (hpd:p∣d) (hqd:q∣d+1) (had:a≤d) (hdM:d<M) :
    ¬gapSafe A a M := by
  apply deletion_contact_permanent S A a M d hA _ _ had hdM
  · intro hd
    exact (not_le_of_gt hpY) (hfilter d hd p hp hpd)
  · intro hd
    exact (not_le_of_gt hqY) (hfilter _ hd q hq hqd)

/-- Conversely, a finite omission trajectory stays gap valid provided
every new deletion has all its neighbors retained after the step
and leaves the endpoints untouched. -/
theorem deletion_step_preserves_gap (A:Finset ℕ) (a M n:ℕ)
    (hg:gapSafe A a M) (hn:a<n ∧ n<M)
    (hl:n-1∈A) (hr:n+1∈A) :
    gapSafe (A.erase n) a M := by
  refine ⟨Finset.mem_erase.mpr ⟨by omega,hg.1⟩,
    Finset.mem_erase.mpr ⟨by omega,hg.2.1⟩,?_⟩
  intro d had hdM
  by_cases hd:d=n
  · right
    exact Finset.mem_erase.mpr ⟨by omega,by simpa [hd] using hr⟩
  · by_cases he:d+1=n
    · left
      have hdn:d=n-1:=by omega
      exact Finset.mem_erase.mpr ⟨hd,by simpa [hdn] using hl⟩
    · rcases hg.2.2 d had hdM with h|h
      · exact Or.inl (Finset.mem_erase.mpr ⟨hd,h⟩)
      · exact Or.inr (Finset.mem_erase.mpr ⟨he,h⟩)
#print axioms deletion_contact_permanent
#print axioms large_factor_deletion_contact
#print axioms deletion_step_preserves_gap
end Erdos287
