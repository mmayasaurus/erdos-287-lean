import HighPrimeMenus
open scoped BigOperators
/-- Finite Rosa-style high test: only active sites in each row,
endpoint choices, and clauses on adjacent active sites remain.
This theorem does not depend on the asymptotic lifting claim. -/
theorem high_prime_menu_iff {R : Type*} [DecidableEq R]
    (rows : Finset R) (m : R→ℕ) (a b D K : ℕ) (hab : a≤b)
    (hc : (rows:Set R).Pairwise (fun i j=>IsCoprime (m i) (m j))) :
    (∃ S⊆Finset.Icc a b,gapSafe S a b ∧ (∑ n∈S,D/n)%(∏ r∈rows,m r)=K%(∏ r∈rows,m r)) ↔
    ∃ X⊆rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r)),
      (a∈rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r))→a∈X) ∧
      (b∈rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r))→b∈X) ∧
      (∀ i, a ≤ i → i < b  → i ∈ rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r))→
        i+1∈rows.biUnion (fun r=>highSupport (Finset.Icc a b) D (m r)) → i ∈ X ∨ i+1∈X) ∧
      (∀ r∈rows,(∑ n∈X∩highSupport (Finset.Icc a b) D (m r),D/n)%(m r)=K%(m r)) := by
  classical
  let I := Finset.Icc a b
  let P := ∏ r∈rows,m r
  let H := rows.biUnion (fun r=>highSupport I D (m r))
  have hH : highSupport I D P=H := high_support_product_eq rows m I D hc
  have hHI : H⊆I := by rw [←hH];exact Finset.filter_subset _ _
  rw [high_congruence_mask_iff I a b D P K]
  constructor
  · rintro ⟨X,hX,hg,hr⟩
    obtain ⟨ha,hb,hp⟩ := (high_restore_geometry a b D P hab X hX).mp hg
    rw [hH] at hX ha hb hp
    exact ⟨X,hX,ha,hb,hp,(high_product_rows_iff rows m I X D K hc (hX.trans hHI)).mp hr⟩
  · rintro ⟨X,hX,ha,hb,hp,hr⟩
    have hXi : X⊆I := hX.trans hHI
    change X⊆H at hX
    change (a∈H→a∈X) at ha
    change (b∈H→b∈X) at hb
    change (∀ i, a ≤ i → i < b → i ∈ H → i+1 ∈ H → i ∈ X ∨ i+1 ∈ X) at hp
    rw [←hH] at hX ha hb hp
    exact ⟨X,hX,(high_restore_geometry a b D P hab X hX).mpr ⟨ha,hb,hp⟩,
      (high_product_rows_iff rows m I X D K hc hXi).mpr hr⟩
#print axioms high_prime_menu_iff
