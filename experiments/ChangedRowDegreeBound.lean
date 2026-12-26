import SimpleHighContacts
open scoped BigOperators
namespace Erdos287

/-- Degree budget via an explicit choice of an adjacent changed
    neighbor for every nonisolated row site. Injectivity follows
    from the unique unordered contact between distinct prime labels. -/
theorem changed_row_degree_bound (X:Finset ℕ) (label:ℕ→ℕ)
    (p M:ℕ) (N:Finset ℕ) (f:ℕ→ℕ)
    (hX:∀ n∈X,0<n ∧ n≤M ∧ label n∣n)
    (hN:∀ n∈X,label n=p→(∃ v∈X,n+1=v∨v+1=n)→
      f n∈X ∧ (n+1=f n∨f n+1=n) ∧ label (f n)∈N)
    (hc:∀ q∈N,Nat.Coprime p q ∧ 2*M<p*q)
    (hPN:p∉N) :
    ((X.filter (fun n=>label n=p)).filter
      (fun n=>∃ v∈X,n+1=v∨v+1=n)).card≤N.card := by
  classical
  let C := (X.filter (fun n=>label n=p)).filter (fun n=>∃ v∈X,n+1=v∨v+1=n)
  apply Finset.card_le_card_of_injOn (fun n=>label (f n))
  · intro n hn
    obtain ⟨hrow,hnadj⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnX,hnp⟩ := Finset.mem_filter.mp hrow
    exact (hN n hnX hnp hnadj).2.2
  · intro n hn m hm he
    obtain ⟨hrow,hnadj⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnX,hnp⟩ := Finset.mem_filter.mp hrow
    obtain ⟨hrow',hmadj⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmX,hmp⟩ := Finset.mem_filter.mp hrow'
    obtain ⟨nfX,hnf,hnN⟩ := hN n hnX hnp hnadj
    obtain ⟨mfX,hmf,hmN⟩ := hN m hmX hmp hmadj
    have hq := hc (label (f n)) hnN
    have hqne:label (f n)≠p := fun he=>hPN (he ▸ hnN)
    have hnd : p∣n := hnp ▸ (hX n hnX).2.2
    have hmd : p∣m := hmp ▸ (hX m hmX).2.2
    have hnf' : label (f n)∣f n := (hX _ nfX).2.2
    change label (f n)=label (f m) at he
    have hmf' : label (f n)∣f m := he.symm ▸ (hX _ mfX).2.2
    have hnM := (hX n hnX).2.1
    have hmM := (hX m hmX).2.1
    have hnfM := (hX _ nfX).2.1
    have hmfM := (hX _ mfX).2.1
    rcases hnf with hnf|hnf <;> rcases hmf with hmf|hmf
    · have heq:=high_contact_simple p (label (f n)) M n m hq.1 hq.2
        (by omega) (by omega) (Or.inl ⟨hnd,hnf ▸ hnf'⟩) (Or.inl ⟨hmd,hmf ▸ hmf'⟩)
      exact heq
    · exact (contact_opposite_orientation_impossible p (label (f n)) M n (f m)
        hq.1 hq.2 (by omega) (by omega) hnd (hnf ▸ hnf') hmf' (by rw [hmf]; exact hmd)).elim
    · exact (contact_opposite_orientation_impossible p (label (f n)) M m (f n)
        hq.1 hq.2 (by omega) (by omega) hmd (hmf ▸ hmf') hnf' (by rw [hnf]; exact hnd)).elim
    · have heq:=high_contact_simple p (label (f n)) M (f n) (f m) hq.1 hq.2
        (by omega) (by omega) (Or.inr ⟨hnf',by rw [hnf]; exact hnd⟩) (Or.inr ⟨hmf',by rw [hmf]; exact hmd⟩)
      omega

#print axioms changed_row_degree_bound
end Erdos287
