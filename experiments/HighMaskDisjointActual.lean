import HighMaskZeroFreeBound
import HighPrimeDisjoint
open scoped BigOperators
namespace Erdos287

/-- Pairwise disjoint high supports suffice to label sites uniquely;
    no external arbitrary labeling assumption is needed. A maximal
    passing mask must have fewer omitted sites in each row than the modulus. -/
theorem high_mask_disjoint_row_bound
    (rows : Finset ℕ) (m : ℕ → ℕ) (a b D : ℕ) (ha : 0<a)
    (hm : ∀ r∈rows,0<m r)
    (hd : ∀ r∈rows,∀ s∈rows,r≠s →
      Disjoint (highSupport (Finset.Icc a b) D (m r))
        (highSupport (Finset.Icc a b) D (m s)))
    (hex : ∃ S ⊆ Finset.Icc a b, gapSafe S a b ∧
      ∀ r ∈ rows, (∑ n∈S,D/n)%(m r)=D%(m r)) :
    ∃ S ⊆ Finset.Icc a b, gapSafe S a b ∧
      (∀ r ∈ rows, (∑ n∈S,D/n)%(m r)=D%(m r)) ∧
      ∀ r ∈ rows, (highSupport (Finset.Icc a b) D (m r) \ S).card+1≤m r := by
  classical
  let U := Finset.Icc a b
  let A := fun r=>highSupport U D (m r)
  let idx := fun n : ℕ => if h : ∃ r∈rows,n∈A r then Classical.choose h else 0
  have hidx (r n : ℕ) (hr : r∈rows) (hn : n∈A r) : idx n=r := by
    have he : ∃ s∈rows,n∈A s := ⟨r,hr,hn⟩
    dsimp [idx]
    rw [dif_pos he]
    have hs := Classical.choose_spec he
    by_contra hne
    exact (Finset.disjoint_left.mp (hd _ hs.1 r hr hne)) hs.2 hn
  have hsup : ∀ r ∈ rows, ∀ n ∈ U, idx n ≠ r → m r ∣ D/n := by
    intro r hr n hn he
    by_contra hdiv
    exact he (hidx r n hr (Finset.mem_filter.mpr ⟨hn,hdiv⟩))
  obtain ⟨S,hS,hg,hs,hfree⟩ := high_mask_maximal_actual rows m idx a b D hsup hex
  refine ⟨S,hS,hg,hs,?_⟩
  intro r hr
  let H := A r \ S
  letI : NeZero (m r) := ⟨(hm r hr).ne'⟩
  have hpos : 0∉H := by
    intro hz
    have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1
    omega
  have hz : ∀ T⊆H,T.Nonempty → (∑ n∈T,((D/n:ℕ):ZMod (m r)))≠0 := by
    intro T hT hn hz
    have hTU : T⊆U\S := by
      intro n hn
      obtain ⟨hnA,hnS⟩ := Finset.mem_sdiff.mp (hT hn)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hnA).1,hnS⟩
    have hrow : ∀ n∈T,idx n=r := fun n hn=>hidx r n hr (Finset.mem_sdiff.mp (hT hn)).1
    have hne := hfree r hr T hTU hn hrow
    apply hne
    rw [←Nat.cast_sum] at hz
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hh := zero_free_card_bound H (fun n=>((D/n:ℕ):ZMod (m r))) hpos hz
  simpa [ZMod.card] using hh

#print axioms high_mask_disjoint_row_bound
end Erdos287
