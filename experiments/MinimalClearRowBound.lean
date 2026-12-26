import HighMaskMinimalActual
import HighMaskDisjointActual
open scoped BigOperators
namespace Erdos287

noncomputable def clearRow (S : Finset ℕ) (a b D m r : ℕ) : Finset ℕ :=
  (highSupport (Finset.Icc a b) D m).filter (fun n=>ClearSite S a b n ∧ n%2=r)

/-- For a cardinality-minimal passing mask, each parity class of
    simultaneously deletable clear sites in a disjoint row is
    zero-sum-free. The parity condition is essential. -/
theorem minimal_clear_row_bound
    (rows : Finset ℕ) (m : ℕ→ℕ) (a b D : ℕ) (ha:0<a)
    (hm : ∀ r∈rows,0<m r)
    (hd : ∀ r∈rows,∀ s∈rows,r≠s→
       Disjoint (highSupport (Finset.Icc a b) D (m r))
         (highSupport (Finset.Icc a b) D (m s)))
    (hex : ∃ S⊆Finset.Icc a b,gapSafe S a b ∧
      ∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)) :
    ∃ S⊆Finset.Icc a b,gapSafe S a b ∧
      (∀ r∈rows,(∑ n∈S,D/n)%(m r)=D%(m r)) ∧
      ∀ r∈rows,∀ k, (clearRow S a b D (m r) k).card+1≤m r := by
  classical
  let U := Finset.Icc a b
  let A := fun r=>highSupport U D (m r)
  let idx := fun n : ℕ=>if h:∃ r∈rows,n∈A r then Classical.choose h else 0
  have hidx (r n : ℕ) (hr:r∈rows) (hn:n∈A r) : idx n=r := by
    have he : ∃ s∈rows,n∈A s := ⟨r,hr,hn⟩
    dsimp [idx]
    rw [dif_pos he]
    have hs := Classical.choose_spec he
    by_contra hne
    exact (Finset.disjoint_left.mp (hd _ hs.1 r hr hne)) hs.2 hn
  have hsup : ∀ r∈rows,∀ n∈U,idx n≠r→m r∣D/n := by
    intro r hr n hn he
    by_contra hdiv
    exact he (hidx r n hr (Finset.mem_filter.mpr ⟨hn,hdiv⟩))
  obtain ⟨S,hS,hg,hs,hfree⟩ := high_mask_minimal_actual rows m idx a b D hsup hex
  refine ⟨S,hS,hg,hs,?_⟩
  intro r hr k
  let H := clearRow S a b D (m r) k
  letI : NeZero (m r) := ⟨(hm r hr).ne'⟩
  have hpos : 0∉H := by
    intro h
    have hh := (Finset.mem_filter.mp h).2.1.1
    omega
  have hz : ∀ T⊆H,T.Nonempty→(∑ n∈T,((D/n:ℕ):ZMod (m r)))≠0 := by
    intro T hT hn hzero
    have hTS : T⊆S := fun n hn=>(Finset.mem_filter.mp (hT hn)).2.1.2.2.1
    have hrow : ∀ n∈T,idx n=r := fun n hn=>hidx r n hr (Finset.mem_filter.mp (hT hn)).1
    have hgeom : gapSafe (S\T) a b :=
      clear_parity_delete_safe S T a b k hg (fun n hn=>(Finset.mem_filter.mp (hT hn)).2)
    apply hfree r hr T hTS hn hgeom hrow
    rw [←Nat.cast_sum] at hzero
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  have hh := zero_free_card_bound H (fun n=>((D/n:ℕ):ZMod (m r))) hpos hz
  simpa [ZMod.card] using hh

#print axioms minimal_clear_row_bound
end Erdos287
