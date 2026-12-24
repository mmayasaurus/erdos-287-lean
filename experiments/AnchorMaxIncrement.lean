module
public import AnchorSizeSharp
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Increasing feasible cardinality by one inserts exactly one term
in the maximum-mass reference list, immediately before the old pivot. -/
theorem max_mass_card_increment (a b n t : Nat)
    (hn : 0<n) (ht : 0<t) (htn : t<n) (hr : b+(t+1)=a+2*n) :
    sizeMaxMass a b (n+1)=sizeMaxMass a b n+1/((a+t:Nat):ℚ) := by
  let f : Nat → ℚ := fun i=>1/(sizeExtreme true a b n i:ℚ)
  let g : Nat → ℚ := fun i=>1/(sizeExtreme true a b (n+1) i:ℚ)
  have hbefore (i : Nat) (hi : i<t) : g i=f i := by
    dsimp [g,f]
    have h1 : sizeExtreme true a b (n+1) i=a+i := by simp [sizeExtreme];omega
    have h2 : sizeExtreme true a b n i=a+i := by simp [sizeExtreme];omega
    rw [h1,h2]
  have hafter (i : Nat) (hi : t ≤ i) (hin : i<n) : g (i+1)=f i := by
    dsimp [g,f]
    have h1 : sizeExtreme true a b (n+1) (i+1)=b-2*(n-1-i) := by simp [sizeExtreme];omega
    have h2 : sizeExtreme true a b n i=b-2*(n-1-i) := by simp [sizeExtreme];omega
    rw [h1,h2]
  have hpiv : g t = 1/((a+t:Nat):ℚ) := by
    dsimp [g]
    have h1 : sizeExtreme true a b (n+1) t=a+t := by simp [sizeExtreme];omega
    rw [h1]
  have hsum : ∀ k : Nat, t ≤ k → k ≤ n →
      (∑ i  ∈  Finset.range (k+1),g i) = (∑ i  ∈  Finset.range k,f i)+g t := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk hkn
      by_cases he : k+1=t
      · rw [he]
        rw [Finset.sum_range_succ]
        rw [Finset.sum_congr rfl (fun i hi=>hbefore i (Finset.mem_range.mp hi))]
      · have hh := ih (by omega) (by omega)
        rw [Finset.sum_range_succ,hh,Finset.sum_range_succ,hafter k (by omega) (by omega)]
        ring
  have hfin := hsum n (by omega) le_rfl
  change sizeMaxMass a b (n+1)=sizeMaxMass a b n+_
  change (∑ i  ∈  Finset.range (n+1),g i)=(∑ i  ∈  Finset.range n,f i)+_
  rw [hfin,hpiv]
#print axioms max_mass_card_increment
end Erdos287
namespace Erdos287
/-- If the immediate previous length has maximum mass below one,
the current length's surplus is less than the reciprocal of the inserted denominator. -/
theorem minimal_card_mass_surplus (a b n t : Nat)
    (hn : 0<n) (ht : 0<t) (htn : t<n) (hr : b+(t+1)=a+2*n)
    (hnext : sizeMaxMass a b n<1) :
    sizeMaxMass a b (n+1)-1<1/((a+t:Nat):ℚ) := by
  have hinc := max_mass_card_increment a b n t hn ht htn hr
  linarith
#print axioms minimal_card_mass_surplus
end Erdos287


