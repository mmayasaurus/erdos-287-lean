module
public import AnchorSizeSharp
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Increasing feasible cardinality by one inserts exactly one term
in the minimum-mass reference list, at the last double gap. -/
theorem min_mass_card_increment (a b n t : Nat)
    (hn : 0<n) (ht : 0<t) (htn : t<n) (hr : b=a+(n-1)+t) :
    sizeMinMass a b (n+1)=sizeMinMass a b n+1/((a+2*t-1:Nat):ℚ) := by
  let f : Nat → ℚ := fun i=>1/(sizeExtreme false a b n i:ℚ)
  let g : Nat → ℚ := fun i=>1/(sizeExtreme false a b (n+1) i:ℚ)
  have hbefore (i : Nat) (hi : i<t) : g i=f i := by
    dsimp [g,f]
    have h1 : sizeExtreme false a b (n+1) i=a+2*i := by simp [sizeExtreme];omega
    have h2 : sizeExtreme false a b n i=a+2*i := by simp [sizeExtreme];omega
    rw [h1,h2]
  have hafter (i : Nat) (hi : t ≤ i) (hin : i<n) : g (i+1)=f i := by
    dsimp [g,f]
    have h1 : sizeExtreme false a b (n+1) (i+1)=b-(n-1-i) := by simp [sizeExtreme];omega
    have h2 : sizeExtreme false a b n i=b-(n-1-i) := by simp [sizeExtreme];omega
    rw [h1,h2]
  have hpiv : g t = 1/((a+2*t-1:Nat):ℚ) := by
    dsimp [g]
    have h1 : sizeExtreme false a b (n+1) t=a+2*t-1 := by simp [sizeExtreme];omega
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
  change sizeMinMass a b (n+1)=sizeMinMass a b n+_
  change (∑ i  ∈  Finset.range (n+1),g i)=(∑ i  ∈  Finset.range n,f i)+_
  rw [hfin,hpiv]
#print axioms min_mass_card_increment
end Erdos287
namespace Erdos287
/-- If the immediate next length has minimum mass greater than one,
the current length's available surplus is less than the reciprocal of
the denominator which that next length inserts. -/
theorem maximal_card_mass_surplus (a b n t : Nat)
    (hn : 0<n) (ht : 0<t) (htn : t<n) (hr : b=a+(n-1)+t)
    (hnext : 1<sizeMinMass a b (n+1)) :
    1-sizeMinMass a b n<1/((a+2*t-1:Nat):ℚ) := by
  rw [min_mass_card_increment a b n t hn ht htn hr] at hnext
  linarith
#print axioms maximal_card_mass_surplus
end Erdos287
