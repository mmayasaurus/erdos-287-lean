import ThresholdLifting
import PrimePowerBandOrder
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- No supplied ordering or complete layer-index witness is needed:
the finite set of prime powers admits its own strict ordering.
Only the local physical pools and high test are inputs. -/
theorem threshold_lifting_unordered (a M B K C:ℕ)
    (hB:B≤M) (ha:0<a) (hK:M≤K*B) (hCB:C≤B)
    (hpools:∀ p j:ℕ,p.Prime→ 0<j→ C<p^j→ p^j≤B→
      ∃ s:ℕ,∃ J:Finset ℕ,0<s∧
      (∀ q∈J,0<q∧(s*q).Coprime p∧
        a<p^j*(s*q)∧p^j*(s*q)<M∧(p^j*(s*q))%2=0∧
        (p^j*(s*q)).factorization p=j∧
        (∀ r:ℕ,r.Prime → r ≠ p → r^((p^j*(s*q)).factorization r)<p^j)∧
        (∀ m k r:ℕ,∀ σ:ℤ,1≤m→ m≤K→ 0<k→ r.Prime→ r^k≤M→(σ=1∨σ= -1)→
          ((p^j*(s*q):ℕ):ℤ)+σ ≠ m*(r:ℤ)^k))∧
      ∀ t:ZMod (p^j),∃ S⊆J,∑ q∈S,((s*q:ℕ):ZMod (p^j))⁻¹=t):
    (∃ A⊆Finset.Icc a M,compactGapSafe A a M ∧
      Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d) →
    ∃ S⊆Finset.Icc a M,compactGapSafe S a M ∧
      Nat.lcmUpto M/Nat.lcmUpto C∣∑ d∈S,Nat.lcmUpto M/d := by
  obtain ⟨n,p,j,hdata,hcover,horder⟩:=prime_power_band_order B C
  have h:=fun i=>hpools (p i) (j i) (hdata i).1 (hdata i).2.1 (hdata i).2.2.1 (hdata i).2.2.2
  choose s J hs hcol hfull using h
  exact threshold_lifting_from_columns n a M B K C J s p j hB ha hK hCB
    (fun i=>(hdata i).1) (fun i=>⟨(hdata i).2.1,Nat.le_log_of_pow_le (hdata i).1.one_lt ((hdata i).2.2.2.trans hB)⟩)
    (fun i=>(hdata i).2.2) hcover hs horder hcol hfull

#print axioms threshold_lifting_unordered
end Erdos287
