import LowerBandRowCount
import AllPrimeMenuAllocationReserved
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
theorem eventual_all_lower_band_disjoint_menus_reserved (d e f g L c J b h:ℕ)
    (he:0<e) (hfg:2*f+1≤g) (hh:h+f+1≤g) (hf:f≤h):
    ∀ᶠ r:ℕ in atTop,∀ M a K:ℕ,∀ S0:Finset ℕ,
    5*a≤2*M→2^(4*g*r)≤M→M≤2^(4*d*r)→
    0<K→K≤L*((4*d+4)*r)^c→S0.card≤2^(4*h*r)*J*((4*d+4)*r)^b→
    ∀ I:Finset (ℕ×ℕ), (∀ v∈I,v.1.Prime∧0<v.2∧v.2≤Nat.log v.1 M∧
        2^(4*e*r)≤v.1^v.2∧v.1^v.2≤2^(4*f*r)) →
    ∃ T:(ℕ×ℕ)→Finset ℕ, (↑I:Set (ℕ×ℕ)).PairwiseDisjoint T ∧
      ∀ v∈I, ∃ W:ℕ, (W=((4*d+4)*r)^10∨W=((4*d+4)*r)^20)∧
      ∃ s:ℕ,∃ G⊆protectedHalfColumns v.1 W,∃ F:ℕ→ℕ,
      0<s∧(v.1=2∨s%2=0)∧((4*d+4)*r)^9≤G.card∧
      (∀ q∈G,a<v.1^v.2*(s*q)∧v.1^v.2*(s*q)∈T v∧F q∈T v∧v.1^v.2*(s*q)∉S0∧F q∉S0∧
        (v.1^v.2*(s*q)).factorization v.1=v.2∧
        (∀ p:ℕ,p.Prime → p ≠ v.1 → p^((v.1^v.2*(s*q)).factorization p)<v.1^v.2)∧
        F q<v.1^v.2*(s*q)+v.1^v.2*s∧v.1^v.2*(s*q)<F q∧F q<M∧F q%2=0∧(v.1^v.2*(s*q))%2=0∧
        (∀ p:ℕ,p.Prime→p^((F q).factorization p)<v.1^v.2)∧
        ∀ m l p:ℕ,∀ σ:ℤ,1≤m→m≤K→0<l→p.Prime→p^l≤M→(σ=1∨σ= -1)→
          ((v.1^v.2*(s*q):ℕ):ℤ)+σ≠m*(p:ℤ)^l∧(F q:ℤ)+σ≠m*(p:ℤ)^l)∧
      (↑(G.image (fun q=>(v.1^v.2*(s*q),F q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun w=>({w.1,w.2}:Finset ℕ))∧
      (∀ w∈G.image (fun q=>(v.1^v.2*(s*q),F q)),(↑(v.1^(Nat.log v.1 M-v.2):ℕ):ℤ)∣
        ((Nat.lcmUpto M/w.1:ℕ):ℤ)-(Nat.lcmUpto M/w.2:ℕ))∧
      ∀ z:ZMod v.1,∃ A⊆G.image (fun q=>(v.1^v.2*(s*q),F q)),∑ w∈A,
        (↑((((Nat.lcmUpto M/w.1:ℕ):ℤ)-(Nat.lcmUpto M/w.2:ℕ))/(v.1^(Nat.log v.1 M-v.2):ℕ)):ZMod v.1)=z
 := by
  filter_upwards [eventual_lower_band_disjoint_menus_reserved d e f g L c J b h he hfg hh hf,
    eventually_ge_atTop (1:ℕ)] with r hm hr
  intro M a K S0 ha hMlo hM hK0 hK hS0 I hI
  have hM0:0<M:=(pow_pos (by decide:0<2) _).trans_le hMlo
  exact hm M a K S0 ha hMlo hM hK0 hK hS0 I hI
    (lower_band_row_count I M r d f hM0 hM (fun v hv=>by
      obtain ⟨hp,hj,hlog,_,hQ⟩:=hI v hv
      exact ⟨hp,hj,hlog,hQ⟩) (by omega))
#print axioms eventual_all_lower_band_disjoint_menus_reserved
end Erdos287
