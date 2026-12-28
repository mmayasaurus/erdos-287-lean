import ProtectedPhysicalInterval
import ProtectedMultiplierPower
import ProtectedDigitQuotient
open scoped BigOperators
namespace Erdos287

/-- Complete residue coverage survives the common multiplier even
for composite prime-power moduli (only unit weights are needed). -/
theorem scaled_cofactor_target_coverage (Q s:ℕ) (J:Finset ℕ)
    (hs:s.Coprime Q) (hj:∀ j∈J,j.Coprime Q)
    (h:∀ r:ZMod Q,∃ S⊆J,(∑ j∈S,(j:ZMod Q)⁻¹)=r) :
    ∀ r:ZMod Q,∃ S⊆J,(∑ j∈S,((s*j:ℕ):ZMod Q)⁻¹)=r := by
  intro r
  obtain ⟨S,hS,hSum⟩:=h ((s:ZMod Q)*r)
  refine ⟨S,hS,?_⟩
  have hsu:=ZMod.coe_mul_inv_eq_one s hs
  have he:∀ j∈S,((s*j:ℕ):ZMod Q)⁻¹=(s:ZMod Q)⁻¹*(j:ZMod Q)⁻¹:=by
    intro j hjS
    have hju:=ZMod.coe_mul_inv_eq_one j (hj j (hS hjS))
    have hmu:=ZMod.coe_mul_inv_eq_one (s*j) (hs.mul_left (hj j (hS hjS)))
    rw [Nat.cast_mul] at hmu
    calc
      _= ((s*j:ℕ):ZMod Q)⁻¹*((s:ZMod Q)*(s:ZMod Q)⁻¹*((j:ZMod Q)*(j:ZMod Q)⁻¹)):=by rw [hsu,hju,mul_one,mul_one]
      _= ((s:ZMod Q)*(j:ZMod Q)*((s*j:ℕ):ZMod Q)⁻¹)*((s:ZMod Q)⁻¹*(j:ZMod Q)⁻¹):=by ring
      _=_:=by rw [Nat.cast_mul,hmu,one_mul]
  rw [Finset.sum_congr rfl he,←Finset.mul_sum,hSum,←mul_assoc,mul_comm ((s:ZMod Q)⁻¹),hsu,one_mul]

/-- The common multiplier and small prime column determine genuine
interior denominator sites with fixed parity, all other prime powers
strictly below the current layer, and arbitrary cofactor residue. -/
theorem placed_protected_pool (M a Q W U V s Y ε:ℕ)
    (J:Finset ℕ) (hQ:0<Q) (hW:0<W)
    (hU:0<U) (hsU:U≤s) (hsV:s≤V)
    (ha:a<Q*W*U) (hM:2*Q*W*V<M)
    (hpar:s%2=ε) (hQodd:Q%2=1) (hs:s.Coprime Q)
    (hpow:boundedPrimePowers s Y) (hbuffer:Y*(2*W)<Q)
    (hJ:∀ j∈J,j.Prime∧j≠2∧W<j∧j≤2*W∧j.Coprime Q)
    (hres:∀ r:ZMod Q,∃ S⊆J,(∑ j∈S,(j:ZMod Q)⁻¹)=r) :
    (∀ j∈J,a<Q*(s*j)∧Q*(s*j)<M∧(Q*(s*j))%2=ε∧
      (s*j).Coprime Q∧(∀ p:ℕ,p.Prime→p^((s*j).factorization p)<Q)) ∧
    ∀ r:ZMod Q,∃ S⊆J,(∑ j∈S,((s*j:ℕ):ZMod Q)⁻¹)=r := by
  refine ⟨?_,scaled_cofactor_target_coverage Q s J hs (fun j hj=>(hJ j hj).2.2.2.2) hres⟩
  intro j hj
  obtain ⟨hp,hp2,hlo,hhi,hcop⟩:=hJ j hj
  have h1:Q*W*U≤Q*(s*j):=by
    calc
      _=Q*(U*W):=by ring
      _≤_:=Nat.mul_le_mul_left Q (Nat.mul_le_mul hsU hlo.le)
  have h2:Q*(s*j)≤2*Q*W*V:=by
    calc
      _≤Q*(V*(2*W)):=Nat.mul_le_mul_left Q (Nat.mul_le_mul hsV hhi)
      _=_:=by ring
  have hjodd:j%2=1:=by obtain ⟨k,hk⟩:=hp.odd_of_ne_two hp2;omega
  refine ⟨ha.trans_le h1,h2.trans_lt hM,?_,hs.mul_left hcop,?_⟩
  · rw [Nat.mul_mod Q, hQodd, Nat.mul_mod s j,hpar,hjodd]
    omega
  · exact protected_multiplier_below_layer s j Y (2*W) Q (hU.trans_le hsU) hp.pos hpow hhi hbuffer

#print axioms scaled_cofactor_target_coverage
#print axioms placed_protected_pool
end Erdos287
