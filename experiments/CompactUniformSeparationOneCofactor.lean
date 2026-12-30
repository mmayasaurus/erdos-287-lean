import CompactMultiSafeOneCofactor
import CompactOneCofactorBudget
import CompactUniformSeparationBound
import CompactBoundedContactBudget
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Explicit uniform separation bound, leaving only the fixed absolute
supply constants. -/
theorem bounded_trim_endpoint_one_cofactor (I:Finset ℕ) (R:ℕ→ℕ) (H A N:ℕ) (hH:2≤H)
    (hI:∀p∈I,p.Prime∧p≤H) (hr:∀p∈I,p^R p≤A*(H+1)^4):
    let m:=(2*A+1)*(H+1)^6
    let G:=2*H
    ∃ B>N,20∣B ∧
      B≤40*H^(H+1)*G^(m+2*Nat.log 2 (A*(H+1)^4)+3)*(N+1)*G^m+20 ∧
      ¬8∣B∧¬8∣((B+4)/5)∧
      (∀ p∈I,((B+4)/5)∉multiTopTrim ((B+4)/5) B p (R p)∧B∉multiTopTrim ((B+4)/5) B p (R p))∧
      ∀ d∈I.biUnion (fun p=>multiTopTrim 1 B p (R p)),d+1∉I.biUnion (fun p=>multiTopTrim 1 B p (R p)) := by
  intro m G
  obtain ⟨B,hB,h20,hup,h8,hA8,hends,hsep⟩:=arbitrary_safe_multi_endpoints_one_cofactor I R H N hH hI
  let k:=1+∑ t∈I.product I,2*(t.1^R t.1-1)
  have hk:k≤m:=one_cofactor_trim_budget I R H A (fun p hp=>(hI p hp).2) hr
  have hR:=bounded_trim_sup I R H A (fun p hp=>(hI p hp).1) hr
  have hcard:I.card≤H+1:=by
    have hs:I⊆Finset.range (H+1):=fun p hp=>Finset.mem_range.mpr (by have :=(hI p hp).2;omega)
    simpa using Finset.card_le_card hs
  have hprod:(∏ p∈I,p)≤H^(H+1):=by
    calc
      _≤∏ p∈I,H:=Finset.prod_le_prod' (fun p hp=>(hI p hp).2)
      _=H^I.card:=by simp
      _≤H^(H+1):=Nat.pow_le_pow_right (by omega) hcard
  have hE:k+2*I.sup R+3≤m+2*Nat.log 2 (A*(H+1)^4)+3:=by
    omega
  have hG:0<G:=by dsimp [G];omega
  change B≤40*(∏ p∈I,p)*G^(k+2*I.sup R+3)*(N+1)*G^k+20 at hup
  have hh:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 40 hprod) (Nat.pow_le_pow_right hG hE)) (le_refl (N+1))) (Nat.pow_le_pow_right hG hk)
  exact ⟨B,hB,h20,hup.trans (Nat.add_le_add_right hh 20),h8,hA8,hends,hsep⟩
#print axioms bounded_trim_endpoint_one_cofactor
end Erdos287.FreeLayerLift
