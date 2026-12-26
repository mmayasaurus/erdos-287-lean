import JointLayerInvariant
open scoped BigOperators
namespace Erdos287

/-- Separating the current prime from the watched product gives
the coprime CRT modulus and full common period. -/
theorem watched_product_split (P:Finset ℕ) (p:ℕ) (hp:p∈P)
    (hP:∀ q∈P,q.Prime) :
    let C:=∏ q∈P.erase p,q
    0<C ∧ p.Coprime C ∧ p*C=∏ q∈P,q ∧
      ∀ q∈P,q≠p→q∣C := by
  classical
  dsimp only
  let C:=∏ q∈P.erase p,q
  have hC:0<C:=Finset.prod_pos (fun q hq=>(hP q (Finset.mem_erase.mp hq).2).pos)
  have hcop:p.Coprime C:=by
    apply Nat.Coprime.prod_right
    intro q hq
    exact (Nat.coprime_primes (hP p hp) (hP q (Finset.mem_erase.mp hq).2)).mpr (Ne.symm (Finset.mem_erase.mp hq).1)
  have he:p*C=∏ q∈P,q:=by
    rw [←Finset.mul_prod_erase P (fun q=>q) hp]
  refine ⟨hC,hcop,he,?_⟩
  intro q hq hne
  exact Finset.dvd_prod_of_mem (fun q=>q) (Finset.mem_erase.mpr ⟨hne,hq⟩)
#print axioms watched_product_split
end Erdos287
