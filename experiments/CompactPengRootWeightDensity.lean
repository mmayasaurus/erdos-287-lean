import CompactPengCollisionRelative
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000

/-- For a squarefree sieve root, the exact totient factor is multiplicative
over the selected primes. The bound models the absolute Selberg-square
multiplicity and unit-bounded Rosser weights. -/
theorem compact_root_weight_density_product (P:Finset ℕ)
    (B:ℝ) (hP:∀ p∈P,p.Prime) :
    (∑ T∈P.powerset,B^T.card / ((∏ p∈T,p).totient:ℝ))=
      ∏ p∈P,(1+B/((p:ℝ)-1)):=by
  classical
  rw [Finset.prod_one_add]
  apply sum_congr rfl
  intro T hT
  have hprime:∀ p∈T,p.Prime:=fun p hp=>hP p (mem_powerset.mp hT hp)
  clear hT
  have htot:((∏ p∈T,p).totient:ℝ)=∏ p∈T,((p:ℝ)-1):=by
    have H: (∏ p∈T,p).totient=∏ p∈T,(p-1):=by
      induction T using Finset.induction_on with
      | empty=> simp
      | @insert p T hp ih =>
        have hpP:=hprime p (mem_insert_self _ _)
        have hTprime:∀ r∈T,r.Prime:=fun r hr=>hprime r (mem_insert_of_mem hr)
        have hcop:p.Coprime (∏ r∈T,r):=Nat.coprime_prod_right_iff.mpr (fun r hr=>
          (Nat.coprime_primes hpP (hTprime r hr)).mpr (fun h=>hp (h ▸ hr)))
        rw [prod_insert hp,Nat.totient_mul hcop,Nat.totient_prime hpP,prod_insert hp,ih hTprime]
    rw [H]
    push_cast only [Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    exact Nat.cast_sub (hprime p hp).one_le
  rw [htot,←Finset.prod_const,←Finset.prod_div_distrib]

#print axioms compact_root_weight_density_product
end
end Erdos287.CompactPole
