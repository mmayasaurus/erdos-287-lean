import AffineQuota1598
namespace Erdos287
open scoped BigOperators
def c1598Low : Finset ℕ:={15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,95,96,98}
def c1598High : Finset ℕ:={15,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,81,82,84,86,88,90,92,94,96,98}
def c1598OldStep : ℤ:=3749562977351496827
theorem c1598_count44_pass_envelope_old_residue:
    (∀ n∈Finset.Ico 15 98,n∈c1598Low∨n+1∈c1598Low) ∧
    (∀ n∈Finset.Ico 15 98,n∈c1598High∨n+1∈c1598High) ∧
    Disjoint c1598Low c1598Holes ∧ Disjoint c1598High c1598Holes ∧
    c1598Low.card=44 ∧ c1598High.card=44 ∧
    c1598Num c1598Low≤c1598D ∧ (c1598D:ℤ)≤c1598Num c1598High ∧
    c1598OldStep∣(c1598D:ℤ)-c1598Num c1598Low ∧
    ¬ c1598Step∣(c1598D:ℤ)-c1598Num c1598Low:=by decide +kernel
theorem c1598_positive_surplus_budget:
    c1598B+ (c1598W 95+c1598W 87) > c1598D ∧
    c1598B+c1598W 81≤c1598D ∧ c1598B+c1598W 87≤c1598D ∧
    c1598B+c1598W 95≤c1598D ∧
    (∀ n∈({50,57,65,69,77}:Finset ℕ),c1598D<c1598B+c1598W n):=by decide +kernel
#print axioms c1598_count44_pass_envelope_old_residue
#print axioms c1598_positive_surplus_budget
end Erdos287
