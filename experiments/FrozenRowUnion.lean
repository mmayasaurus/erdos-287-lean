import FrozenPrimeSupport
import PrimeAllowedSites
open scoped BigOperators
/-- Every fixed collection of rows has support union at most the sum
of the individual budgets. Fixing membership there preserves every
row exactly. -/
theorem frozen_union_budget {R : Type*} [DecidableEq R]
    (rows : Finset R) (S : Finset ℕ) (D : ℕ)
    (p e k : R→ℕ) (M : ℕ) (hD : D≠0)
    (hrow : ∀ r∈rows,(p r).Prime ∧ D.factorization (p r)=e r ∧
      0 < k r ∧ k r≤e r ∧ M < p r^(e r+1))
    (hS : ∀ n∈S,0 < n ∧ n≤M ∧ n∣D) :
    (rows.biUnion (fun r=>S.filter fun n=>¬p r^k r∣D/n)).card≤
      ∑ r∈rows,(p r^k r-1) := by
  classical
  apply (Finset.card_biUnion_le).trans
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨hp,he,hk,hke,hM⟩ := hrow r hr
  exact fixed_row_support_bound S D M (p r) (e r) (k r) hp hD he hk hke hM hS
#print axioms frozen_union_budget

theorem frozen_support_preserves {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S A B F : Finset ℕ) (w : ℕ→G)
    (hA : A⊆S) (hB : B⊆S) (hF : ∀ n∈S,w n≠0 → n∈F)
    (hf : A∩F=B∩F) : (∑ n∈A,w n)=∑ n∈B,w n := by
  classical
  have h1 : (∑ n∈A∩F,w n)=∑ n∈A,w n := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hn hno
    by_contra hw
    exact hno (Finset.mem_inter.mpr ⟨hn,hF n (hA hn) hw⟩)
  have h2 : (∑ n∈B∩F,w n)=∑ n∈B,w n := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hn hno
    by_contra hw
    exact hno (Finset.mem_inter.mpr ⟨hn,hF n (hB hn) hw⟩)
  rw [←h1,←h2,hf]
#print axioms frozen_support_preserves

/-- The row support is sparse in the integer interval itself: each
marked site lies in a large-spaced arithmetic progression. -/
theorem frozen_row_spacing (D n m p e k : ℕ)
    (hp : p.Prime) (hD : D≠0) (hn : 0 < n) (hm : 0 < m)
    (hdn : n∣D) (hdm : m∣D) (he : D.factorization p=e)
    (hk : 0 < k) (hke : k≤e) (hnm : n < m)
    (hnr : ¬p^k∣D/n) (hmr : ¬p^k∣D/m) :
    n+p^(e-k+1)≤m := by
  have h1 := (cleared_weight_support D n p e k hp hD (by omega) hdn he hk hke).mp hnr
  have h2 := (cleared_weight_support D m p e k hp hD (by omega) hdm he hk hke).mp hmr
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  let Q := p^(e-k+1)
  change n=Q*u at hu
  change m=Q*v at hv
  have huv : u < v := by
    by_contra hh
    have he := Nat.mul_le_mul_left Q (show v≤u by omega)
    omega
  have hh := Nat.mul_le_mul_left Q (show u+1≤v by omega)
  rw [Nat.mul_add,Nat.mul_one] at hh
  change n+Q≤m
  omega
#print axioms frozen_row_spacing
