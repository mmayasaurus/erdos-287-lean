import ProperPowerDyadicTail
import ActualDyadicFourierBudget
open Filter
open scoped BigOperators
namespace Erdos287

/-- For each fixed Q, all three budgets can be used with a common
    scale threshold. Tall prime rows cost M/Q per zero-free sign;
    short rows and proper-power rows are counted in full. -/
theorem fixed_tolerance_high_rows (Q:ℕ) (hQ:0<Q) :
    ∃ B0:ℕ,∀ M B:ℕ,0<M→B=Nat.log 2 M→B0≤B→
      ∀ (T S P:Finset ℕ) (J K:ℕ→Finset ℕ),
      (∀ p∈T,p.Prime ∧ p≤M ∧ M<p*p ∧ 2^(B/(48*Q+2))≤M/p)→
      (∀ p∈S,p.Prime ∧ p≤M ∧ M/p<2^(B/(48*Q+2)))→
      (∀ d∈P,∃ p e:ℕ,2≤p ∧ 2≤e ∧ d=p^e ∧ d≤M)→
      (∀ d∈P,M^11<d^20)→
      (∀ p∈T,∀ j∈J p,0<j ∧ j≤M/p ∧ j.Coprime p)→
      (∀ p∈T,∀ j∈K p,0<j ∧ j≤M/p ∧ j.Coprime p)→
      (∀ p∈T,∀ A⊆J p,A.Nonempty→(∑ j∈A,(j:ZMod p)⁻¹)≠0)→
      (∀ p∈T,∀ A⊆K p,A.Nonempty→(∑ j∈A,(j:ZMod p)⁻¹)≠0)→
      (Q:ℝ)*((∑ p∈T,((J p).card:ℝ))+(∑ p∈T,((K p).card:ℝ))+
          (∑ p∈S,((M/p:ℕ):ℝ))+(∑ d∈P,((M/d:ℕ):ℝ)))≤4*M := by
  let t : ℕ := 48*Q+2
  have ht : 0<t := by dsimp [t]; omega
  obtain ⟨L0,hshort⟩ := eventually_actual_short_prime_rows
  obtain ⟨K0,htall⟩ := eventually_atTop.mp (eventual_dyadic_tall_rows t Q ht)
  obtain ⟨B1,hproper⟩ := eventually_atTop.mp (eventually_proper_power_budget Q)
  refine ⟨max B1 (t*(K0+L0+1)),?_⟩
  intro M B hM hB hB0 T S P J K hT hS hP hpow hJ hK hzJ hzK
  let k := B/t
  have hkB : t*k≤B := by dsimp [k]; exact Nat.mul_div_le _ _
  have hBt : B<t*(k+1) := by
    dsimp [k]
    have h := Nat.div_add_mod B t
    have hr := Nat.mod_lt B ht
    nlinarith
  have hk0 : K0+L0+1≤k := by
    dsimp [k]
    apply (Nat.le_div_iff_mul_le ht).2
    have h := le_trans (le_max_right B1 (t*(K0+L0+1))) hB0
    simpa [Nat.mul_comm] using h
  have hk1 : 1≤k := by omega
  have hkle : k≤B := by
    dsimp [k]
    exact Nat.div_le_self _ _
  have hBkl : L0≤B-k := by
    have ht2 : 2≤t := by dsimp [t]; omega
    have h := Nat.mul_le_mul_right k ht2
    omega
  have hMhi : M<2^(B+1) := by rw [hB]; exact Nat.lt_pow_succ_log_self (by decide) M
  have hcop : ∀ p∈T,∀ q∈T,p≠q→p.Coprime q := fun p hp q hq hne=>
    (Nat.coprime_primes (hT p hp).1 (hT q hq).1).mpr hne
  have hT' : ∀ p∈T,0<p ∧ p≤M ∧ M<p*p ∧ 2^k≤M/p :=
    fun p hp=>⟨(hT p hp).1.pos,(hT p hp).2⟩
  have htJ := htall k (by omega) M B hMhi hBt T J hT' hcop hJ hzJ
  have htK := htall k (by omega) M B hMhi hBt T K hT' hcop hK hzK
  have hs0 := hshort S M (2^k) k B hB hM hkle hBkl le_rfl hS
  have hs1 := dyadic_short_tolerance M B k Q hQ hk1 hkB hkle
  have hSbound := (mul_le_mul_of_nonneg_left hs0 (show 0≤(Q:ℝ) by positivity)).trans hs1
  have hPbound : (Q:ℝ)*(∑ d∈P,((M/d:ℕ):ℝ))≤M := by
    exact_mod_cast hproper B (le_trans (le_max_left _ _) hB0) P M hM hB hP hpow
  linarith
#print axioms fixed_tolerance_high_rows
end Erdos287
