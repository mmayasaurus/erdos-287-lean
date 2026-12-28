import SelbergOddSquarefree
open scoped BigOperators
namespace Erdos287
/-- A set of excluded odd primes with small reciprocal mass costs at
most that fraction of an odd progression, plus one per prime. -/
theorem odd_prime_set_loss (H u : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) :
    (((Finset.range H).filter (fun i => ∃ p ∈ P, p ∣ u+2*i)).card : ℝ) ≤
      (H:ℝ)*(∑ p∈P, (1:ℝ)/p)+P.card := by
  classical
  let A := Finset.range H
  let F : ℕ → Finset ℕ := fun p => A.filter (fun i => p ∣ u+2*i)
  let B := A.filter (fun i => ∃ p ∈ P, p ∣ u+2*i)
  have hsub : B ⊆ P.biUnion F := by
    intro i hi
    obtain ⟨hia,p,hp,hd⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hia,hd⟩⟩
  have hcard : B.card ≤ ∑ p∈P,(F p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : (B.card:ℝ) ≤ ∑ p∈P,((F p).card:ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ ∑ p∈P,((F p).card:ℝ) := hreal
    _ ≤ ∑ p∈P,((H:ℝ)/p+1) := by
      apply Finset.sum_le_sum
      intro p hmem
      obtain ⟨hpr,h3⟩ := hp p hmem
      exact odd_progression_divisor_count H u p hpr.pos
        ((Nat.coprime_primes Nat.prime_two hpr).mpr (by omega))
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro p hmem
      ring

/-- Squarefree sieve candidates survive arbitrary collections of
odd prime exclusions, provided their reciprocal cost is small. -/
theorem odd_squarefree_many_prime_density (H u M : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    (hbudget : (∑ p∈P,(1:ℝ)/p) ≤ 1/4)
    (hu : Odd u) (hu0 : 0<u) (hM : ∀ i<H,u+2*i≤M) :
    (H:ℝ)/2 ≤
      (((Finset.range H).filter (fun i => Squarefree (u+2*i) ∧ ∀ p∈P, ¬p∣u+2*i)).card:ℝ)
      + M.sqrt + P.card := by
  classical
  let A := Finset.range H
  let B := A.filter (fun i => ¬Squarefree (u+2*i))
  let C := A.filter (fun i => ∃ p∈P,p∣u+2*i)
  let G := A.filter (fun i => Squarefree (u+2*i) ∧ ∀ p∈P, ¬p∣u+2*i)
  have hsub : A ⊆ G ∪ (B ∪ C) := by
    intro i hi
    by_cases hs : Squarefree (u+2*i)
    · by_cases hc : ∃ p∈P,p∣u+2*i
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hc⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hs,by
          intro p hp hd
          exact hc ⟨p,hp,hd⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hs⟩))
  have hcard : H ≤ G.card+B.card+C.card := by
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le G (B∪C))
    have hbc := Finset.card_union_le B C
    simp only [A,Finset.card_range] at hh
    omega
  have hh : (H:ℝ) ≤ (G.card:ℝ)+B.card+C.card := by exact_mod_cast hcard
  have hb := odd_squarefree_loss H u M hu hu0 hM
  change (B.card:ℝ) ≤ _ at hb
  have hc := odd_prime_set_loss H u P hp
  change (C.card:ℝ) ≤ _ at hc
  have hm := mul_le_mul_of_nonneg_left hbudget (show (0:ℝ)≤H by positivity)
  change (H:ℝ)/2 ≤ (G.card:ℝ)+M.sqrt+P.card
  linarith
#print axioms odd_prime_set_loss
#print axioms odd_squarefree_many_prime_density
end Erdos287

namespace Erdos287
/-- An explicit dyadic shell bound for slopes with arbitrarily many
prime factors, as long as the reciprocal mass of odd factors is small.
The error from the number of factors is paid at the lower shell. -/
theorem dyadic_squarefree_many_prime (j:ℕ) (P:Finset ℕ)
    (hj:16≤j) (hp:∀ p∈P,p.Prime∧3≤p)
    (hbudget:(∑ p∈P,(1:ℝ)/p)≤1/4)
    (hcount:16*P.card≤2^j):
    2^j≤8*((Finset.Ioc (2^j) (2^(j+1))).filter
      (fun d=>Odd d∧Squarefree d∧∀ p∈P,¬p∣d)).card := by
  classical
  let H:ℕ:=2^(j-1)
  let u:ℕ:=2^j+1
  let M:ℕ:=2^(j+1)
  have hH:2*H=2^j:=by
    dsimp [H]
    rw [←pow_succ']
    congr 1
    omega
  have hM:M=2*2^j:=by dsimp [M];rw [pow_succ']
  have hu:Odd u:=by
    dsimp [u]
    exact ⟨H,by rw [←hH]⟩
  have hd:=odd_squarefree_many_prime_density H u M P hp hbudget hu
    (by dsimp [u];omega) (fun i hi=>by dsimp [u];omega)
  let G:Finset ℕ:=(Finset.range H).filter (fun i=>Squarefree (u+2*i)∧∀ p∈P,¬p∣u+2*i)
  let S:Finset ℕ:=(Finset.Ioc (2^j) (2^(j+1))).filter (fun d=>Odd d∧Squarefree d∧∀ p∈P,¬p∣d)
  have hsub:G.image (fun i=>u+2*i)⊆S:=by
    intro d hd
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨hi,hs,havoid⟩:=Finset.mem_filter.mp hi
    have hi':i<H:=Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,?_,hs,havoid⟩
    · dsimp [u];omega
    · change u+2*i≤M
      dsimp [u];omega
    · obtain ⟨v,hv⟩:=hu
      exact ⟨v+i,by omega⟩
  have hinj:Function.Injective (fun i:ℕ=>u+2*i):=by intro i k h;change u+2*i=u+2*k at h;omega
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcard
  have hlow:32768≤H:=by
    dsimp [H]
    exact (show 32768=2^15 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hsqr:(M.sqrt)^2≤M:=by simpa [pow_two] using Nat.sqrt_le' M
  have herr:8*M.sqrt≤H:=by
    by_contra! hn
    have h1:H^2<(8*M.sqrt)^2:=Nat.pow_lt_pow_left hn (by decide)
    rw [mul_pow] at h1
    have h2:8^2*(M.sqrt)^2≤8^2*M:=Nat.mul_le_mul_left _ hsqr
    have h3:M=4*H:=by omega
    rw [h3] at h2
    have h4:256*H≤H^2:=by
      rw [pow_two]
      exact Nat.mul_le_mul_right H (by omega)
    omega
  have he:8*P.card≤H:=by omega
  change (H:ℝ)/2≤(G.card:ℝ)+M.sqrt+P.card at hd
  have he1:8*(M.sqrt:ℝ)≤H:=by exact_mod_cast herr
  have he2:8*(P.card:ℝ)≤H:=by exact_mod_cast he
  have hc:(G.card:ℝ)≤S.card:=by exact_mod_cast hcard
  have hn:(H:ℝ)≤4*(S.card:ℝ):=by linarith
  have hn':H≤4*S.card:=by exact_mod_cast hn
  change 2^j≤8*S.card
  omega

theorem dyadic_many_prime_totient_mass (j:ℕ) (P:Finset ℕ)
    (hj:16≤j) (hp:∀ p∈P,p.Prime∧3≤p)
    (hbudget:(∑ p∈P,(1:ℝ)/p)≤1/4)
    (hcount:16*P.card≤2^j):
    (1:ℝ)/16≤∑ d∈(Finset.Ioc (2^j) (2^(j+1))).filter
      (fun d=>Odd d∧Squarefree d∧∀ p∈P,¬p∣d),(d.totient:ℝ)⁻¹ := by
  classical
  let S:Finset ℕ:=(Finset.Ioc (2^j) (2^(j+1))).filter
      (fun d=>Odd d∧Squarefree d∧∀ p∈P,¬p∣d)
  have hc:=dyadic_squarefree_many_prime j P hj hp hbudget hcount
  change 2^j≤8*S.card at hc
  have hcr:((2:ℕ)^j:ℝ)≤8*(S.card:ℝ):=by exact_mod_cast hc
  have hpow:((2:ℕ)^(j+1):ℝ)=2*((2:ℕ)^j:ℝ):=by simp [pow_succ,mul_comm]
  have hpos:0<((2:ℕ)^(j+1):ℝ):=by positivity
  calc
    (1:ℝ)/16≤(S.card:ℝ)/((2:ℕ)^(j+1):ℝ):=by
      apply (le_div_iff₀ hpos).mpr
      rw [hpow]
      push_cast at hcr ⊢
      linarith only [hcr]
    _=∑ d∈S,(1:ℝ)/((2:ℕ)^(j+1):ℝ):=by simp [div_eq_mul_inv]
    _≤_:=by
      apply Finset.sum_le_sum
      intro d hd
      have hm:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1
      have hd0:0<d:=by omega
      have hφ:0<d.totient:=Nat.totient_pos.mpr hd0
      rw [←one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast hφ)
        (by exact_mod_cast (Nat.totient_le d).trans hm.2)

/-- The arbitrary-prime slope sieve has the same logarithmic gain
after discarding initial shells which cannot absorb the number of factors. -/
theorem many_prime_totient_log_budget (z A j n:ℕ) (P:Finset ℕ)
    (hj:16≤j) (hp:∀ p∈P,p.Prime∧3≤p)
    (hbudget:(∑ p∈P,(1:ℝ)/p)≤1/4)
    (hcount:16*P.card≤2^j) (hz:2^(j+n)≤z)
    (hA:∀ d,Odd d→(∀ p∈P,¬p∣d)→A.Coprime d):
    (n:ℝ)/16≤∑ d∈(Finset.Icc 1 z).filter
      (fun d=>Squarefree d∧A.Coprime d),(d.totient:ℝ)⁻¹ := by
  classical
  let S:ℕ→Finset ℕ:=fun k=>(Finset.Ioc (2^(j+k)) (2^(j+k+1))).filter
      (fun d=>Odd d∧Squarefree d∧∀ p∈P,¬p∣d)
  let T:Finset ℕ:=(Finset.Icc 1 z).filter (fun d=>Squarefree d∧A.Coprime d)
  have hsub:(Finset.range n).biUnion S⊆T:=by
    intro d hd
    obtain ⟨k,hk,hd⟩:=Finset.mem_biUnion.mp hd
    obtain ⟨hkD,ho,hs,havoid⟩:=Finset.mem_filter.mp hd
    obtain ⟨hlo,hhi⟩:=Finset.mem_Ioc.mp hkD
    have hk':k<n:=Finset.mem_range.mp hk
    have hle:2^(j+k+1)≤z:=(Nat.pow_le_pow_right (by decide) (show j+k+1≤j+n by omega)).trans hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hhi.trans hle⟩,hs,hA d ho havoid⟩
  have hdis:(↑(Finset.range n):Set ℕ).PairwiseDisjoint S:=by
    intro i hi k hk hik
    apply Finset.disjoint_left.mpr
    intro d hdi hdk
    obtain ⟨hilo,hihi⟩:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hdi).1
    obtain ⟨hklo,hkhi⟩:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hdk).1
    rcases lt_or_gt_of_ne hik with h|h
    · have hh:2^(j+i+1)≤2^(j+k):=Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hh:2^(j+k+1)≤2^(j+i):=Nat.pow_le_pow_right (by decide) (by omega)
      omega
  calc
    _=∑ k∈Finset.range n,(1:ℝ)/16:=by simp [div_eq_mul_inv]
    _≤∑ k∈Finset.range n,∑ d∈S k,(d.totient:ℝ)⁻¹:=by
      apply Finset.sum_le_sum
      intro k hk
      exact dyadic_many_prime_totient_mass (j+k) P (by omega) hp hbudget
        (hcount.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    _=∑ d∈(Finset.range n).biUnion S,(d.totient:ℝ)⁻¹:=(Finset.sum_biUnion hdis).symm
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)

theorem many_prime_progression_sieve (X u A z j n:ℕ) (P:Finset ℕ)
    (hA0:0<A) (hj:16≤j) (hn:0<n) (hp:∀ p∈P,p.Prime∧3≤p)
    (hbudget:(∑ p∈P,(1:ℝ)/p)≤1/4)
    (hcount:16*P.card≤2^j) (hz:2^(j+n)≤z)
    (hA:∀ d,Odd d→(∀ p∈P,¬p∣d)→A.Coprime d):
    (((Finset.range X).filter (fun i=>(u+A*i).Prime)).card:ℝ)≤
      16*(X:ℝ)/n+(z:ℝ)^4+z:=by
  have hz0:0<z:=(pow_pos (by decide:0<2) _).trans_le hz
  have hupper:=progression_prime_count_upper X A u z hA0 hz0
  have hlower:=many_prime_totient_log_budget z A j n P hj hp hbudget hcount hz hA
  apply hupper.trans
  apply add_le_add_left
  apply add_le_add_left
  have hh:0<(n:ℝ)/16:=by positivity
  have hdiv:=div_le_div_of_nonneg_left (show (0:ℝ)≤X by positivity) hh hlower
  calc
    _≤(X:ℝ)/((n:ℝ)/16):=hdiv
    _=16*(X:ℝ)/n:=by ring

#print axioms dyadic_squarefree_many_prime
#print axioms many_prime_totient_log_budget
#print axioms many_prime_progression_sieve
end Erdos287
