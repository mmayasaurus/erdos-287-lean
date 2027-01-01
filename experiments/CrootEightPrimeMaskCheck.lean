import CrootEightPrimeMaskData
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem eight_pool_geometry : ∀ n∈eightPool.toFinset,
    100<n∧n<730∧n%2=0∧n∈mrA∧n-1∈mrA∧n+1∈mrA:=by decide +kernel
theorem eight_pool_disjoint : Disjoint eightPool.toFinset ppP:=by decide +kernel
theorem eight_seed_card_mass : ∀ D∈eightSeedSets,
    D.card=27 ∧ crootMass D=1020456316813/11559416431248:=by decide +kernel
theorem eight_seed_sub (D:Finset ℕ) (h:D∈eightSeedSets):D⊆mrA:=
    fun n hn=>(eight_pool_geometry n (eight_seed_subset D h hn)).2.2.2.1
theorem eight_seed_gap (D:Finset ℕ) (h:D∈eightSeedSets):
    gapSafe (eightBase D) 100 730:=by
  have hh:=eight_seed_subset D h
  apply croot_protected_union_deletion mrA D 100 730 mr_geometry (eight_seed_sub D h)
  · exact fun hn=>lt_irrefl _ (eight_pool_geometry 100 (hh hn)).1
  · exact fun hn=>lt_irrefl _ (eight_pool_geometry 730 (hh hn)).2.1
  · intro n hn
    obtain ⟨ha,hm,hpar,hA,hl,hr⟩:=eight_pool_geometry n (hh hn)
    refine ⟨ha,hm,Finset.mem_sdiff.mpr ⟨hl,?_⟩,Finset.mem_sdiff.mpr ⟨hr,?_⟩⟩
    · intro h'
      have q: (n-1)%2=0:=(eight_pool_geometry _ (hh h')).2.2.1
      omega
    · intro h'
      have q: (n+1)%2=0:=(eight_pool_geometry _ (hh h')).2.2.1
      omega

-- Equal exact rational mass implies equal scaled numerator at the
-- common LCM. Thus one seed's arithmetic check suffices for all 129.
theorem eight_scaled_mass (D:Finset ℕ) (h:D⊆mrA):
    ((∑ n∈D,Nat.lcmUpto 730/n : ℕ):ℚ)=(Nat.lcmUpto 730:ℚ)*crootMass D:=by
  unfold crootMass
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hb:0<n∧n≤730:=by
    have hh:mrA⊆Finset.Icc 100 730:=by decide +kernel
    have h':=Finset.mem_Icc.mp (hh (h hn))
    omega
  have hd:n∣Nat.lcmUpto 730:=by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hb.1,hb.2⟩)
  have he:((Nat.lcmUpto 730/n:ℕ):ℚ)*(n:ℚ)=Nat.lcmUpto 730:=by exact_mod_cast Nat.div_mul_cancel hd
  have hn0:(n:ℚ)≠0:=by exact_mod_cast hb.1.ne'
  field_simp
  nlinarith
theorem eight_seed_scaled_equal (D E:Finset ℕ) (hD:D∈eightSeedSets) (hE:E∈eightSeedSets):
    (∑ n∈D,Nat.lcmUpto 730/n)=∑ n∈E,Nat.lcmUpto 730/n:=by
  have hd:=eight_scaled_mass D (eight_seed_sub D hD)
  have he:=eight_scaled_mass E (eight_seed_sub E hE)
  rw [(eight_seed_card_mass D hD).2] at hd
  rw [(eight_seed_card_mass E hE).2] at he
  exact_mod_cast hd.trans he.symm
theorem eight_seed_digits (D:Finset ℕ) (hD:D∈eightSeedSets):
    ∀ p∈eightPrimes,p∣∑ n∈eightBase D,Nat.lcmUpto 730/n:=by
  let E:=eightDelete 0xb6146ede90e53
  have hE:E∈eightSeedSets:=by decide +kernel
  have hdigits:∀ p∈eightPrimes,p∣∑ n∈eightBase E,Nat.lcmUpto 730/n:=by decide +kernel
  have h1:=Finset.sum_sdiff (f:=fun n=>Nat.lcmUpto 730/n) (eight_seed_sub D hD)
  have h2:=Finset.sum_sdiff (f:=fun n=>Nat.lcmUpto 730/n) (eight_seed_sub E hE)
  rw [eight_seed_scaled_equal D E hD hE] at h1
  have hEq:(∑ n∈eightBase D,Nat.lcmUpto 730/n)=∑ n∈eightBase E,Nat.lcmUpto 730/n:=
    Nat.add_right_cancel (h1.trans h2.symm)
  rw [hEq]
  exact hdigits
theorem eight_pool_high : ∀ n∈eightPool.toFinset,
    Nat.lcmUpto 730/Nat.lcmUpto 650∣Nat.lcmUpto 730/n:=by decide +kernel
theorem eight_seed_high (D:Finset ℕ) (h:D∈eightSeedSets):
    Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ n∈eightBase D,Nat.lcmUpto 730/n:=by
  have hd:Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ n∈D,Nat.lcmUpto 730/n:=
    Finset.dvd_sum (fun n hn=>eight_pool_high n (eight_seed_subset D h hn))
  have he:=Finset.sum_sdiff (f:=fun n=>Nat.lcmUpto 730/n) (eight_seed_sub D h)
  exact (Nat.dvd_add_iff_left hd).2 (he.symm ▸ mr_high)
#print axioms eight_seed_card_mass
#print axioms eight_seed_gap
#print axioms eight_seed_digits
#print axioms eight_seed_high
end
end Erdos287
