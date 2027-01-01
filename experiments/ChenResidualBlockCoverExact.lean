import ChenResidualBlockCover
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Complete characterization: removing a block changes the LCM
exactly when it removes every carrier of some existing prime power. -/
theorem residual_useful_block_iff (R T:Finset ℕ)
    (hR:∀ n∈R,0<n) (hT:T⊆R):
    R.lcm id≠(R\T).lcm id ↔
      ∃ p e:ℕ,p.Prime∧0<e∧(∃ n∈R,p^e∣n)∧
        ∀ n∈R,p^e∣n→n∈T := by
  constructor
  · exact residual_useful_block_contains_carrier R T hR hT
  · rintro ⟨p,e,hp,he,⟨n,hn,hd⟩,hc⟩ hL
    have hdiv:p^e∣(R\T).lcm id:=by rw [←hL];exact hd.trans (Finset.dvd_lcm hn)
    obtain ⟨m,hm,hmdiv⟩:=CompactPole.prime_power_lcm_carrier (R\T) p e hp he
      (fun m hm=>hR m (Finset.mem_sdiff.mp hm).1) hdiv
    exact (Finset.mem_sdiff.mp hm).2 (hc m (Finset.mem_sdiff.mp hm).1 hmdiv)
#print axioms residual_useful_block_iff
end
end Erdos287
