import CompactPengPrimeResidueUnit
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactPrimeDensity {k:ℕ} (W:ℕ) (d f:Fin k→ℕ):ℝ:=
  if compactTupleAllowed W (d,f) then
    1/((W.totient:ℝ)*∏ j,((Nat.lcm (d j) (f j)).totient:ℝ))
  else 0

def compactThetaIoc (q b X Y:ℕ):ℝ:=
  ∑ p∈Ioc X Y,if p≡b [MOD q]∧p.Prime then Real.log p else 0

/-- This is the precise analytic progression input required by the arithmetic proof.
It is separated from the elementary CRT and density lemmas. -/
def compactThetaBound (X Y:ℕ) (E:ℝ):Prop:=
  ∀ q b:ℕ,0<q→q≤X→b.Coprime q→
    |compactThetaIoc q b X Y-((Y:ℝ)-X)/q.totient|≤E

theorem compact_pair_theta_error {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k)
    (d f:Fin k→ℕ) (hW:0<W) (hA:compactSlopeConditions a W)
    (hd:∀ j,Squarefree (d j)) (hf:∀ j,Squarefree (f j))
    (hdi:d i=1) (hfi:f i=1) (hLR:L≤R)
    (hQ:a i*W*(∏ j,Nat.lcm (d j) (f j))≤a i*L+1)
    (E:ℝ) (hE:0≤E)
    (hTh:compactThetaBound (a i*L+1) (a i*R+1) E):
    |compactPrimePairCount a W L R i d f-((R:ℝ)-L)*compactPrimeDensity W d f|≤E:=by
  classical
  let q:=fun j=>Nat.lcm (d j) (f j)
  by_cases hAllowed:compactTupleAllowed W (d,f)
  · obtain ⟨r,hr⟩:=compact_compatible_pair_residue a W hW hA (d,f) hAllowed
    have hr0:W∣r ∧ ∀ j,q j∣a j*r+1:=(hr r).mpr (Nat.ModEq.refl r)
    have hi:q i=1:=by simp [q,hdi,hfi]
    have hunit:=compact_prime_residue_unit a q W r i hA hr0.1 hr0.2 hi
    have hpos:0<a i*W*(∏ j,q j):=by
      exact Nat.mul_pos (Nat.mul_pos (hA.1 i) hW) (Finset.prod_pos (fun j _=>Nat.lcm_pos (Nat.pos_of_ne_zero (hd j).ne_zero) (Nat.pos_of_ne_zero (hf j).ne_zero)))
    have hTh':=hTh (a i*W*(∏ j,q j)) (a i*r+1) hpos hQ hunit
    rw [compact_prime_pair_progression a W L R i d f r (hA.1 i) hr]
    have hρ:((a i*R+1:ℕ):ℝ)-((a i*L+1:ℕ):ℝ)=(a i:ℝ)*((R:ℝ)-L):=by push_cast;ring
    have hD:=compact_tuple_prime_density W (a i) (hA.1 i) hW (hA.2.1 i) (d,f) hAllowed
    have heq:(((a i*R+1:ℕ):ℝ)-((a i*L+1:ℕ):ℝ))/(a i*W*(∏ j,q j)).totient=((R:ℝ)-L)*compactPrimeDensity W d f:=by
      rw [hρ,mul_comm, mul_div_assoc,hD]
      unfold compactPrimeDensity
      rw [if_pos hAllowed]
      simp [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]
    change |compactThetaIoc (a i*(W*∏ j,q j)) (a i*r+1) (a i*L+1) (a i*R+1)-_|≤_
    rw [←heq]
    simpa [Nat.mul_assoc] using hTh'
  · rw [compact_incompatible_pairs_zero a W L R i d f hA hd hf hAllowed]
    simp [compactPrimeDensity,hAllowed,hE]

#print axioms compact_pair_theta_error
end
end Erdos287.CompactPole
