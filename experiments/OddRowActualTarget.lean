import OddCofactorAvailability
import OrdinaryPrimeRowTransfer
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- At sufficiently large scales an actual interval's ordinary
prime row with odd-cofactor reserve survives arbitrary blocking
within the explicit eighth-height budget and realizes any residue. -/
theorem eventually_odd_cofactor_targets (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p a:ℕ,p.Prime→0<a→2*a≤M→p≤M→M<p*p→2^k≤M/p→
      ∀ F:Finset ℕ,8*F.card+8≤M/p→
      ∀ r:ZMod p,∃ S⊆(((Finset.Icc ((a+p-1)/p) (M/p)).filter (fun c=>c%2=1))\F),
        (∑ c∈S,(c:ZMod p)⁻¹)=r := by
  filter_upwards [eventually_dyadic_full_target t ht] with k hk
  intro M B hM hB p a hp ha half hpM hph hheight F hF r
  have hN:=odd_row_eighth_available a M p hp.pos half F hF
  let J:=(((Finset.Icc ((a+p-1)/p) (M/p)).filter (fun c=>c%2=1))\F)
  have hJ:∀ c∈J,0<c ∧ c≤M/p ∧ c.Coprime p:=by
    intro c hc
    obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).1
    have hpos:0<c:=by
      by_contra! h
      have hc0:c=0:=by omega
      have hh: c%2=1:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
      omega
    have hcp:c<p:=by
      have hmul:=Nat.div_mul_le_self M p
      have hmul':p*c≤M:=by exact (Nat.le_div_iff_mul_le hp.pos).mp hhi |>.trans_eq (by omega : M=M) |> fun h=>by simpa [Nat.mul_comm] using h
      by_contra! h
      have hh:=Nat.mul_le_mul_left p h
      omega
    exact ⟨hpos,hhi,(hp.coprime_iff_not_dvd.mpr (fun h=>by have :=Nat.le_of_dvd hpos h;omega)).symm⟩
  exact hk M B hM hB p hp.pos hpM hph hheight J hJ hN r

#print axioms eventually_odd_cofactor_targets
end Erdos287
