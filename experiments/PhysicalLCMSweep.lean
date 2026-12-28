import PhysicalTriangularPools
import InitializedProtectedDigitRepair
import ProtectedShortRowBaseline
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- Once a compatible starting pattern is available, a descending
family of actual greatest-layer pools can clear all represented
digits. The initial divisor is preserved and each predecessor
digit is either already in that divisor or earlier in the order. -/
theorem physical_lcm_sweep (n a M D:ℕ) (A:Finset ℕ)
    (P:Fin n→Finset ℕ) (p j:Fin n→ℕ)
    (hD:0<D) (hinit:D∣∑ d∈A,Nat.lcmUpto M/d)
    (hpres:∀ i,∀ d∈P i,D∣Nat.lcmUpto M/d)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hp:∀ i,(p i).Prime) (hj:∀ i,0<j i∧j i≤Nat.log (p i) M)
    (horder:∀ i k:Fin n,i<k→p k^j k<p i^j i)
    (hgeo:∀ i,∀ d∈P i,0<d∧d≤M∧d.factorization (p i)=j i∧
      ∀ r:ℕ,r.Prime → r ≠ p i → r^(d.factorization r)<p i^j i)
    (hgap:∀ i,∀ d∈P i,a<d∧d<M∧d%2=0∧d-1∈A∧d+1∈A)
    (hprefix:∀ i:Fin n,p i^(Nat.log (p i) M-j i)∣D ∨
      ∃ k:Fin n,k < i ∧ p k=p i ∧ j k=j i+1)
    (hfull:∀ i,∀ t:ZMod (p i),∃ S⊆P i,
      ∑ d∈S,((Nat.lcmUpto M/d/p i^(Nat.log (p i) M-j i):ℕ):ZMod (p i))=t):
    ∃ T⊆Finset.univ.biUnion P,compactGapSafe (compactToggleSites A T) a M ∧
      D∣∑ d∈compactToggleSites A T,Nat.lcmUpto M/d ∧
      ∀ i,p i^(Nat.log (p i) M-j i+1)∣∑ d∈compactToggleSites A T,Nat.lcmUpto M/d := by
  obtain ⟨hdis,hdiv,htri⟩:=physical_triangular_layer_pools M n P p j hp hj horder hgeo
  let b:Fin n→ℕ:=fun i=>p i^(Nat.log (p i) M-j i)
  have htri':∀ i k:Fin n,i<k→∀ d∈P k,b i*p i∣Nat.lcmUpto M/d:=by
    intro i k hik d hd
    simpa [b,pow_succ] using htri i k hik d hd
  have hprior:∀ i:Fin n,∀ x:ℤ,(D:ℤ)∣x→(∀ k:Fin n,k < i →((b k*p k:ℕ):ℤ)∣x)→(b i:ℤ)∣x:=by
    intro i x hx hprev
    rcases hprefix i with h|⟨k,hki,hpk,hjk⟩
    · exact dvd_trans (by exact_mod_cast h) hx
    · have he:b k*p k=b i:=by
        dsimp [b]
        rw [hpk,hjk,←pow_succ]
        congr 1
        have h: j k≤Nat.log (p k) M:=(hj k).2
        rw [hpk,hjk] at h
        omega
      simpa [he] using hprev k hki
  obtain ⟨T,hT,hg',hD',hpass⟩:=initialized_protected_nested_digit_repair n a M P A
    (fun d=>Nat.lcmUpto M/d) b p D hD hinit hpres hA hg hgap hdis
    (fun i=>pow_pos (hp i).pos _) (fun i=>(hp i).pos) htri' hdiv hprior hfull
  exact ⟨T,hT,hg',hD',fun i=>by simpa [b,pow_succ] using hpass i⟩

#print axioms physical_lcm_sweep
end Erdos287
