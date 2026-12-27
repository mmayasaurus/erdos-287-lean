import ProtectedSwapGap
import DescendingPowerProtection
open scoped BigOperators
namespace Erdos287

/-- Actual divisibility of cleared reciprocal weights under the
physical maximal-prime-power order. Earlier row moduli are the
full prefix of digits through their current height. -/
theorem physical_layer_triangular (D d p f e v:ℕ)
    (hp:p.Prime) (hD:D≠0) (hd:d∣D) (hd0:0<d)
    (he:D.factorization p=e) (hv:∀ q:ℕ,q.Prime→q^((d.factorization q))≤v)
    (hv':v<p^f) (hf:0<f) :
    p^(e-(f-1))∣D/d := by
  have hval:d.factorization p≤f-1:=by
    by_contra! hh
    have hle:p^f≤p^(d.factorization p):=Nat.pow_le_pow_right hp.pos (by omega)
    have :=hv p hp
    omega
  exact descending_power_protection D d p e (f-1) hp hD hd0 hd he hval

/-- If the pools are ordered by strict physical size, the row
moduli are automatically triangular. This is a proof of repair
*conditional on full coverage of each pool at its stated modulus*.
It is stronger than one-step digit coverage, and no general pool
construction is asserted. -/
theorem physical_modular_pool_repair (n a M D:ℕ)
    (p f v:Fin n→ℕ) (P:Fin n→Finset ℕ) (A:Finset ℕ)
    (hD:D≠0) (hA:A⊆Finset.Icc a M) (hg:gapSafe A a M)
    (hp:∀ i,(p i).Prime∧0<f i)
    (hmod:∀ i,0<p i^(D.factorization (p i)-(f i-1)))
    (hgeo:∀ i,∀ d∈P i,a<d∧d<M∧d%2=0∧d-1∈A∧d+1∈A∧d∣D)
    (hsize:∀ i,∀ d∈P i,∀ q:ℕ,q.Prime→q^(d.factorization q)≤v i)
    (horder:∀ i j,i<j→v j<p i^f i)
    (hdis:∀ i j,i≠j→Disjoint (P i) (P j))
    (hfull:∀ i,∀ t:ZMod (p i^(D.factorization (p i)-(f i-1))),
         ∃ S⊆P i,∑ d∈S,(↑(D/d:ℕ):ZMod (p i^(D.factorization (p i)-(f i-1))))=t):
    ∃ T⊆Finset.univ.biUnion P,
      gapSafe (toggleSites A T) a M ∧
      ∀ i,p i^(D.factorization (p i)-(f i-1))∣∑ d∈toggleSites A T,D/d := by
  let G:=fun i:Fin n=>ZMod (p i^(D.factorization (p i)-(f i-1)))
  let w:=(fun i d=>(↑(D/d:ℕ):G i))
  have htri:∀ i j,i<j→∀ d∈P j,w i d=0:=by
    intro i j hij d hd
    have hsite:=hgeo j d hd
    have hv:=physical_layer_triangular D d (p i) (f i) (D.factorization (p i)) (v j)
      (hp i).1 hD hsite.2.2.2.2.2 (by omega) rfl (hsize j d hd) (horder i j hij) (hp i).2
    exact (ZMod.natCast_eq_zero_iff _ _).2 hv
  obtain ⟨T,hT,_,hg',ht⟩:=actual_triangular_gap_repair n a M G P A w (fun _=>0)
    hA hg (fun i d hd=>by obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hgeo i d hd;exact ⟨h1,h2,h3,h4,h5⟩)
    hdis htri hfull
  refine ⟨T,hT,hg',fun i=>?_⟩
  have hh:=ht i
  change ∑ d∈toggleSites A T,(↑(D/d:ℕ):G i)=0 at hh
  rw [←Nat.cast_sum] at hh
  exact (ZMod.natCast_eq_zero_iff _ _).mp hh
#print axioms physical_layer_triangular
#print axioms physical_modular_pool_repair
end Erdos287
