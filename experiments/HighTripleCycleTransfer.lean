import HighTripleDoubleContact
namespace Erdos287

/-- A singleton-deleting block and a singleton-restoring block cannot
form a two-edge dependency cycle when their two row multipliers exceed
the cross-product threshold and the first triple is exactly neutral. -/
theorem high_mixed_triple_no_two_cycle (A B:Finset ℕ) (label:ℕ→Bool)
    (p q M a b c e:ℕ)
    (hp:0<p) (hq:q.Prime) (hhigh:M<p*q)
    (ha:0<a) (hac:a<c) (hae:a<e) (hc:p*c≤M) (he:p*e≤M) (hne:c≠e)
    (hh:(1:ℚ)/a=1/c+1/e)
    (hdel₁:∀ t∈A\B,label t=false→t=p*a)
    (hadd₂:∀ t∈B\A,label t=true→t=q*b)
    (hdel₂:∀ t∈A\B,label t=true→∃ d:ℕ,t=q*d)
    (hadd₁:∀ t∈B\A,label t=false→t=p*c∨t=p*e):
    ¬(blockEdge A B label false true∧blockEdge A B label true false) := by
  rintro ⟨⟨t,ht,r,hr,had,htl,hrl⟩,⟨u,hu,v,hv,hadv,hul,hvl⟩⟩
  have h1:adjacentSites (p*a) (q*b) := by
    simpa [hdel₁ t ht htl,hadd₂ r hr hrl] using had
  obtain ⟨d,hd⟩:=hdel₂ u hu hul
  rcases hadd₁ v hv hvl with h|h
  · have h2:adjacentSites (p*c) (q*d):=by
      rw [hd,h] at hadv
      exact hadv.elim Or.inr Or.inl
    exact high_neutral_triple_no_double_contact p q M a b c d e hp hq hhigh ha hac hae hc he hne hh h1 h2
  · have h2:adjacentSites (p*e) (q*d):=by
      rw [hd,h] at hadv
      exact hadv.elim Or.inr Or.inl
    exact high_neutral_triple_no_double_contact p q M a b e d c hp hq hhigh ha hae hac he hc hne.symm
      (by rw [add_comm]; exact hh) h1 h2
#print axioms high_mixed_triple_no_two_cycle
end Erdos287
