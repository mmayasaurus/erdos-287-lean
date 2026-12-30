import CompactDemandRankActual
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- For an actual gap-safe sum-one selection, if each demanded site
is paired with a neighbor then the rank-ten row forces at least
one of those neighbors into the selection. -/
theorem rank_ten_actual_contact_clause (S:Finset ℕ) (neighbor:ℕ→ℕ)
    (hS:S⊆Finset.Icc 40 280) (h:(∑ d∈S,(1:ℚ)/d)=1)
    (hn:∀ d∈rankTenDemand,d+1=neighbor d ∨ neighbor d+1=d)
    (hg:∀ d,40≤d→d<280→d∈S∨d+1∈S):
    ∃ d∈rankTenDemand,neighbor d∈S := by
  classical
  by_contra! hh
  apply rank_ten_actual_omission S hS h
  intro d hd
  have hb:∀ d∈rankTenDemand,41≤d∧d<280:=by decide +kernel
  obtain ⟨ha,hb'⟩:=hb d hd
  rcases hn d hd with he|he
  · exact (hg d (by omega) hb').resolve_right (he ▸ hh d hd)
  · have hc:=hg (neighbor d) (by omega) (by omega)
    rw [he] at hc
    exact hc.resolve_left (hh d hd)
#print axioms rank_ten_actual_contact_clause
end Erdos287
