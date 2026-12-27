import TerminalHaloRowFixture
open scoped BigOperators
namespace Erdos287

/-- A prime row with required cofactors and individually forbidden
cofactors has to admit the entire joint prescription. No amount of
row-local singleton consistency suffices without this test. -/
theorem terminal_row_prescribed_menu (A J F O:Finset ℕ) (M p D K:ℕ)
    (hp:p.Prime) (hpM:p≤M) (hph:M<p*p)
    (hA:∀ n∈A,0<n∧n≤M) (hg:(gridMass A).den∣K)
    (hpK:¬p∣K) (hJ:ordinaryRowCofactors A p⊆J)
    (hdiv:∀ c∈J,c∣D) (hF:∀ c∈F,p*c∈A)
    (hO:∀ c∈O,p*c∉A) :
    ∃ C∈J.powerset,F⊆C∧Disjoint C O∧p∣∑ c∈C,D/c:=by
  refine ⟨ordinaryRowCofactors A p,Finset.mem_powerset.mpr hJ,?_,?_,
    terminal_row_numerator A J M p D K hp hpM hph hA hg hpK hJ hdiv⟩
  · intro c hc
    exact (ordinary_row_image_mem A p c hp.pos).mpr (hF c hc)
  · apply Finset.disjoint_left.mpr
    intro c hc ho
    exact hO c ho ((ordinary_row_image_mem A p c hp.pos).mp hc)

/-- Forced holes outside a row force its neighboring cofactors
into the menu, including all simultaneous contacts. -/
theorem terminal_halo_prescribed_menu (A J O F:Finset ℕ) (a M p D K:ℕ)
    (hp:p.Prime) (hpM:p≤M) (hph:M<p*p)
    (hA:∀ n∈A,0<n∧n≤M) (hg:(gridMass A).den∣K)
    (hpK:¬p∣K) (hJ:ordinaryRowCofactors A p⊆J)
    (hdiv:∀ c∈J,c∣D) (hO:∀ n∈O,n∉A)
    (hgap:gapSafe A a M)
    (hF:∀ c∈F,(a≤p*c∧p*c<M∧p*c+1∈O)∨(a<p*c∧p*c≤M∧p*c-1∈O)) :
    ∃ C∈J.powerset,F⊆C∧p∣∑ c∈C,D/c:=by
  have hF':∀ c∈F,p*c∈A:=by
    intro c hc
    rcases hF c hc with ⟨hl,hh,ho⟩|⟨hl,hh,ho⟩
    · exact (hgap.2.2 (p*c) hl hh).resolve_right (hO _ ho)
    · have h:= (hgap.2.2 (p*c-1) (by omega) (by omega)).resolve_left (hO _ ho)
      rwa [show p*c-1+1=p*c by omega] at h
  obtain ⟨C,hC,hsub,_,hpass⟩:=terminal_row_prescribed_menu A J F ∅ M p D K hp hpM hph hA hg hpK hJ hdiv hF' (by simp)
  exact ⟨C,hC,hsub,hpass⟩
#print axioms terminal_row_prescribed_menu
#print axioms terminal_halo_prescribed_menu
end Erdos287
