import DyadicReciprocalCarry
open scoped BigOperators
namespace Erdos287

def oneSiteFixtureW (j:ℕ):ℕ:=2520/(j+3)
def oneSiteFixtureX (j:ℕ):ℚ:= if j=1∨j=6 then 0 else if j=3 then 83/140 else 1
def oneSiteFixtureS:Finset ℕ:={3,5,6,7,8,10}
def oneSiteFixtureT:Finset ℕ:={3,5,7,8,10}

theorem one_site_fixture_exact : (83/140:ℚ)*gridMass oneSiteFixtureS+
    (1-83/140)*gridMass oneSiteFixtureT=1 ∧
    (∑ j∈Finset.range 8,(oneSiteFixtureW j:ℚ)*oneSiteFixtureX j)=2520:=by decide +kernel

theorem one_site_fixture_gap :
    gapSafe oneSiteFixtureS 3 10 ∧ gapSafe oneSiteFixtureT 3 10:=by
  constructor <;> refine ⟨by decide,by decide,?_⟩
  · intro i hi hj
    exact (show ∀ i∈Finset.Ico 3 10,i∈oneSiteFixtureS∨i+1∈oneSiteFixtureS from by decide +kernel) i (Finset.mem_Ico.mpr ⟨hi,hj⟩)
  · intro i hi hj
    exact (show ∀ i∈Finset.Ico 3 10,i∈oneSiteFixtureT∨i+1∈oneSiteFixtureT from by decide +kernel) i (Finset.mem_Ico.mpr ⟨hi,hj⟩)

theorem one_site_fixture_three_pass :
    (∑ j∈Finset.range 8,((oneSiteFixtureW j%504:ℕ):ℚ)*oneSiteFixtureX j)=1512 ∧
    (∑ j∈Finset.range 8,((oneSiteFixtureW j%1008:ℕ):ℚ)*oneSiteFixtureX j)=2520 ∧
    (∑ j∈Finset.range 8,((oneSiteFixtureW j%2016:ℕ):ℚ)*oneSiteFixtureX j)=2520:=by decide +kernel

theorem one_site_fixture_fourth_reject :
    ¬∃ z:ℤ,(∑ j∈Finset.range 8,((oneSiteFixtureW j%252:ℕ):ℚ)*oneSiteFixtureX j)=252*(z:ℚ):=by
  have h : (∑ j∈Finset.range 8,((oneSiteFixtureW j%252:ℕ):ℚ)*oneSiteFixtureX j)=1773/5:=by decide +kernel
  rw [h]
  rintro ⟨z,hz⟩
  have hh:(1773:ℚ)=1260*(z:ℚ):=by linarith
  have hz':(1773:ℤ)=1260*z:=by exact_mod_cast hh
  omega
#print axioms one_site_fixture_exact
#print axioms one_site_fixture_gap
#print axioms one_site_fixture_three_pass
#print axioms one_site_fixture_fourth_reject
end Erdos287
