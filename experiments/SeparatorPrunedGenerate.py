from pathlib import Path
from math import gcd,lcm
from difficult_scan import ordergreedy,forbidden,primes
a,b=16,62;F=forbidden(a,b,primes(b));ds=ordergreedy(a,b,F)
Q=set(ds);P=[];G=1;D=lcm(*ds);T=[];C=[]
for d in ds:
 Q.remove(d);P.append(d);H=gcd(lcm(*P),lcm(*Q) if Q else 1)
 N=[e for e in [d-1,d+1] if e in Q]
 T.append(f'({G},{H},{d},'+('∅' if not N else '{'+','.join(map(str,N))+'}')+','+str(d in (a,b)).lower()+')')
 C.append(f'({D//lcm(*P)},{D//lcm(*Q) if Q else D})')
 G=H
s=f'''module
public import GapSeparatorRational
public import SeparatorAntichain
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def prunedSteps16_62 : List SiteInstruction := [{','.join(T)}]
def prunedCovers16_62 : List (ℕ×ℕ) := [{','.join(C)}]
theorem pruned16_62_check :
    certificateCheck {D} 16 62 ∅ (Finset.Icc 16 62) prunedSteps16_62 prunedCovers16_62=true := by decide +kernel
theorem pruned16_62_no : ¬(((1,∅):CutMaskState)∈runPruned [(0,∅)] prunedSteps16_62) := by decide +kernel
theorem pruned16_62_pos : ∀ t∈prunedSteps16_62,0<t.1∧0<t.2.2.1 := by decide +kernel
theorem pruned16_62_full (S : Finset ℕ) (ha : 16∈S) (hb : 62∈S)
    (hs : S⊆Finset.Icc 16 62) (hg : ∀ d,16≤d→d<62→d∈S∨d+1∈S)
    (hm : selectedWeight {D} S (Finset.Icc 16 62)={D}) : False := by
  apply certified_excludes {D} 16 62 S prunedSteps16_62 (by decide) ha hb hs
    (certificateCheck_sound _ _ _ _ _ _ _ pruned16_62_check) (by rfl) hg hm
  intro h
  apply pruned16_62_no
  exact pruned_accepts _ _ pruned16_62_pos h

theorem pruned16_62_rational (xs : List ℕ)
    (ho : xs.Pairwise (·<·)) (hs : ∀ d∈xs,16≤d∧d≤62)
    (ha : 16∈xs) (hb : 62∈xs)
    (hg : ∀ d,16≤d→d<62→d∈xs∨d+1∈xs) (hm : unitSum xs=1) : False := by
  apply pruned16_62_full xs.toFinset (by simpa) (by simpa) ?_ ?_ ?_
  · intro d hd;exact Finset.mem_Icc.mpr (hs d (by simpa using hd))
  · intro d h1 h2;simpa using hg d h1 h2
  · apply selectedWeight_unitSum _ _ _ _ (ho.imp (fun h=>ne_of_lt h)) (by decide) hs _ hm
    have hc : ∀ d : Fin 63,16≤d.val→d.val∣{D} := by decide +kernel
    intro d h1 h2
    exact hc ⟨d,by omega⟩ h1
#print axioms pruned16_62_rational
end Erdos287
'''
Path('restore/sources/SeparatorPrunedFixture.lean').write_text(s)
