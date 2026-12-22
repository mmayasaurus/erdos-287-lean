module

public import ReplayCore

@[expose] public section

namespace Erdos287

def verifiedBaseUpper : Nat := 382613443
def earlyLower : Nat := runQ 47826313 2 1
def earlyLadderUpper : Nat := 858988211239796718174213
def wideLower : Nat := runQ 95357623 52 1
def earlyUpper : Nat :=
  381185219244960776204622798194589878857417272332616682539469868641615417785666328820964948335432532885427126626573411739149117629379557737669727589422795325435
def midLower : Nat := runQ 116063459 497 3

theorem earlyBaseSeam : earlyLower ≤ verifiedBaseUpper + 1 := by decide +kernel
theorem earlyLadderSeam : wideLower ≤ earlyLadderUpper + 1 := by decide +kernel

theorem earlyMiddleSeam : midLower ≤ earlyUpper + 1 := by decide +kernel

theorem assemblyFromVerifiedBase (ceiling : Nat)
    (base : intervalExcluded 2 verifiedBaseUpper)
    (early : intervalExcluded earlyLower earlyLadderUpper)
    (wide : intervalExcluded wideLower earlyUpper)
    (mid  : intervalExcluded midLower ceiling) : intervalExcluded 2 ceiling :=
  intervalExcluded_join _ _ _ _
    (intervalExcluded_join _ _ _ _
      (intervalExcluded_join _ _ _ _ base early earlyBaseSeam) wide earlyLadderSeam)
    mid earlyMiddleSeam

#print axioms assemblyFromVerifiedBase
end Erdos287
