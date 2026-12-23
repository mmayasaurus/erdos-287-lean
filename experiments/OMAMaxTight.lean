module
public import OMAExtendedTighterInterval
public import OMAProth
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def omaMaxTightP : Nat := 23716987556929788383385664835304724625960500578663040694984919567979085538616194016197574119392864802379679296821548190819348113588778240473021658620913375406657167748762899831006744041956193867252367360000*2^10140+1
def omaMaxTightQ : Nat := 23708209989366157817736743419747617029873912680595437793173304127724467076166669147945835564944532876101966610183198247003352796004178396564630458895294976674086236154481344353645157534168645312897351680000*2^10140+1
def omaMaxTightN : Nat := 2701*omaMaxTightP
def omaMaxTightU : Nat := 135913*(omaMaxTightN/50000)
private theorem omaMaxTightPrimeP : IsPrimeNat omaMaxTightP :=
  oma_proth omaMaxTightP 10139 73 10823 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem omaMaxTightPrimeQ : IsPrimeNat omaMaxTightQ :=
  oma_proth omaMaxTightQ 10139 431 10823 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem omaMaxTightWindow : intervalExcluded (omaMaxTightN+1) omaMaxTightU :=
  oma_adjacent_window_tighter omaMaxTightP omaMaxTightQ omaMaxTightN omaMaxTightU 7342 7344
    omaMaxTightPrimeP.1 omaMaxTightPrimeQ.1 omaMaxTightPrimeP.2 omaMaxTightPrimeQ.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem omaMaxTightJoin (h : intervalExcluded 2 (2^10835-1)) : intervalExcluded 2 omaMaxTightU :=
  intervalExcluded_join _ _ _ _ h omaMaxTightWindow (by decide +kernel)
#print axioms omaMaxTightJoin
end Erdos287
