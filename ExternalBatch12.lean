module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch11

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext45Q : Nat := 963049363
def ext45Cut : Nat := 4*ext45Q^122
def ext45P : Nat := ext45Cut+1
def ext45U : Nat := 1358*(ext45Cut/500)
theorem ext45Qprime : ext45Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed963049363.1, fun d hlo hhi hd => extSeed963049363.2 d hd hlo hhi⟩
theorem ext45Pprime : ext45P.Prime := by
  apply prime_of_power_modular_checks ext45P ext45Q 121 2 3644 <;> first | exact ext45Qprime | decide +kernel
theorem ext45Window : intervalExcluded ext45P ext45U :=
  power_family_window_wide ext45Q 121 4 10 ext45U ext45Qprime ext45Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext45Complete : intervalExcluded 2 ext45U :=
  intervalExcluded_join _ _ _ _ ext44Complete ext45Window (by decide +kernel)

def ext46Q : Nat := 2001553
def ext46Cut : Nat := 4*ext46Q^174
def ext46P : Nat := ext46Cut+1
def ext46U : Nat := 1358*(ext46Cut/500)
theorem ext46Qprime : ext46Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed2001553.1, fun d hlo hhi hd => extSeed2001553.2 d hd hlo hhi⟩
theorem ext46Pprime : ext46P.Prime := by
  apply prime_of_power_modular_checks ext46P ext46Q 173 2 3646 <;> first | exact ext46Qprime | decide +kernel
theorem ext46Window : intervalExcluded ext46P ext46U :=
  power_family_window_wide ext46Q 173 4 10 ext46U ext46Qprime ext46Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext46Complete : intervalExcluded 2 ext46U :=
  intervalExcluded_join _ _ _ _ ext45Complete ext46Window (by decide +kernel)

def ext47Q : Nat := 29090339
def ext47Cut : Nat := 2*ext47Q^147
def ext47P : Nat := ext47Cut+1
def ext47U : Nat := 1358*(ext47Cut/500)
theorem ext47Qprime : ext47Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed29090339.1, fun d hlo hhi hd => extSeed29090339.2 d hd hlo hhi⟩
theorem ext47Pprime : ext47P.Prime := by
  apply prime_of_power_modular_checks ext47P ext47Q 146 2 3647 <;> first | exact ext47Qprime | decide +kernel
theorem ext47Window : intervalExcluded ext47P ext47U :=
  power_family_window_wide ext47Q 146 2 5 ext47U ext47Qprime ext47Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext47Complete : intervalExcluded 2 ext47U :=
  intervalExcluded_join _ _ _ _ ext46Complete ext47Window (by decide +kernel)

def ext48Q : Nat := 206782519511
def ext48Cut : Nat := 2*ext48Q^97
def ext48P : Nat := ext48Cut+1
def ext48U : Nat := 1358*(ext48Cut/500)
theorem ext48Qprime : ext48Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed206782519511.1, fun d hlo hhi hd => extSeed206782519511.2 d hd hlo hhi⟩
theorem ext48Pprime : ext48P.Prime := by
  apply prime_of_power_modular_checks ext48P ext48Q 96 2 3649 <;> first | exact ext48Qprime | decide +kernel
theorem ext48Window : intervalExcluded ext48P ext48U :=
  power_family_window_wide ext48Q 96 2 5 ext48U ext48Qprime ext48Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext48Complete : intervalExcluded 2 ext48U :=
  intervalExcluded_join _ _ _ _ ext47Complete ext48Window (by decide +kernel)

#print axioms ext48Complete
end Erdos287
