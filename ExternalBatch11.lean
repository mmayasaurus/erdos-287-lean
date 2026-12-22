module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch10

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext41Q : Nat := 416370347
def ext41Cut : Nat := 2*ext41Q^127
def ext41P : Nat := ext41Cut+1
def ext41U : Nat := 1358*(ext41Cut/500)
theorem ext41Qprime : ext41Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed416370347.1, fun d hlo hhi hd => extSeed416370347.2 d hd hlo hhi⟩
theorem ext41Pprime : ext41P.Prime := by
  apply prime_of_power_modular_checks ext41P ext41Q 126 2 3639 <;> first | exact ext41Qprime | decide +kernel
theorem ext41Window : intervalExcluded ext41P ext41U :=
  power_family_window_wide ext41Q 126 2 5 ext41U ext41Qprime ext41Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext41Complete : intervalExcluded 2 ext41U :=
  intervalExcluded_join _ _ _ _ ext40Complete ext41Window (by decide +kernel)

def ext42Q : Nat := 419377769
def ext42Cut : Nat := 2*ext42Q^127
def ext42P : Nat := ext42Cut+1
def ext42U : Nat := 1358*(ext42Cut/500)
theorem ext42Qprime : ext42Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed419377769.1, fun d hlo hhi hd => extSeed419377769.2 d hd hlo hhi⟩
theorem ext42Pprime : ext42P.Prime := by
  apply prime_of_power_modular_checks ext42P ext42Q 126 2 3640 <;> first | exact ext42Qprime | decide +kernel
theorem ext42Window : intervalExcluded ext42P ext42U :=
  power_family_window_wide ext42Q 126 2 5 ext42U ext42Qprime ext42Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext42Complete : intervalExcluded 2 ext42U :=
  intervalExcluded_join _ _ _ _ ext41Complete ext42Window (by decide +kernel)

def ext43Q : Nat := 422398001
def ext43Cut : Nat := 2*ext43Q^127
def ext43P : Nat := ext43Cut+1
def ext43U : Nat := 1358*(ext43Cut/500)
theorem ext43Qprime : ext43Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed422398001.1, fun d hlo hhi hd => extSeed422398001.2 d hd hlo hhi⟩
theorem ext43Pprime : ext43P.Prime := by
  apply prime_of_power_modular_checks ext43P ext43Q 126 2 3642 <;> first | exact ext43Qprime | decide +kernel
theorem ext43Window : intervalExcluded ext43P ext43U :=
  power_family_window_wide ext43Q 126 2 5 ext43U ext43Qprime ext43Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext43Complete : intervalExcluded 2 ext43U :=
  intervalExcluded_join _ _ _ _ ext42Complete ext43Window (by decide +kernel)

def ext44Q : Nat := 425535101
def ext44Cut : Nat := 2*ext44Q^127
def ext44P : Nat := ext44Cut+1
def ext44U : Nat := 1358*(ext44Cut/500)
theorem ext44Qprime : ext44Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed425535101.1, fun d hlo hhi hd => extSeed425535101.2 d hd hlo hhi⟩
theorem ext44Pprime : ext44P.Prime := by
  apply prime_of_power_modular_checks ext44P ext44Q 126 2 3643 <;> first | exact ext44Qprime | decide +kernel
theorem ext44Window : intervalExcluded ext44P ext44U :=
  power_family_window_wide ext44Q 126 2 5 ext44U ext44Qprime ext44Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext44Complete : intervalExcluded 2 ext44U :=
  intervalExcluded_join _ _ _ _ ext43Complete ext44Window (by decide +kernel)

#print axioms ext44Complete
end Erdos287
