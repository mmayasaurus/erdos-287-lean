module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch03

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext13Q : Nat := 340756571
def ext13Cut : Nat := 2*ext13Q^127
def ext13P : Nat := ext13Cut+1
def ext13U : Nat := 1358*(ext13Cut/500)
theorem ext13Qprime : ext13Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed340756571.1, fun d hlo hhi hd => extSeed340756571.2 d hd hlo hhi⟩
theorem ext13Pprime : ext13P.Prime := by
  apply prime_of_power_modular_checks ext13P ext13Q 126 2 3602 <;> first | exact ext13Qprime | decide +kernel
theorem ext13Window : intervalExcluded ext13P ext13U :=
  power_family_window_wide ext13Q 126 2 5 ext13U ext13Qprime ext13Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext13Complete : intervalExcluded 2 ext13U :=
  intervalExcluded_join _ _ _ _ ext12Complete ext13Window (by decide +kernel)

def ext14Q : Nat := 343170167
def ext14Cut : Nat := 2*ext14Q^127
def ext14P : Nat := ext14Cut+1
def ext14U : Nat := 1358*(ext14Cut/500)
theorem ext14Qprime : ext14Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed343170167.1, fun d hlo hhi hd => extSeed343170167.2 d hd hlo hhi⟩
theorem ext14Pprime : ext14P.Prime := by
  apply prime_of_power_modular_checks ext14P ext14Q 126 2 3604 <;> first | exact ext14Qprime | decide +kernel
theorem ext14Window : intervalExcluded ext14P ext14U :=
  power_family_window_wide ext14Q 126 2 5 ext14U ext14Qprime ext14Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext14Complete : intervalExcluded 2 ext14U :=
  intervalExcluded_join _ _ _ _ ext13Complete ext14Window (by decide +kernel)

def ext15Q : Nat := 345522179
def ext15Cut : Nat := 2*ext15Q^127
def ext15P : Nat := ext15Cut+1
def ext15U : Nat := 1358*(ext15Cut/500)
theorem ext15Qprime : ext15Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed345522179.1, fun d hlo hhi hd => extSeed345522179.2 d hd hlo hhi⟩
theorem ext15Pprime : ext15P.Prime := by
  apply prime_of_power_modular_checks ext15P ext15Q 126 2 3605 <;> first | exact ext15Qprime | decide +kernel
theorem ext15Window : intervalExcluded ext15P ext15U :=
  power_family_window_wide ext15Q 126 2 5 ext15U ext15Qprime ext15Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext15Complete : intervalExcluded 2 ext15U :=
  intervalExcluded_join _ _ _ _ ext14Complete ext15Window (by decide +kernel)

def ext16Q : Nat := 348027257
def ext16Cut : Nat := 2*ext16Q^127
def ext16P : Nat := ext16Cut+1
def ext16U : Nat := 1358*(ext16Cut/500)
theorem ext16Qprime : ext16Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed348027257.1, fun d hlo hhi hd => extSeed348027257.2 d hd hlo hhi⟩
theorem ext16Pprime : ext16P.Prime := by
  apply prime_of_power_modular_checks ext16P ext16Q 126 2 3606 <;> first | exact ext16Qprime | decide +kernel
theorem ext16Window : intervalExcluded ext16P ext16U :=
  power_family_window_wide ext16Q 126 2 5 ext16U ext16Qprime ext16Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext16Complete : intervalExcluded 2 ext16U :=
  intervalExcluded_join _ _ _ _ ext15Complete ext16Window (by decide +kernel)

#print axioms ext16Complete
end Erdos287
