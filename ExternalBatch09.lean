module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch08

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext33Q : Nat := 393221249
def ext33Cut : Nat := 2*ext33Q^127
def ext33P : Nat := ext33Cut+1
def ext33U : Nat := 1358*(ext33Cut/500)
theorem ext33Qprime : ext33Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed393221249.1, fun d hlo hhi hd => extSeed393221249.2 d hd hlo hhi⟩
theorem ext33Pprime : ext33P.Prime := by
  apply prime_of_power_modular_checks ext33P ext33Q 126 2 3628 <;> first | exact ext33Qprime | decide +kernel
theorem ext33Window : intervalExcluded ext33P ext33U :=
  power_family_window_wide ext33Q 126 2 5 ext33U ext33Qprime ext33Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext33Complete : intervalExcluded 2 ext33U :=
  intervalExcluded_join _ _ _ _ ext32Complete ext33Window (by decide +kernel)

def ext34Q : Nat := 395968439
def ext34Cut : Nat := 2*ext34Q^127
def ext34P : Nat := ext34Cut+1
def ext34U : Nat := 1358*(ext34Cut/500)
theorem ext34Qprime : ext34Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed395968439.1, fun d hlo hhi hd => extSeed395968439.2 d hd hlo hhi⟩
theorem ext34Pprime : ext34P.Prime := by
  apply prime_of_power_modular_checks ext34P ext34Q 126 2 3630 <;> first | exact ext34Qprime | decide +kernel
theorem ext34Window : intervalExcluded ext34P ext34U :=
  power_family_window_wide ext34Q 126 2 5 ext34U ext34Qprime ext34Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext34Complete : intervalExcluded 2 ext34U :=
  intervalExcluded_join _ _ _ _ ext33Complete ext34Window (by decide +kernel)

def ext35Q : Nat := 398843129
def ext35Cut : Nat := 2*ext35Q^127
def ext35P : Nat := ext35Cut+1
def ext35U : Nat := 1358*(ext35Cut/500)
theorem ext35Qprime : ext35Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed398843129.1, fun d hlo hhi hd => extSeed398843129.2 d hd hlo hhi⟩
theorem ext35Pprime : ext35P.Prime := by
  apply prime_of_power_modular_checks ext35P ext35Q 126 2 3631 <;> first | exact ext35Qprime | decide +kernel
theorem ext35Window : intervalExcluded ext35P ext35U :=
  power_family_window_wide ext35Q 126 2 5 ext35U ext35Qprime ext35Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext35Complete : intervalExcluded 2 ext35U :=
  intervalExcluded_join _ _ _ _ ext34Complete ext35Window (by decide +kernel)

def ext36Q : Nat := 401697239
def ext36Cut : Nat := 2*ext36Q^127
def ext36P : Nat := ext36Cut+1
def ext36U : Nat := 1358*(ext36Cut/500)
theorem ext36Qprime : ext36Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed401697239.1, fun d hlo hhi hd => extSeed401697239.2 d hd hlo hhi⟩
theorem ext36Pprime : ext36P.Prime := by
  apply prime_of_power_modular_checks ext36P ext36Q 126 2 3632 <;> first | exact ext36Qprime | decide +kernel
theorem ext36Window : intervalExcluded ext36P ext36U :=
  power_family_window_wide ext36Q 126 2 5 ext36U ext36Qprime ext36Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext36Complete : intervalExcluded 2 ext36U :=
  intervalExcluded_join _ _ _ _ ext35Complete ext36Window (by decide +kernel)

#print axioms ext36Complete
end Erdos287
