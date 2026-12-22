module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch05

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext21Q : Nat := 360771317
def ext21Cut : Nat := 2*ext21Q^127
def ext21P : Nat := ext21Cut+1
def ext21U : Nat := 1358*(ext21Cut/500)
theorem ext21Qprime : ext21Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed360771317.1, fun d hlo hhi hd => extSeed360771317.2 d hd hlo hhi⟩
theorem ext21Pprime : ext21P.Prime := by
  apply prime_of_power_modular_checks ext21P ext21Q 126 2 3613 <;> first | exact ext21Qprime | decide +kernel
theorem ext21Window : intervalExcluded ext21P ext21U :=
  power_family_window_wide ext21Q 126 2 5 ext21U ext21Qprime ext21Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext21Complete : intervalExcluded 2 ext21U :=
  intervalExcluded_join _ _ _ _ ext20Complete ext21Window (by decide +kernel)

def ext22Q : Nat := 363347759
def ext22Cut : Nat := 2*ext22Q^127
def ext22P : Nat := ext22Cut+1
def ext22U : Nat := 1358*(ext22Cut/500)
theorem ext22Qprime : ext22Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed363347759.1, fun d hlo hhi hd => extSeed363347759.2 d hd hlo hhi⟩
theorem ext22Pprime : ext22P.Prime := by
  apply prime_of_power_modular_checks ext22P ext22Q 126 2 3614 <;> first | exact ext22Qprime | decide +kernel
theorem ext22Window : intervalExcluded ext22P ext22U :=
  power_family_window_wide ext22Q 126 2 5 ext22U ext22Qprime ext22Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext22Complete : intervalExcluded 2 ext22U :=
  intervalExcluded_join _ _ _ _ ext21Complete ext22Window (by decide +kernel)

def ext23Q : Nat := 365934539
def ext23Cut : Nat := 2*ext23Q^127
def ext23P : Nat := ext23Cut+1
def ext23U : Nat := 1358*(ext23Cut/500)
theorem ext23Qprime : ext23Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed365934539.1, fun d hlo hhi hd => extSeed365934539.2 d hd hlo hhi⟩
theorem ext23Pprime : ext23P.Prime := by
  apply prime_of_power_modular_checks ext23P ext23Q 126 2 3615 <;> first | exact ext23Qprime | decide +kernel
theorem ext23Window : intervalExcluded ext23P ext23U :=
  power_family_window_wide ext23Q 126 2 5 ext23U ext23Qprime ext23Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext23Complete : intervalExcluded 2 ext23U :=
  intervalExcluded_join _ _ _ _ ext22Complete ext23Window (by decide +kernel)

def ext24Q : Nat := 368570441
def ext24Cut : Nat := 2*ext24Q^127
def ext24P : Nat := ext24Cut+1
def ext24U : Nat := 1358*(ext24Cut/500)
theorem ext24Qprime : ext24Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed368570441.1, fun d hlo hhi hd => extSeed368570441.2 d hd hlo hhi⟩
theorem ext24Pprime : ext24P.Prime := by
  apply prime_of_power_modular_checks ext24P ext24Q 126 2 3617 <;> first | exact ext24Qprime | decide +kernel
theorem ext24Window : intervalExcluded ext24P ext24U :=
  power_family_window_wide ext24Q 126 2 5 ext24U ext24Qprime ext24Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext24Complete : intervalExcluded 2 ext24U :=
  intervalExcluded_join _ _ _ _ ext23Complete ext24Window (by decide +kernel)

#print axioms ext24Complete
end Erdos287
