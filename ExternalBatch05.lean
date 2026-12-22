module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch04

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext17Q : Nat := 350512079
def ext17Cut : Nat := 2*ext17Q^127
def ext17P : Nat := ext17Cut+1
def ext17U : Nat := 1358*(ext17Cut/500)
theorem ext17Qprime : ext17Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed350512079.1, fun d hlo hhi hd => extSeed350512079.2 d hd hlo hhi⟩
theorem ext17Pprime : ext17P.Prime := by
  apply prime_of_power_modular_checks ext17P ext17Q 126 2 3607 <;> first | exact ext17Qprime | decide +kernel
theorem ext17Window : intervalExcluded ext17P ext17U :=
  power_family_window_wide ext17Q 126 2 5 ext17U ext17Qprime ext17Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext17Complete : intervalExcluded 2 ext17U :=
  intervalExcluded_join _ _ _ _ ext16Complete ext17Window (by decide +kernel)

def ext18Q : Nat := 353119271
def ext18Cut : Nat := 2*ext18Q^127
def ext18P : Nat := ext18Cut+1
def ext18U : Nat := 1358*(ext18Cut/500)
theorem ext18Qprime : ext18Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed353119271.1, fun d hlo hhi hd => extSeed353119271.2 d hd hlo hhi⟩
theorem ext18Pprime : ext18P.Prime := by
  apply prime_of_power_modular_checks ext18P ext18Q 126 2 3609 <;> first | exact ext18Qprime | decide +kernel
theorem ext18Window : intervalExcluded ext18P ext18U :=
  power_family_window_wide ext18Q 126 2 5 ext18U ext18Qprime ext18Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext18Complete : intervalExcluded 2 ext18U :=
  intervalExcluded_join _ _ _ _ ext17Complete ext18Window (by decide +kernel)

def ext19Q : Nat := 355596947
def ext19Cut : Nat := 2*ext19Q^127
def ext19P : Nat := ext19Cut+1
def ext19U : Nat := 1358*(ext19Cut/500)
theorem ext19Qprime : ext19Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed355596947.1, fun d hlo hhi hd => extSeed355596947.2 d hd hlo hhi⟩
theorem ext19Pprime : ext19P.Prime := by
  apply prime_of_power_modular_checks ext19P ext19Q 126 2 3610 <;> first | exact ext19Qprime | decide +kernel
theorem ext19Window : intervalExcluded ext19P ext19U :=
  power_family_window_wide ext19Q 126 2 5 ext19U ext19Qprime ext19Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext19Complete : intervalExcluded 2 ext19U :=
  intervalExcluded_join _ _ _ _ ext18Complete ext19Window (by decide +kernel)

def ext20Q : Nat := 358230779
def ext20Cut : Nat := 2*ext20Q^127
def ext20P : Nat := ext20Cut+1
def ext20U : Nat := 1358*(ext20Cut/500)
theorem ext20Qprime : ext20Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed358230779.1, fun d hlo hhi hd => extSeed358230779.2 d hd hlo hhi⟩
theorem ext20Pprime : ext20P.Prime := by
  apply prime_of_power_modular_checks ext20P ext20Q 126 2 3611 <;> first | exact ext20Qprime | decide +kernel
theorem ext20Window : intervalExcluded ext20P ext20U :=
  power_family_window_wide ext20Q 126 2 5 ext20U ext20Qprime ext20Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext20Complete : intervalExcluded 2 ext20U :=
  intervalExcluded_join _ _ _ _ ext19Complete ext20Window (by decide +kernel)

#print axioms ext20Complete
end Erdos287
