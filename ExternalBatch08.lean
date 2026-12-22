module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch07

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext29Q : Nat := 382025051
def ext29Cut : Nat := 2*ext29Q^127
def ext29P : Nat := ext29Cut+1
def ext29U : Nat := 1358*(ext29Cut/500)
theorem ext29Qprime : ext29Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed382025051.1, fun d hlo hhi hd => extSeed382025051.2 d hd hlo hhi⟩
theorem ext29Pprime : ext29P.Prime := by
  apply prime_of_power_modular_checks ext29P ext29Q 126 2 3623 <;> first | exact ext29Qprime | decide +kernel
theorem ext29Window : intervalExcluded ext29P ext29U :=
  power_family_window_wide ext29Q 126 2 5 ext29U ext29Qprime ext29Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext29Complete : intervalExcluded 2 ext29U :=
  intervalExcluded_join _ _ _ _ ext28Complete ext29Window (by decide +kernel)

def ext30Q : Nat := 384775409
def ext30Cut : Nat := 2*ext30Q^127
def ext30P : Nat := ext30Cut+1
def ext30U : Nat := 1358*(ext30Cut/500)
theorem ext30Qprime : ext30Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed384775409.1, fun d hlo hhi hd => extSeed384775409.2 d hd hlo hhi⟩
theorem ext30Pprime : ext30P.Prime := by
  apply prime_of_power_modular_checks ext30P ext30Q 126 2 3624 <;> first | exact ext30Qprime | decide +kernel
theorem ext30Window : intervalExcluded ext30P ext30U :=
  power_family_window_wide ext30Q 126 2 5 ext30U ext30Qprime ext30Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext30Complete : intervalExcluded 2 ext30U :=
  intervalExcluded_join _ _ _ _ ext29Complete ext30Window (by decide +kernel)

def ext31Q : Nat := 387538187
def ext31Cut : Nat := 2*ext31Q^127
def ext31P : Nat := ext31Cut+1
def ext31U : Nat := 1358*(ext31Cut/500)
theorem ext31Qprime : ext31Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed387538187.1, fun d hlo hhi hd => extSeed387538187.2 d hd hlo hhi⟩
theorem ext31Pprime : ext31P.Prime := by
  apply prime_of_power_modular_checks ext31P ext31Q 126 2 3626 <;> first | exact ext31Qprime | decide +kernel
theorem ext31Window : intervalExcluded ext31P ext31U :=
  power_family_window_wide ext31Q 126 2 5 ext31U ext31Qprime ext31Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext31Complete : intervalExcluded 2 ext31U :=
  intervalExcluded_join _ _ _ _ ext30Complete ext31Window (by decide +kernel)

def ext32Q : Nat := 390333137
def ext32Cut : Nat := 2*ext32Q^127
def ext32P : Nat := ext32Cut+1
def ext32U : Nat := 1358*(ext32Cut/500)
theorem ext32Qprime : ext32Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed390333137.1, fun d hlo hhi hd => extSeed390333137.2 d hd hlo hhi⟩
theorem ext32Pprime : ext32P.Prime := by
  apply prime_of_power_modular_checks ext32P ext32Q 126 2 3627 <;> first | exact ext32Qprime | decide +kernel
theorem ext32Window : intervalExcluded ext32P ext32U :=
  power_family_window_wide ext32Q 126 2 5 ext32U ext32Qprime ext32Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext32Complete : intervalExcluded 2 ext32U :=
  intervalExcluded_join _ _ _ _ ext31Complete ext32Window (by decide +kernel)

#print axioms ext32Complete
end Erdos287
