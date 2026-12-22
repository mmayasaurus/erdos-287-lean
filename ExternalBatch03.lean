module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch02

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext9Q : Nat := 330978101
def ext9Cut : Nat := 2*ext9Q^127
def ext9P : Nat := ext9Cut+1
def ext9U : Nat := 1358*(ext9Cut/500)
theorem ext9Qprime : ext9Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed330978101.1, fun d hlo hhi hd => extSeed330978101.2 d hd hlo hhi⟩
theorem ext9Pprime : ext9P.Prime := by
  apply prime_of_power_modular_checks ext9P ext9Q 126 2 3597 <;> first | exact ext9Qprime | decide +kernel
theorem ext9Window : intervalExcluded ext9P ext9U :=
  power_family_window_wide ext9Q 126 2 5 ext9U ext9Qprime ext9Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext9Complete : intervalExcluded 2 ext9U :=
  intervalExcluded_join _ _ _ _ ext8Complete ext9Window (by decide +kernel)

def ext10Q : Nat := 333400631
def ext10Cut : Nat := 2*ext10Q^127
def ext10P : Nat := ext10Cut+1
def ext10U : Nat := 1358*(ext10Cut/500)
theorem ext10Qprime : ext10Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed333400631.1, fun d hlo hhi hd => extSeed333400631.2 d hd hlo hhi⟩
theorem ext10Pprime : ext10P.Prime := by
  apply prime_of_power_modular_checks ext10P ext10Q 126 2 3598 <;> first | exact ext10Qprime | decide +kernel
theorem ext10Window : intervalExcluded ext10P ext10U :=
  power_family_window_wide ext10Q 126 2 5 ext10U ext10Qprime ext10Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext10Complete : intervalExcluded 2 ext10U :=
  intervalExcluded_join _ _ _ _ ext9Complete ext10Window (by decide +kernel)

def ext11Q : Nat := 335755139
def ext11Cut : Nat := 2*ext11Q^127
def ext11P : Nat := ext11Cut+1
def ext11U : Nat := 1358*(ext11Cut/500)
theorem ext11Qprime : ext11Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed335755139.1, fun d hlo hhi hd => extSeed335755139.2 d hd hlo hhi⟩
theorem ext11Pprime : ext11P.Prime := by
  apply prime_of_power_modular_checks ext11P ext11Q 126 2 3599 <;> first | exact ext11Qprime | decide +kernel
theorem ext11Window : intervalExcluded ext11P ext11U :=
  power_family_window_wide ext11Q 126 2 5 ext11U ext11Qprime ext11Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext11Complete : intervalExcluded 2 ext11U :=
  intervalExcluded_join _ _ _ _ ext10Complete ext11Window (by decide +kernel)

def ext12Q : Nat := 338244281
def ext12Cut : Nat := 2*ext12Q^127
def ext12P : Nat := ext12Cut+1
def ext12U : Nat := 1358*(ext12Cut/500)
theorem ext12Qprime : ext12Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed338244281.1, fun d hlo hhi hd => extSeed338244281.2 d hd hlo hhi⟩
theorem ext12Pprime : ext12P.Prime := by
  apply prime_of_power_modular_checks ext12P ext12Q 126 2 3601 <;> first | exact ext12Qprime | decide +kernel
theorem ext12Window : intervalExcluded ext12P ext12U :=
  power_family_window_wide ext12Q 126 2 5 ext12U ext12Qprime ext12Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext12Complete : intervalExcluded 2 ext12U :=
  intervalExcluded_join _ _ _ _ ext11Complete ext12Window (by decide +kernel)

#print axioms ext12Complete
end Erdos287
