module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch09

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext37Q : Nat := 404602181
def ext37Cut : Nat := 2*ext37Q^127
def ext37P : Nat := ext37Cut+1
def ext37U : Nat := 1358*(ext37Cut/500)
theorem ext37Qprime : ext37Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed404602181.1, fun d hlo hhi hd => extSeed404602181.2 d hd hlo hhi⟩
theorem ext37Pprime : ext37P.Prime := by
  apply prime_of_power_modular_checks ext37P ext37Q 126 2 3634 <;> first | exact ext37Qprime | decide +kernel
theorem ext37Window : intervalExcluded ext37P ext37U :=
  power_family_window_wide ext37Q 126 2 5 ext37U ext37Qprime ext37Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext37Complete : intervalExcluded 2 ext37U :=
  intervalExcluded_join _ _ _ _ ext36Complete ext37Window (by decide +kernel)

def ext38Q : Nat := 407620397
def ext38Cut : Nat := 2*ext38Q^127
def ext38P : Nat := ext38Cut+1
def ext38U : Nat := 1358*(ext38Cut/500)
theorem ext38Qprime : ext38Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed407620397.1, fun d hlo hhi hd => extSeed407620397.2 d hd hlo hhi⟩
theorem ext38Pprime : ext38P.Prime := by
  apply prime_of_power_modular_checks ext38P ext38Q 126 2 3635 <;> first | exact ext38Qprime | decide +kernel
theorem ext38Window : intervalExcluded ext38P ext38U :=
  power_family_window_wide ext38Q 126 2 5 ext38U ext38Qprime ext38Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext38Complete : intervalExcluded 2 ext38U :=
  intervalExcluded_join _ _ _ _ ext37Complete ext38Window (by decide +kernel)

def ext39Q : Nat := 410449097
def ext39Cut : Nat := 2*ext39Q^127
def ext39P : Nat := ext39Cut+1
def ext39U : Nat := 1358*(ext39Cut/500)
theorem ext39Qprime : ext39Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed410449097.1, fun d hlo hhi hd => extSeed410449097.2 d hd hlo hhi⟩
theorem ext39Pprime : ext39P.Prime := by
  apply prime_of_power_modular_checks ext39P ext39Q 126 2 3636 <;> first | exact ext39Qprime | decide +kernel
theorem ext39Window : intervalExcluded ext39P ext39U :=
  power_family_window_wide ext39Q 126 2 5 ext39U ext39Qprime ext39Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext39Complete : intervalExcluded 2 ext39U :=
  intervalExcluded_join _ _ _ _ ext38Complete ext39Window (by decide +kernel)

def ext40Q : Nat := 413387081
def ext40Cut : Nat := 2*ext40Q^127
def ext40P : Nat := ext40Cut+1
def ext40U : Nat := 1358*(ext40Cut/500)
theorem ext40Qprime : ext40Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed413387081.1, fun d hlo hhi hd => extSeed413387081.2 d hd hlo hhi⟩
theorem ext40Pprime : ext40P.Prime := by
  apply prime_of_power_modular_checks ext40P ext40Q 126 2 3638 <;> first | exact ext40Qprime | decide +kernel
theorem ext40Window : intervalExcluded ext40P ext40U :=
  power_family_window_wide ext40Q 126 2 5 ext40U ext40Qprime ext40Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext40Complete : intervalExcluded 2 ext40U :=
  intervalExcluded_join _ _ _ _ ext39Complete ext40Window (by decide +kernel)

#print axioms ext40Complete
end Erdos287
