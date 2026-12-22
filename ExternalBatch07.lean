module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch06

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext25Q : Nat := 371212469
def ext25Cut : Nat := 2*ext25Q^127
def ext25P : Nat := ext25Cut+1
def ext25U : Nat := 1358*(ext25Cut/500)
theorem ext25Qprime : ext25Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed371212469.1, fun d hlo hhi hd => extSeed371212469.2 d hd hlo hhi⟩
theorem ext25Pprime : ext25P.Prime := by
  apply prime_of_power_modular_checks ext25P ext25Q 126 2 3618 <;> first | exact ext25Qprime | decide +kernel
theorem ext25Window : intervalExcluded ext25P ext25U :=
  power_family_window_wide ext25Q 126 2 5 ext25U ext25Qprime ext25Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext25Complete : intervalExcluded 2 ext25U :=
  intervalExcluded_join _ _ _ _ ext24Complete ext25Window (by decide +kernel)

def ext26Q : Nat := 373983947
def ext26Cut : Nat := 2*ext26Q^127
def ext26P : Nat := ext26Cut+1
def ext26U : Nat := 1358*(ext26Cut/500)
theorem ext26Qprime : ext26Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed373983947.1, fun d hlo hhi hd => extSeed373983947.2 d hd hlo hhi⟩
theorem ext26Pprime : ext26P.Prime := by
  apply prime_of_power_modular_checks ext26P ext26Q 126 2 3619 <;> first | exact ext26Qprime | decide +kernel
theorem ext26Window : intervalExcluded ext26P ext26U :=
  power_family_window_wide ext26Q 126 2 5 ext26U ext26Qprime ext26Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext26Complete : intervalExcluded 2 ext26U :=
  intervalExcluded_join _ _ _ _ ext25Complete ext26Window (by decide +kernel)

def ext27Q : Nat := 376607051
def ext27Cut : Nat := 2*ext27Q^127
def ext27P : Nat := ext27Cut+1
def ext27U : Nat := 1358*(ext27Cut/500)
theorem ext27Qprime : ext27Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed376607051.1, fun d hlo hhi hd => extSeed376607051.2 d hd hlo hhi⟩
theorem ext27Pprime : ext27P.Prime := by
  apply prime_of_power_modular_checks ext27P ext27Q 126 2 3621 <;> first | exact ext27Qprime | decide +kernel
theorem ext27Window : intervalExcluded ext27P ext27U :=
  power_family_window_wide ext27Q 126 2 5 ext27U ext27Qprime ext27Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext27Complete : intervalExcluded 2 ext27U :=
  intervalExcluded_join _ _ _ _ ext26Complete ext27Window (by decide +kernel)

def ext28Q : Nat := 379299989
def ext28Cut : Nat := 2*ext28Q^127
def ext28P : Nat := ext28Cut+1
def ext28U : Nat := 1358*(ext28Cut/500)
theorem ext28Qprime : ext28Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed379299989.1, fun d hlo hhi hd => extSeed379299989.2 d hd hlo hhi⟩
theorem ext28Pprime : ext28P.Prime := by
  apply prime_of_power_modular_checks ext28P ext28Q 126 2 3622 <;> first | exact ext28Qprime | decide +kernel
theorem ext28Window : intervalExcluded ext28P ext28U :=
  power_family_window_wide ext28Q 126 2 5 ext28U ext28Qprime ext28Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext28Complete : intervalExcluded 2 ext28U :=
  intervalExcluded_join _ _ _ _ ext27Complete ext28Window (by decide +kernel)

#print axioms ext28Complete
end Erdos287
