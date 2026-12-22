module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch13

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext53Q : Nat := 29590934899
def ext53Cut : Nat := 4*ext53Q^105
def ext53P : Nat := ext53Cut+1
def ext53U : Nat := 1358*(ext53Cut/500)
theorem ext53Qprime : ext53Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed29590934899.1, fun d hlo hhi hd => extSeed29590934899.2 d hd hlo hhi⟩
theorem ext53Pprime : ext53P.Prime := by
  apply prime_of_power_modular_checks ext53P ext53Q 104 2 3656 <;> first | exact ext53Qprime | decide +kernel
theorem ext53Window : intervalExcluded ext53P ext53U :=
  power_family_window_wide ext53Q 104 4 10 ext53U ext53Qprime ext53Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext53Complete : intervalExcluded 2 ext53U :=
  intervalExcluded_join _ _ _ _ ext52Complete ext53Window (by decide +kernel)

def ext54Q : Nat := 13875307
def ext54Cut : Nat := 4*ext54Q^154
def ext54P : Nat := ext54Cut+1
def ext54U : Nat := 1358*(ext54Cut/500)
theorem ext54Qprime : ext54Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed13875307.1, fun d hlo hhi hd => extSeed13875307.2 d hd hlo hhi⟩
theorem ext54Pprime : ext54P.Prime := by
  apply prime_of_power_modular_checks ext54P ext54Q 153 2 3657 <;> first | exact ext54Qprime | decide +kernel
theorem ext54Window : intervalExcluded ext54P ext54U :=
  power_family_window_wide ext54Q 153 4 10 ext54U ext54Qprime ext54Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext54Complete : intervalExcluded 2 ext54U :=
  intervalExcluded_join _ _ _ _ ext53Complete ext54Window (by decide +kernel)

def ext55Q : Nat := 3255683
def ext55Cut : Nat := 2*ext55Q^169
def ext55P : Nat := ext55Cut+1
def ext55U : Nat := 1358*(ext55Cut/500)
theorem ext55Qprime : ext55Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed3255683.1, fun d hlo hhi hd => extSeed3255683.2 d hd hlo hhi⟩
theorem ext55Pprime : ext55P.Prime := by
  apply prime_of_power_modular_checks ext55P ext55Q 168 2 3659 <;> first | exact ext55Qprime | decide +kernel
theorem ext55Window : intervalExcluded ext55P ext55U :=
  power_family_window_wide ext55Q 168 2 5 ext55U ext55Qprime ext55Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext55Complete : intervalExcluded 2 ext55U :=
  intervalExcluded_join _ _ _ _ ext54Complete ext55Window (by decide +kernel)

def ext56Q : Nat := 341267497
def ext56Cut : Nat := 4*ext56Q^129
def ext56P : Nat := ext56Cut+1
def ext56U : Nat := 1358*(ext56Cut/500)
theorem ext56Qprime : ext56Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed341267497.1, fun d hlo hhi hd => extSeed341267497.2 d hd hlo hhi⟩
theorem ext56Pprime : ext56P.Prime := by
  apply prime_of_power_modular_checks ext56P ext56Q 128 2 3660 <;> first | exact ext56Qprime | decide +kernel
theorem ext56Window : intervalExcluded ext56P ext56U :=
  power_family_window_wide ext56Q 128 4 10 ext56U ext56Qprime ext56Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext56Complete : intervalExcluded 2 ext56U :=
  intervalExcluded_join _ _ _ _ ext55Complete ext56Window (by decide +kernel)

#print axioms ext56Complete
end Erdos287
