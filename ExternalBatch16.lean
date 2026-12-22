module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch15

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext61Q : Nat := 10634216743
def ext61Cut : Nat := 4*ext61Q^110
def ext61P : Nat := ext61Cut+1
def ext61U : Nat := 1358*(ext61Cut/500)
theorem ext61Qprime : ext61Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed10634216743.1, fun d hlo hhi hd => extSeed10634216743.2 d hd hlo hhi⟩
theorem ext61Pprime : ext61P.Prime := by
  apply prime_of_power_modular_checks ext61P ext61Q 109 2 3667 <;> first | exact ext61Qprime | decide +kernel
theorem ext61Window : intervalExcluded ext61P ext61U :=
  power_family_window_wide ext61Q 109 4 10 ext61U ext61Qprime ext61Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext61Complete : intervalExcluded 2 ext61U :=
  intervalExcluded_join _ _ _ _ ext60Complete ext61Window (by decide +kernel)

def ext62Q : Nat := 20639318507
def ext62Cut : Nat := 2*ext62Q^107
def ext62P : Nat := ext62Cut+1
def ext62U : Nat := 1358*(ext62Cut/500)
theorem ext62Qprime : ext62Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed20639318507.1, fun d hlo hhi hd => extSeed20639318507.2 d hd hlo hhi⟩
theorem ext62Pprime : ext62P.Prime := by
  apply prime_of_power_modular_checks ext62P ext62Q 106 2 3669 <;> first | exact ext62Qprime | decide +kernel
theorem ext62Window : intervalExcluded ext62P ext62U :=
  power_family_window_wide ext62Q 106 2 5 ext62U ext62Qprime ext62Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext62Complete : intervalExcluded 2 ext62U :=
  intervalExcluded_join _ _ _ _ ext61Complete ext62Window (by decide +kernel)

def ext63Q : Nat := 3989543651
def ext63Cut : Nat := 2*ext63Q^115
def ext63P : Nat := ext63Cut+1
def ext63U : Nat := 1358*(ext63Cut/500)
theorem ext63Qprime : ext63Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed3989543651.1, fun d hlo hhi hd => extSeed3989543651.2 d hd hlo hhi⟩
theorem ext63Pprime : ext63P.Prime := by
  apply prime_of_power_modular_checks ext63P ext63Q 114 2 3670 <;> first | exact ext63Qprime | decide +kernel
theorem ext63Window : intervalExcluded ext63P ext63U :=
  power_family_window_wide ext63Q 114 2 5 ext63U ext63Qprime ext63Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext63Complete : intervalExcluded 2 ext63U :=
  intervalExcluded_join _ _ _ _ ext62Complete ext63Window (by decide +kernel)

def ext64Q : Nat := 59748713
def ext64Cut : Nat := 4*ext64Q^142
def ext64P : Nat := ext64Cut+1
def ext64U : Nat := 1358*(ext64Cut/500)
theorem ext64Qprime : ext64Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed59748713.1, fun d hlo hhi hd => extSeed59748713.2 d hd hlo hhi⟩
theorem ext64Pprime : ext64P.Prime := by
  apply prime_of_power_modular_checks ext64P ext64Q 141 2 3672 <;> first | exact ext64Qprime | decide +kernel
theorem ext64Window : intervalExcluded ext64P ext64U :=
  power_family_window_wide ext64Q 141 4 10 ext64U ext64Qprime ext64Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext64Complete : intervalExcluded 2 ext64U :=
  intervalExcluded_join _ _ _ _ ext63Complete ext64Window (by decide +kernel)

#print axioms ext64Complete
end Erdos287
