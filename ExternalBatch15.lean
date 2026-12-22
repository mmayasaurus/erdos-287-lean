module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch14

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext57Q : Nat := 12721333
def ext57Cut : Nat := 4*ext57Q^155
def ext57P : Nat := ext57Cut+1
def ext57U : Nat := 1358*(ext57Cut/500)
theorem ext57Qprime : ext57Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed12721333.1, fun d hlo hhi hd => extSeed12721333.2 d hd hlo hhi⟩
theorem ext57Pprime : ext57P.Prime := by
  apply prime_of_power_modular_checks ext57P ext57Q 154 2 3662 <;> first | exact ext57Qprime | decide +kernel
theorem ext57Window : intervalExcluded ext57P ext57U :=
  power_family_window_wide ext57Q 154 4 10 ext57U ext57Qprime ext57Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext57Complete : intervalExcluded 2 ext57U :=
  intervalExcluded_join _ _ _ _ ext56Complete ext57Window (by decide +kernel)

def ext58Q : Nat := 144633493
def ext58Cut : Nat := 4*ext58Q^135
def ext58P : Nat := ext58Cut+1
def ext58U : Nat := 1358*(ext58Cut/500)
theorem ext58Qprime : ext58Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed144633493.1, fun d hlo hhi hd => extSeed144633493.2 d hd hlo hhi⟩
theorem ext58Pprime : ext58P.Prime := by
  apply prime_of_power_modular_checks ext58P ext58Q 134 2 3663 <;> first | exact ext58Qprime | decide +kernel
theorem ext58Window : intervalExcluded ext58P ext58U :=
  power_family_window_wide ext58Q 134 4 10 ext58U ext58Qprime ext58Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext58Complete : intervalExcluded 2 ext58U :=
  intervalExcluded_join _ _ _ _ ext57Complete ext58Window (by decide +kernel)

def ext59Q : Nat := 231553043531
def ext59Cut : Nat := 2*ext59Q^97
def ext59P : Nat := ext59Cut+1
def ext59U : Nat := 1358*(ext59Cut/500)
theorem ext59Qprime : ext59Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed231553043531.1, fun d hlo hhi hd => extSeed231553043531.2 d hd hlo hhi⟩
theorem ext59Pprime : ext59P.Prime := by
  apply prime_of_power_modular_checks ext59P ext59Q 96 2 3664 <;> first | exact ext59Qprime | decide +kernel
theorem ext59Window : intervalExcluded ext59P ext59U :=
  power_family_window_wide ext59Q 96 2 5 ext59U ext59Qprime ext59Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext59Complete : intervalExcluded 2 ext59U :=
  intervalExcluded_join _ _ _ _ ext58Complete ext59Window (by decide +kernel)

def ext60Q : Nat := 25175586697
def ext60Cut : Nat := 4*ext60Q^106
def ext60P : Nat := ext60Cut+1
def ext60U : Nat := 1358*(ext60Cut/500)
theorem ext60Qprime : ext60Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed25175586697.1, fun d hlo hhi hd => extSeed25175586697.2 d hd hlo hhi⟩
theorem ext60Pprime : ext60P.Prime := by
  apply prime_of_power_modular_checks ext60P ext60Q 105 2 3666 <;> first | exact ext60Qprime | decide +kernel
theorem ext60Window : intervalExcluded ext60P ext60U :=
  power_family_window_wide ext60Q 105 4 10 ext60U ext60Qprime ext60Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext60Complete : intervalExcluded 2 ext60U :=
  intervalExcluded_join _ _ _ _ ext59Complete ext60Window (by decide +kernel)

#print axioms ext60Complete
end Erdos287
