module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch01

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext5Q : Nat := 321616637
def ext5Cut : Nat := 2*ext5Q^127
def ext5P : Nat := ext5Cut+1
def ext5U : Nat := 1358*(ext5Cut/500)
theorem ext5Qprime : ext5Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed321616637.1, fun d hlo hhi hd => extSeed321616637.2 d hd hlo hhi⟩
theorem ext5Pprime : ext5P.Prime := by
  apply prime_of_power_modular_checks ext5P ext5Q 126 2 3592 <;> first | exact ext5Qprime | decide +kernel
theorem ext5Window : intervalExcluded ext5P ext5U :=
  power_family_window_wide ext5Q 126 2 5 ext5U ext5Qprime ext5Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext5Complete : intervalExcluded 2 ext5U :=
  intervalExcluded_join _ _ _ _ ext4Complete ext5Window (by decide +kernel)

def ext6Q : Nat := 323930951
def ext6Cut : Nat := 2*ext6Q^127
def ext6P : Nat := ext6Cut+1
def ext6U : Nat := 1358*(ext6Cut/500)
theorem ext6Qprime : ext6Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed323930951.1, fun d hlo hhi hd => extSeed323930951.2 d hd hlo hhi⟩
theorem ext6Pprime : ext6P.Prime := by
  apply prime_of_power_modular_checks ext6P ext6Q 126 2 3593 <;> first | exact ext6Qprime | decide +kernel
theorem ext6Window : intervalExcluded ext6P ext6U :=
  power_family_window_wide ext6Q 126 2 5 ext6U ext6Qprime ext6Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext6Complete : intervalExcluded 2 ext6U :=
  intervalExcluded_join _ _ _ _ ext5Complete ext6Window (by decide +kernel)

def ext7Q : Nat := 326285159
def ext7Cut : Nat := 2*ext7Q^127
def ext7P : Nat := ext7Cut+1
def ext7U : Nat := 1358*(ext7Cut/500)
theorem ext7Qprime : ext7Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed326285159.1, fun d hlo hhi hd => extSeed326285159.2 d hd hlo hhi⟩
theorem ext7Pprime : ext7P.Prime := by
  apply prime_of_power_modular_checks ext7P ext7Q 126 2 3594 <;> first | exact ext7Qprime | decide +kernel
theorem ext7Window : intervalExcluded ext7P ext7U :=
  power_family_window_wide ext7Q 126 2 5 ext7U ext7Qprime ext7Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext7Complete : intervalExcluded 2 ext7U :=
  intervalExcluded_join _ _ _ _ ext6Complete ext7Window (by decide +kernel)

def ext8Q : Nat := 328591397
def ext8Cut : Nat := 2*ext8Q^127
def ext8P : Nat := ext8Cut+1
def ext8U : Nat := 1358*(ext8Cut/500)
theorem ext8Qprime : ext8Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed328591397.1, fun d hlo hhi hd => extSeed328591397.2 d hd hlo hhi⟩
theorem ext8Pprime : ext8P.Prime := by
  apply prime_of_power_modular_checks ext8P ext8Q 126 2 3596 <;> first | exact ext8Qprime | decide +kernel
theorem ext8Window : intervalExcluded ext8P ext8U :=
  power_family_window_wide ext8Q 126 2 5 ext8U ext8Qprime ext8Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext8Complete : intervalExcluded 2 ext8U :=
  intervalExcluded_join _ _ _ _ ext7Complete ext8Window (by decide +kernel)

#print axioms ext8Complete
end Erdos287
