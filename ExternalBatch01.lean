module

public import ExternalSeeds61
public import PowerFamilyWide
public import CompleteThrough60

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext1Q : Nat := 312517967
def ext1Cut : Nat := 2*ext1Q^127
def ext1P : Nat := ext1Cut+1
def ext1U : Nat := 1358*(ext1Cut/500)
theorem ext1Qprime : ext1Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed312517967.1, fun d hlo hhi hd => extSeed312517967.2 d hd hlo hhi⟩
theorem ext1Pprime : ext1P.Prime := by
  apply prime_of_power_modular_checks ext1P ext1Q 126 2 3586 <;> first | exact ext1Qprime | decide +kernel
theorem ext1Window : intervalExcluded ext1P ext1U :=
  power_family_window_wide ext1Q 126 2 5 ext1U ext1Qprime ext1Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext1Complete : intervalExcluded 2 ext1U :=
  intervalExcluded_join _ _ _ _ completeThrough60 ext1Window (by decide +kernel)

def ext2Q : Nat := 314815187
def ext2Cut : Nat := 2*ext2Q^127
def ext2P : Nat := ext2Cut+1
def ext2U : Nat := 1358*(ext2Cut/500)
theorem ext2Qprime : ext2Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed314815187.1, fun d hlo hhi hd => extSeed314815187.2 d hd hlo hhi⟩
theorem ext2Pprime : ext2P.Prime := by
  apply prime_of_power_modular_checks ext2P ext2Q 126 2 3588 <;> first | exact ext2Qprime | decide +kernel
theorem ext2Window : intervalExcluded ext2P ext2U :=
  power_family_window_wide ext2Q 126 2 5 ext2U ext2Qprime ext2Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext2Complete : intervalExcluded 2 ext2U :=
  intervalExcluded_join _ _ _ _ ext1Complete ext2Window (by decide +kernel)

def ext3Q : Nat := 317016281
def ext3Cut : Nat := 2*ext3Q^127
def ext3P : Nat := ext3Cut+1
def ext3U : Nat := 1358*(ext3Cut/500)
theorem ext3Qprime : ext3Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed317016281.1, fun d hlo hhi hd => extSeed317016281.2 d hd hlo hhi⟩
theorem ext3Pprime : ext3P.Prime := by
  apply prime_of_power_modular_checks ext3P ext3Q 126 2 3589 <;> first | exact ext3Qprime | decide +kernel
theorem ext3Window : intervalExcluded ext3P ext3U :=
  power_family_window_wide ext3Q 126 2 5 ext3U ext3Qprime ext3Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext3Complete : intervalExcluded 2 ext3U :=
  intervalExcluded_join _ _ _ _ ext2Complete ext3Window (by decide +kernel)

def ext4Q : Nat := 319342421
def ext4Cut : Nat := 2*ext4Q^127
def ext4P : Nat := ext4Cut+1
def ext4U : Nat := 1358*(ext4Cut/500)
theorem ext4Qprime : ext4Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed319342421.1, fun d hlo hhi hd => extSeed319342421.2 d hd hlo hhi⟩
theorem ext4Pprime : ext4P.Prime := by
  apply prime_of_power_modular_checks ext4P ext4Q 126 2 3590 <;> first | exact ext4Qprime | decide +kernel
theorem ext4Window : intervalExcluded ext4P ext4U :=
  power_family_window_wide ext4Q 126 2 5 ext4U ext4Qprime ext4Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext4Complete : intervalExcluded 2 ext4U :=
  intervalExcluded_join _ _ _ _ ext3Complete ext4Window (by decide +kernel)

#print axioms ext4Complete
end Erdos287
