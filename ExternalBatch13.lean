module

public import ExternalSeeds61
public import PowerFamilyWide
public import ExternalBatch12

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

def ext49Q : Nat := 440151499
def ext49Cut : Nat := 4*ext49Q^127
def ext49P : Nat := ext49Cut+1
def ext49U : Nat := 1358*(ext49Cut/500)
theorem ext49Qprime : ext49Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed440151499.1, fun d hlo hhi hd => extSeed440151499.2 d hd hlo hhi⟩
theorem ext49Pprime : ext49P.Prime := by
  apply prime_of_power_modular_checks ext49P ext49Q 126 2 3650 <;> first | exact ext49Qprime | decide +kernel
theorem ext49Window : intervalExcluded ext49P ext49U :=
  power_family_window_wide ext49Q 126 4 10 ext49U ext49Qprime ext49Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext49Complete : intervalExcluded 2 ext49U :=
  intervalExcluded_join _ _ _ _ ext48Complete ext49Window (by decide +kernel)

def ext50Q : Nat := 847659343
def ext50Cut : Nat := 4*ext50Q^123
def ext50P : Nat := ext50Cut+1
def ext50U : Nat := 1358*(ext50Cut/500)
theorem ext50Qprime : ext50Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed847659343.1, fun d hlo hhi hd => extSeed847659343.2 d hd hlo hhi⟩
theorem ext50Pprime : ext50P.Prime := by
  apply prime_of_power_modular_checks ext50P ext50Q 122 2 3652 <;> first | exact ext50Qprime | decide +kernel
theorem ext50Window : intervalExcluded ext50P ext50U :=
  power_family_window_wide ext50Q 122 4 10 ext50U ext50Qprime ext50Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext50Complete : intervalExcluded 2 ext50U :=
  intervalExcluded_join _ _ _ _ ext49Complete ext50Window (by decide +kernel)

def ext51Q : Nat := 21087617
def ext51Cut : Nat := 4*ext51Q^150
def ext51P : Nat := ext51Cut+1
def ext51U : Nat := 1358*(ext51Cut/500)
theorem ext51Qprime : ext51Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed21087617.1, fun d hlo hhi hd => extSeed21087617.2 d hd hlo hhi⟩
theorem ext51Pprime : ext51P.Prime := by
  apply prime_of_power_modular_checks ext51P ext51Q 149 2 3653 <;> first | exact ext51Qprime | decide +kernel
theorem ext51Window : intervalExcluded ext51P ext51U :=
  power_family_window_wide ext51Q 149 4 10 ext51U ext51Qprime ext51Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext51Complete : intervalExcluded 2 ext51U :=
  intervalExcluded_join _ _ _ _ ext50Complete ext51Window (by decide +kernel)

def ext52Q : Nat := 2060062723
def ext52Cut : Nat := 4*ext52Q^118
def ext52P : Nat := ext52Cut+1
def ext52U : Nat := 1358*(ext52Cut/500)
theorem ext52Qprime : ext52Q.Prime :=
  Nat.prime_def_lt'.mpr ⟨extSeed2060062723.1, fun d hlo hhi hd => extSeed2060062723.2 d hd hlo hhi⟩
theorem ext52Pprime : ext52P.Prime := by
  apply prime_of_power_modular_checks ext52P ext52Q 117 2 3654 <;> first | exact ext52Qprime | decide +kernel
theorem ext52Window : intervalExcluded ext52P ext52U :=
  power_family_window_wide ext52Q 117 4 10 ext52U ext52Qprime ext52Pprime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ext52Complete : intervalExcluded 2 ext52U :=
  intervalExcluded_join _ _ _ _ ext51Complete ext52Window (by decide +kernel)

#print axioms ext52Complete
end Erdos287
