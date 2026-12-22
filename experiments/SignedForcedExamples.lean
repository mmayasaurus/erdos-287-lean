module
public import SignedForcedRow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

-- Signed representatives chosen by multiplying inverse cofactors by 10080.
def signed149939 : Nat → Int := fun c =>
  ([10080,5040,3360,2520,2016,1680,1440,1260,1120,1008,28178,840,69978,720,672,630,-8227,560,-7361,504,480,14089,-19119,420] : List Int)[c-1]?.getD 0

theorem signed149939_omit13 :
    ∀ ks ∈ choices (List.range' 1 24),
    149939 ∣ (ks.map (fun k => 5354228880/k)).sum → 13 ∉ ks := by
  intro ks hm he h13
  refine forbidden_request_signed 149939 5354228880 52069 signed149939 [13] (List.range' 1 24)
    (by decide +kernel) ?_ ?_ ks hm he ?_
  · decide +kernel
  · intro x hlo hhi
    have hl : 35271 ≤ x := hlo
    have hu : x ≤ 146595 := hhi
    change x % (149939 : Int) ≠ 0
    rw [Int.emod_eq_of_lt (by omega) (by omega : x < 149939)]
    omega
  · intro r hr _
    have eq : r = 13 := by simpa using hr
    simpa [eq] using h13
#print axioms signed149939_omit13

def signed1170683 : Nat → Int := fun c => ([10080, 5040, 3360, 2520, 2016, 1680, 1440, 1260, 1120, 1008, 533045, 840, 270933, 720, 672] : List Int)[c-1]?.getD 0
theorem signed1170683_omit6 :
    ∀ ks ∈ choices (List.range' 1 15),
    1170683 ∣ (ks.map (fun k => 360360/k)).sum → 6 ∉ ks := by
  intro ks hm he hkept
  refine forbidden_request_signed 1170683 360360 40933 signed1170683 [6] (List.range' 1 15)
    (by decide +kernel) (by decide +kernel) ?_ ks hm he ?_
  · intro x hlo hhi
    have hl : 1680 ≤ x := hlo
    have hu : x ≤ 835734 := hhi
    change x % (1170683 : Int) ≠ 0
    rw [Int.emod_eq_of_lt (by omega) (by omega : x < 1170683)]
    omega
  · intro r hr _
    have eq : r = 6 := by simpa using hr
    simpa [eq] using hkept
#print axioms signed1170683_omit6

def signed1488559 : Nat → Int := fun c => ([10080, 5040, 3360, 2520, 2016, 1680, 1440, 1260, 1120, 1008, 406887, 840, 344289, 720, 672] : List Int)[c-1]?.getD 0
theorem signed1488559_omit6 :
    ∀ ks ∈ choices (List.range' 1 15),
    1488559 ∣ (ks.map (fun k => 360360/k)).sum → 6 ∉ ks := by
  intro ks hm he hkept
  refine forbidden_request_signed 1488559 360360 1405283 signed1488559 [6] (List.range' 1 15)
    (by decide +kernel) (by decide +kernel) ?_ ks hm he ?_
  · intro x hlo hhi
    have hl : 1680 ≤ x := hlo
    have hu : x ≤ 782932 := hhi
    change x % (1488559 : Int) ≠ 0
    rw [Int.emod_eq_of_lt (by omega) (by omega : x < 1488559)]
    omega
  · intro r hr _
    have eq : r = 6 := by simpa using hr
    simpa [eq] using hkept
#print axioms signed1488559_omit6
end Erdos287
