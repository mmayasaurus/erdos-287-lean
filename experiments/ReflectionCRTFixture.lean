import ReflectionCRTUnique
open scoped BigOperators
namespace Erdos287

theorem reflection_square_identity_fixture:
    (59:ℕ)^2+83^2=71^2+73^2:=by decide +kernel

def reflection59Primes:Finset ℕ:={59,71,83,73}
def reflection59Paths (e f g:ℤ) (p:ℕ):List (ℤ×ℤ):=
  if p=59 then [] else if p=71 then [(59^2,e)] else if p=83 then [(59^2,e),(71^2,f)] else [(59^2,e),(71^2,f),(83^2,g)]

def reflection59Start (b c d:Bool):ℕ:=
  if !b && !c && !d then 18083559
  else if !b && !c && d then 22255803
  else if !b && c && d then 11967619
  else if b && !c && !d then 15502427
  else if b && c && !d then 5214243 else 9386487

theorem reflection59_cert (b c d e:Bool)
    (h:(if b then (1:ℤ) else -1)-(if c then 1 else -1)+(if d then 1 else -1)-(if e then 1 else -1)=0):
    3480<reflection59Start b c d ∧ reflection59Start b c d≤25381150 ∧
    ∀ p∈reflection59Primes,(p:ℤ)∣reflectPath
      (reflection59Paths (if b then 1 else -1) (if c then 1 else -1) (if d then 1 else -1) p)
      (reflection59Start b c d):=by
  cases b <;> cases c <;> cases d <;> cases e <;> norm_num at h <;> decide +kernel

/-- A concrete near-scale square coincidence fails every allowable
contact sign vector. Six CRT residues, not exhaustive site enumeration. -/
theorem reflection59_no_start (x:ℕ) (b c d e:Bool)
    (hx:x≤3480)
    (h:(if b then (1:ℤ) else -1)-(if c then 1 else -1)+(if d then 1 else -1)-(if e then 1 else -1)=0)
    (hX:∀ p∈reflection59Primes,(p:ℤ)∣reflectPath
      (reflection59Paths (if b then 1 else -1) (if c then 1 else -1) (if d then 1 else -1) p) x):False:=by
  obtain ⟨hlo,hhi,hY⟩:=reflection59_cert b c d e h
  have hp:∀ p∈reflection59Primes,p.Prime:=by decide +kernel
  have hd:25381150<∏ p∈reflection59Primes,p:=by decide +kernel
  have he:=reflection_path_crt_unique reflection59Primes
    (reflection59Paths (if b then 1 else -1) (if c then 1 else -1) (if d then 1 else -1))
    x (reflection59Start b c d) 25381150 hp (by omega) hhi hd hX hY
  omega
#print axioms reflection_square_identity_fixture
#print axioms reflection59_cert
#print axioms reflection59_no_start
end Erdos287
