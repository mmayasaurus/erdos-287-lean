import ReflectionPathBounds
open scoped BigOperators
namespace Erdos287
/-- There is no oriented 4-cycle of actual adjacent carriers for
the eligible equal-square identity 59²+83²=71²+73². All four
carrier congruences and the reflection equations are enforced. -/
theorem actual_59_reflection_four_no_cycle (x y z w:ℕ) (b c d e:Bool)
    (hx:x≤3480)
    (h1:(y:ℤ)=59^2-(x:ℤ)+(if b then 1 else -1))
    (h2:(z:ℤ)=71^2-(y:ℤ)+(if c then 1 else -1))
    (h3:(w:ℤ)=83^2-(z:ℤ)+(if d then 1 else -1))
    (h4:(x:ℤ)=73^2-(w:ℤ)+(if e then 1 else -1))
    (hp:59∣x) (hq:71∣y) (hr:83∣z) (hs:73∣w):False:=by
  let eb:ℤ:=if b then 1 else -1
  let ec:ℤ:=if c then 1 else -1
  let ed:ℤ:=if d then 1 else -1
  let ee:ℤ:=if e then 1 else -1
  change (y:ℤ)=59^2-(x:ℤ)+eb at h1
  change (z:ℤ)=71^2-(y:ℤ)+ec at h2
  change (w:ℤ)=83^2-(z:ℤ)+ed at h3
  change (x:ℤ)=73^2-(w:ℤ)+ee at h4
  have he:eb-ec+ed-ee=0:=by linarith
  apply reflection59_no_start x b c d e hx he
  intro p hp'
  simp [reflection59Primes] at hp'
  rcases hp' with rfl|rfl|rfl|rfl
  · simpa [reflection59Paths,reflectPath] using (show (59:ℤ)∣(x:ℤ) by exact_mod_cast hp)
  · have hh:reflectPath [(59^2,eb)] x=(y:ℤ):=by simpa [reflectPath] using h1.symm
    change (71:ℤ)∣reflectPath [(59^2,eb)] x
    rw [hh]
    exact_mod_cast hq
  · have hh:reflectPath [(59^2,eb),(71^2,ec)] x=(z:ℤ):=by simp [reflectPath];linarith
    change (83:ℤ)∣reflectPath [(59^2,eb),(71^2,ec)] x
    rw [hh]
    exact_mod_cast hr
  · have hh:reflectPath [(59^2,eb),(71^2,ec),(83^2,ed)] x=(w:ℤ):=by simp [reflectPath];linarith
    change (73:ℤ)∣reflectPath [(59^2,eb),(71^2,ec),(83^2,ed)] x
    rw [hh]
    exact_mod_cast hs
#print axioms actual_59_reflection_four_no_cycle
end Erdos287
