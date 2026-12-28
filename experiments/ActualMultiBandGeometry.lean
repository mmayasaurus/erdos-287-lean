import ProtectedPhysicalInterval
import ParityCofactorSupply
open scoped BigOperators
namespace Erdos287
/-- The physical denominator interval admits a whole rectangular
cofactor/prime block at each column scale. Its multiplier pool
has size at least H/(320 W) uniformly in the row prime. -/
theorem actual_multiband_rectangle (M P a W p:ℕ)
    (hP:0<P) (hW:0<W) (hp:p.Prime) (ha:5*a≤2*M)
    (hwidth:100≤M/(P*W)):
    ∃ E:Finset ℕ, (M:ℝ)/(320*(P:ℝ)*(W:ℝ))≤E.card ∧
      (∀ s∈E,0<s∧s.Coprime p∧s%2=(if p=2 then 1 else 0)) ∧
      ∀ s∈E,∀ q:ℕ,W≤q→q≤2*W→
        0<s*q∧P*(s*q)∈Finset.Icc a M ∧ s*q≤M/P := by
  obtain ⟨U,V,hU,hUV,hwidthV,hwidthM,haU,hVM,hwidthB⟩:=protected_physical_interval M (P*W) a (by positivity) hwidth ha
  let E:Finset ℕ:=(Finset.Icc U V).filter (fun s=>s%2=(if p=2 then 1 else 0)∧s.Coprime p)
  have hcount:(V-U+1)/4≤E.card:=by
    by_cases h:p=2
    · subst p
      simpa [E] using (Nat.div_le_div_left (show 2≤4 by decide) (show 0<2 by decide)).trans (odd_cofactor_interval_count U V)
    · simpa [E,h] using parity_coprime_interval_count U V 0 p hp h (by decide)
  have hlen:5≤V-U+1:=by omega
  have hfloor:V-U+1≤8*((V-U+1)/4):=by omega
  have hM: M≤320*(P*W)*E.card:=by
    have h1:=Nat.mul_le_mul_left (40*(P*W)) hfloor
    have h2:=Nat.mul_le_mul_left (320*(P*W)) hcount
    nlinarith only [hwidthM,h1,h2]
  refine ⟨E,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).2
    exact_mod_cast (show M≤E.card*(320*P*W) by nlinarith only [hM])
  · intro s hs
    obtain ⟨hmem,hpar,hcop⟩:=Finset.mem_filter.mp hs
    exact ⟨hU.trans_le (Finset.mem_Icc.mp hmem).1,hcop,hpar⟩
  · intro s hs q hq hq'
    obtain ⟨hmem,hpar,hcop⟩:=Finset.mem_filter.mp hs
    obtain ⟨hsU,hsV⟩:=Finset.mem_Icc.mp hmem
    have hs0:=hU.trans_le hsU
    have hq0:=hW.trans_le hq
    have hlo: a≤P*(s*q):=by
      have h1:=Nat.mul_le_mul (show U≤s from hsU) hq
      nlinarith only [haU, Nat.mul_le_mul_left P h1]
    have hhi:P*(s*q)≤M:=by
      have h1:=Nat.mul_le_mul hsV hq'
      nlinarith only [hVM,Nat.mul_le_mul_left P h1]
    exact ⟨Nat.mul_pos hs0 hq0,Finset.mem_Icc.mpr ⟨hlo,hhi⟩,(Nat.le_div_iff_mul_le hP).2 (by simpa [mul_comm] using hhi)⟩
#print axioms actual_multiband_rectangle
end Erdos287
