import XingNarrowPairRigidity
namespace Erdos287
/-- A singleton cannot equal a pair within a factor less than two.
This removes the mixed-cardinality possibility in narrow rows. -/
theorem xing_narrow_single_pair (L W a b c:ℕ)
    (hL:0<L) (hW:W<L)
    (ha:L≤a∧a≤L+W) (hb:L≤b∧b≤L+W) (hc:L≤c∧c≤L+W):
    (1:ℚ)/a<(1:ℚ)/b+(1:ℚ)/c := by
  have hLq:(0:ℚ)<L:=by exact_mod_cast hL
  have hUq:(0:ℚ)<(L:ℚ)+W:=by positivity
  have hA:(0:ℚ)<a:=by exact_mod_cast (show 0<a by omega)
  have hB:(0:ℚ)<b:=by exact_mod_cast (show 0<b by omega)
  have hC:(0:ℚ)<c:=by exact_mod_cast (show 0<c by omega)
  have h1:(1:ℚ)/a≤1/L:=one_div_le_one_div_of_le hLq (by exact_mod_cast ha.1)
  have h2:(1:ℚ)/(L+W)≤1/b:=one_div_le_one_div_of_le hB (by exact_mod_cast hb.2)
  have h3:(1:ℚ)/(L+W)≤1/c:=one_div_le_one_div_of_le hC (by exact_mod_cast hc.2)
  have h4:(1:ℚ)/L<2/(L+W):=(div_lt_div_iff₀ hLq hUq).mpr (by
    have hh:(W:ℚ)<L:=by exact_mod_cast hW
    linarith)
  rw [show (2:ℚ)/(L+W)=1/(L+W)+1/(L+W) by ring] at h4
  linarith
#print axioms xing_narrow_single_pair
end Erdos287
