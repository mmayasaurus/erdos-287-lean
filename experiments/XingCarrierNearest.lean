import XingCarrierPin
namespace Erdos287
set_option maxHeartbeats 500000

/-- Signed nearest-multiple distance, with a canonical quotient witness. -/
def xingDist (h n:ℤ):ℤ := min (h%n) (n-h%n)
def xingNearest (h n:ℤ):ℤ := if 2*(h%n)≤n then h/n else h/n+1

theorem xing_nearest_dist (h n:ℤ) (hn:0<n):
    |h-n*xingNearest h n|=xingDist h n := by
  have he:=Int.emod_add_mul_ediv h n
  have hr:=Int.emod_nonneg h (ne_of_gt hn)
  have hl:=Int.emod_lt_of_pos h hn
  unfold xingNearest xingDist
  split_ifs with hc
  · rw [show h-n*(h/n)=h%n by omega,abs_of_nonneg hr,min_eq_left (by omega)]
  · rw [show h-n*(h/n+1)=h%n-n by rw [mul_add,mul_one]; omega,
      abs_of_nonpos (by omega),min_eq_right (by omega)]
    omega

theorem xing_nearest_half (h n:ℤ) (hn:0<n):
    2*|h-n*xingNearest h n|≤n := by
  rw [xing_nearest_dist h n hn]
  unfold xingDist
  by_cases hc:2*(h%n)≤n
  · rw [min_eq_left (by omega)]; omega
  · rw [min_eq_right (by omega)]; omega

theorem xing_missing_distance (h m d q:ℤ) (hm:0<m) (hd:0<d)
    (hq:q∣m*d) (hmiss:¬q∣m*xingNearest h m):
    m≤2*xingDist h (m*d) := by
  have hmd:0<m*d:=mul_pos hm hd
  have H:=missing_power_error m d h (xingNearest h m) (xingNearest h (m*d)) q
    hm (xing_nearest_half h m hm) hq hmiss
  rw [xing_nearest_dist h (m*d) hmd] at H
  exact H

#print axioms xing_nearest_dist
#print axioms xing_missing_distance
end Erdos287
