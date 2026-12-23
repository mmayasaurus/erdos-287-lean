module
public import CutJoint
@[expose] public section
namespace Erdos287

/-- Two distinct feasible prefix masses for the same fixed middle block
    differ on a grid whose denominator is the gcd of both cut capacities. -/
theorem common_grid_difference (u v t : Rat) (G H : Nat)
    (hu : u.den ∣ G) (hv : v.den ∣ G)
    (ht : (u+t).den ∣ H) (ht' : (v+t).den ∣ H) :
    (u-v).den ∣ G.gcd H := by
  have hG := Nat.dvd_trans (Rat.sub_den_dvd_lcm u v)
    (Nat.lcm_dvd hu hv)
  have hH := Nat.dvd_trans (Rat.sub_den_dvd_lcm (u+t) (v+t))
    (Nat.lcm_dvd ht ht')
  have h : (u+t)-(v+t)=u-v := by ring
  rw [h] at hH
  exact Nat.dvd_gcd hG hH

theorem interval_unique_grid_point (u v t lo hi : Rat) (G H : Nat)
    (hu : u.den ∣ G) (hv : v.den ∣ G)
    (ht : (u+t).den ∣ H) (ht' : (v+t).den ∣ H)
    (huI : lo≤u ∧ u≤hi) (hvI : lo≤v ∧ v≤hi)
    (_hG : 0<G) (hH : 0<H)
    (hwidth : ((G.gcd H):Rat)*(hi-lo)<1) :
    u=v := by
  have hg : 0<G.gcd H := Nat.gcd_pos_of_pos_right _ hH
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hpos : 0 < v-u := sub_pos.mpr h
    have hd := common_grid_difference v u t G H hv hu ht' ht
    have hmass := positive_rational_grid_mass _ _ hpos hd hg
    have hh : v-u≤hi-lo := by linarith [huI.1,hvI.2]
    have hgg : (0:Rat)≤(G.gcd H:Rat) := by exact_mod_cast Nat.zero_le _
    have hc := hmass.trans (mul_le_mul_of_nonneg_left hh hgg)
    exact (not_le_of_gt hwidth) hc
  · have hpos : 0 < u-v := sub_pos.mpr h
    have hd := common_grid_difference u v t G H hu hv ht ht'
    have hmass := positive_rational_grid_mass _ _ hpos hd hg
    have hh : u-v≤hi-lo := by linarith [hvI.1,huI.2]
    have hgg : (0:Rat)≤(G.gcd H:Rat) := by exact_mod_cast Nat.zero_le _
    have hc := hmass.trans (mul_le_mul_of_nonneg_left hh hgg)
    exact (not_le_of_gt hwidth) hc

#print axioms common_grid_difference
#print axioms interval_unique_grid_point
end Erdos287
