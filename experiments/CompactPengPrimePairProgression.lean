-- Affine prime progression image adapted from Peng SinglePrimeMoment/AffineImage.lean.
import CompactPengCompatiblePairCRT
namespace Erdos287.CompactPole
noncomputable section
open Finset MeasureTheory
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_affine_modEq_iff (a Q n r:ℕ) (ha:0<a):
    a*n+1≡a*r+1 [MOD a*Q]↔n≡r [MOD Q]:=
  ⟨fun h=>Nat.ModEq.mul_left_cancel' ha.ne' (h.add_right_cancel' 1),
    fun h=>(h.mul_left' a).add_right 1⟩

theorem compact_affine_progression_image (a Q r L R:ℕ) (ha:0<a):
    ((Ioc L R).filter fun n=>n≡r [MOD Q]).image (fun n=>a*n+1)=
      (Ioc (a*L+1) (a*R+1)).filter fun p=>p≡a*r+1 [MOD a*Q]:=by
  classical
  ext p
  simp only [mem_image,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨n,⟨⟨hnL,hnR⟩,hn⟩,rfl⟩
    exact ⟨⟨by nlinarith,by nlinarith⟩,(compact_affine_modEq_iff a Q n r ha).mpr hn⟩
  · rintro ⟨⟨hpL,hpR⟩,hp⟩
    have hp1:1≤p:=by omega
    have hpa:p≡1 [MOD a]:=by
      have ht:=hp.of_dvd (dvd_mul_right a Q)
      exact ht.trans ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a r)).add_right 1)
    have hdiv:a∣p-1:=Nat.modEq_zero_iff_dvd.mp (hpa.sub_right hp1 le_rfl)
    let n:=(p-1)/a
    have hn:a*n+1=p:=by rw [Nat.mul_div_cancel' hdiv,Nat.sub_add_cancel hp1]
    refine ⟨n,⟨⟨?_,?_⟩,?_⟩,hn⟩
    · nlinarith
    · nlinarith
    · exact (compact_affine_modEq_iff a Q n r ha).mp (hn ▸ hp)

theorem compact_affine_progression_prime_sum (a Q r L R:ℕ) (ha:0<a):
    ∑ n∈(Ioc L R).filter (fun n=>n≡r [MOD Q]),(if (a*n+1).Prime then Real.log (a*n+1) else 0)=
    ∑ p∈(Ioc (a*L+1) (a*R+1)).filter (fun p=>p≡a*r+1 [MOD a*Q]),(if p.Prime then Real.log p else 0):=by
  classical
  rw [←compact_affine_progression_image a Q r L R ha,sum_image]
  · push_cast; rfl
  · intro n _ m _ hnm; nlinarith

theorem compact_prime_pair_progression {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (i:Fin k)
    (d f:Fin k→ℕ) (r:ℕ) (ha:0<a i)
    (hr:∀ n:ℕ,(W∣n∧∀ j,Nat.lcm (d j) (f j)∣a j*n+1)↔
      n≡r [MOD (W*∏ j,Nat.lcm (d j) (f j))]):
    compactPrimePairCount a W L R i d f=
      ∑ p∈Ioc (a i*L+1) (a i*R+1),if p≡a i*r+1 [MOD (a i*(W*∏ j,Nat.lcm (d j) (f j)))]∧p.Prime then Real.log p else 0:=by
  have ht:=compact_affine_progression_prime_sum (a i) (W*∏ j,Nat.lcm (d j) (f j)) r L R ha
  simp only [Finset.sum_filter] at ht
  calc
    _ = ∑ n∈Ioc L R, if n≡r [MOD (W*∏ j,Nat.lcm (d j) (f j))] then
      if (a i*n+1).Prime then Real.log (a i*n+1) else 0 else 0:=by
      unfold compactPrimePairCount
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hh:W∣n∧∀ j,Nat.lcm (d j) (f j)∣a j*n+1
      · have h:= (hr n).mp hh
        simp [h,hh.1,hh.2]
      · have h:¬n≡r [MOD (W*∏ j,Nat.lcm (d j) (f j))]:=fun h=>hh ((hr n).mpr h)
        have h':¬(W∣n∧(∀ j,Nat.lcm (d j) (f j)∣a j*n+1)∧(a i*n+1).Prime):=by tauto
        simp [h,h']
    _ = _:=by
      rw [ht]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp_all

#print axioms compact_affine_progression_image
#print axioms compact_prime_pair_progression
end
end Erdos287.CompactPole
