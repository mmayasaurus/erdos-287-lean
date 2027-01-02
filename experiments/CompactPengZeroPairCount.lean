import CompactPengActualPairError
import Mathlib.Data.Int.CardIntervalMod
namespace Erdos287.CompactPole
noncomputable section
open Finset
local instance (p:Prop):Decidable p:=Classical.propDecidable p
set_option maxHeartbeats 1000000

/-- An interval contains its expected number of points of any residue
class to within one, uniformly in the modulus and residue. -/
theorem compact_residue_count_error (L R q b:ℕ) (hLR:L≤R) (hq:0<q):
    |((({r ∈ Ioc L R | r ≡ b [MOD q]}:Finset ℕ).card:ℕ):ℝ)-((R:ℝ)-L)/q|≤1:=by
  let x:ℚ:=((L:ℚ)-b)/q
  let y:ℚ:=((R:ℚ)-b)/q
  have hxy:x≤y:=by
    dsimp [x,y];gcongr
  have hf:⌊x⌋≤⌊y⌋:=Int.floor_mono hxy
  have he:((({r ∈ Ioc L R | r ≡ b [MOD q]}:Finset ℕ).card:ℕ):ℤ)=⌊y⌋-⌊x⌋:=by
    rw [Nat.Ioc_filter_modEq_card L R hq b]
    change max (⌊y⌋-⌊x⌋) 0=_
    exact max_eq_left (sub_nonneg.mpr hf)
  have h1:=Int.floor_le x
  have h2:=Int.lt_floor_add_one x
  have h3:=Int.floor_le y
  have h4:=Int.lt_floor_add_one y
  have hcard:|((({r ∈ Ioc L R | r ≡ b [MOD q]}:Finset ℕ).card:ℕ):ℚ)-(y-x)|≤1:=by
    rw [←Int.cast_natCast,he,Int.cast_sub,abs_le]
    constructor <;> linarith
  have hcast:|((({r ∈ Ioc L R | r ≡ b [MOD q]}:Finset ℕ).card:ℕ):ℝ)-((y:ℝ)-(x:ℝ))|≤1:=by exact_mod_cast hcard
  convert hcast using 2
  push_cast [x,y]
  ring

def compactZeroPairCount {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (d f:Fin k→ℕ):ℝ:=
  ∑ r∈Ioc L R,if W∣r ∧ (∀ j,Nat.lcm (d j) (f j)∣a j*r+1) then 1 else 0

def compactZeroDensity {k:ℕ} (W:ℕ) (d f:Fin k→ℕ):ℝ:=
  if compactTupleAllowed W (d,f) then 1/((W:ℝ)*∏ j,(Nat.lcm (d j) (f j):ℝ)) else 0

/-- The actual zero-prime progression error requires no analytic
prime-distribution estimate, even with varying numbers of forms. -/
theorem compact_zero_pair_error {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (d f:Fin k→ℕ)
    (hW:0<W) (hA:compactSlopeConditions a W)
    (hd:∀ j,Squarefree (d j)) (hf:∀ j,Squarefree (f j)) (hLR:L≤R):
    |compactZeroPairCount a W L R d f-((R:ℝ)-L)*compactZeroDensity W d f|≤1:=by
  by_cases h:compactTupleAllowed W (d,f)
  · obtain ⟨b,hb⟩:=compact_compatible_pair_residue a W hW hA (d,f) h
    let q:=W*∏ j,Nat.lcm (d j) (f j)
    have hq:0<q:=Nat.mul_pos hW (Finset.prod_pos (fun j _=>Nat.lcm_pos (Nat.pos_of_ne_zero (hd j).ne_zero) (Nat.pos_of_ne_zero (hf j).ne_zero)))
    have he:compactZeroPairCount a W L R d f=((({r ∈ Ioc L R | r ≡ b [MOD q]}:Finset ℕ).card:ℕ):ℝ):=by
      unfold compactZeroPairCount
      simp_rw [hb]
      simp [q,Finset.sum_boole]
    rw [he,compactZeroDensity,if_pos h]
    convert compact_residue_count_error L R q b hLR hq using 2
    push_cast [q]
    ring
  · have he:compactZeroPairCount a W L R d f=0:=by
      unfold compactZeroPairCount
      apply Finset.sum_eq_zero
      intro r hr
      split_ifs with ht
      · exfalso
        apply h
        refine ⟨fun j=>⟨hd j,hf j⟩,fun j=>?_,?_⟩
        · have hc:=compact_affine_root_coprime_W ht.1 (ht.2 j)
          exact ⟨(hc.of_dvd_right (Nat.dvd_lcm_left _ _)).symm,(hc.of_dvd_right (Nat.dvd_lcm_right _ _)).symm⟩
        · exact compact_affine_roots_disjoint a (fun j=>Nat.lcm (d j) (f j)) W r hA ht.1 ht.2
      · rfl
    rw [he,compactZeroDensity,if_neg h,mul_zero,sub_zero,abs_zero]
    norm_num
#print axioms compact_residue_count_error
#print axioms compact_zero_pair_error
end
end Erdos287.CompactPole
