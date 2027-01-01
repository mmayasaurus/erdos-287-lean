import XingParityWallExact
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Truncated endpoints are odd and avoid all forbidden high dyadic
layers. The smooth reserve may be used except on the explicitly
charged neighborhoods. The exact grid target remains an assumption. -/
theorem xing_dyadic_parity_wall (k:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ r:ℕ,∀ z:ℚ,
      let M:=2^(3*h)
      let D:=2^((h+1)/2+3)
      let a:=2^(3*h-1)+1
      let b:=M-1
      let F:Finset ℕ:=(Finset.Icc 1 M).filter fun n=>D∣n
      let Q:=xingOddLCM (2^y)
      let B:=({a,b}:Finset ℕ)∪(F.biUnion fun j=>({j-1,j,j+1}:Finset ℕ))
      let S:=((Finset.Icc (2^(3*h-1)) M).filter fun n=>0<n∧n∣Q)\B
      let A:=xingParityBaseline a b F
      0<r → (∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q →
      (r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      (∑ n∈A,(1:ℚ)/n)+(r:ℚ)/Q=z →
      ∃ T⊆S,gapSafe (A∪T) a b ∧ ∑ n∈A∪T,(1:ℚ)/n=z := by
  filter_upwards [xing_parity_wall_exact k hk,eventually_ge_atTop (8:ℕ)] with h hh h8
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro r z
  dsimp
  let M:=2^(3*h)
  let D:=2^((h+1)/2+3)
  let a:=2^(3*h-1)+1
  let b:=M-1
  let F:Finset ℕ:=(Finset.Icc 1 M).filter fun n=>D∣n
  have hD:2∣D:=by
    dsimp [D]
    exact dvd_pow_self 2 (by omega)
  have hF:∀ n∈F,n%2=0:=fun n hn=>by
    have hh:=dvd_trans hD (Finset.mem_filter.mp hn).2
    omega
  have hL:(2:ℕ)^(3*h-1)≥2:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤3*h-1)
  have hM:M=2*2^(3*h-1):=by
    dsimp [M]
    conv_lhs=>rw [show 3*h=3*h-1+1 by omega,pow_add,pow_one]
    ring
  have hparL:2∣2^(3*h-1):=dvd_pow_self 2 (by omega)
  have ha:a%2=1:=by dsimp [a];omega
  have hb:b%2=1:=by dsimp [b];omega
  have hab:a≤b:=by dsimp [a,b];omega
  have hna:a∉F:=fun hn=>by have :=hF a hn;omega
  have hnb:b∉F:=fun hn=>by have :=hF b hn;omega
  exact hs F a b r z hab hna hnb hF (xing_sparse_dyadic_omissions h h8)

#print axioms xing_dyadic_parity_wall
end Erdos287
