import SharedGridRowPrune
open scoped BigOperators
namespace Erdos287

/-- Any row, even if its denominator grid and complement share
prime factors, is subject to the exact shared numerator modulus. -/
theorem arbitrary_row_shared_modulus (S I R:Finset ℕ) (C D:ℕ)
    (hS:S⊆I) (hR:R⊆I) (hC:0<C) (hD:0<D)
    (hI:∀ n∈I,0<n ∧ (if n∈R then n∣C else n∣D))
    (hs:∑ n∈S,(1:ℚ)/n=1) :
    C/Nat.gcd C D∣∑ n∈S∩R,C/n := by
  classical
  let A:=S∩R
  let T:=S\R
  let N:=∑ n∈A,C/n
  let y:=∑ n∈T,(1:ℚ)/n
  have hA:∀ n∈A,0<n ∧ n∣C:=by
    intro n hn
    obtain ⟨hnS,hnR⟩:=Finset.mem_inter.mp hn
    have h:=hI n (hS hnS)
    exact ⟨h.1,by simpa [hnR] using h.2⟩
  have hT:∀ n∈T,0<n ∧ n∣D:=by
    intro n hn
    obtain ⟨hnS,hnR⟩:=Finset.mem_sdiff.mp hn
    have h:=hI n (hS hnS)
    exact ⟨h.1,by simpa [hnR] using h.2⟩
  have hrow:(∑ n∈A,(1:ℚ)/n)=(N:ℚ)/C:=by
    dsimp [N];push_cast;rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have he:((C/n:ℕ):ℚ)*(n:ℚ)=C:=by exact_mod_cast Nat.div_mul_cancel (hA n hn).2
    have hn0:(n:ℚ)≠0:=by exact_mod_cast (hA n hn).1.ne'
    have hc0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    field_simp
    linarith
  have hy:y.den∣D:=by
    apply sum_den_dvd_common
    intro n hn
    have h:=Rat.den_dvd (1:ℤ) (n:ℤ)
    exact (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h : ((1:ℚ)/n).den∣n).trans (hT n hn).2
  have hde:((N:ℚ)/C).den∣C:=by
    have h:=Rat.den_dvd (N:ℤ) (C:ℤ)
    simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h
  have hsplit:(N:ℚ)/C+y=1:=by
    rw [←hrow]
    have h:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (Finset.inter_subset_left (s₁:=S) (s₂:=R))
    have he:S\(S∩R)=T:=by ext n; simp [T]
    rw [he,hs] at h
    dsimp [A,y]
    linarith
  have hgrid:((N:ℚ)/C).den∣Nat.gcd C D:=by
    simpa using row_shared_grid _ y 1 C D 1 hsplit hde hy (by decide)
  exact grid_numerator_divisibility N C (Nat.gcd C D) hC (Nat.gcd_pos_of_pos_left _ hC)
    (Nat.gcd_dvd_left _ _) hgrid

def arbitraryGridMenu (R:Finset ℕ) (C D:ℕ):Finset (Finset ℕ) :=
  R.powerset.filter (fun A=>C/Nat.gcd C D∣∑ n∈A,C/n)
def arbitraryGridPrune (I R:Finset ℕ) (C D:ℕ):Finset ℕ :=
  (I\R)∪(arbitraryGridMenu (I∩R) C D).biUnion id

theorem arbitrary_grid_prune_safe (S I R:Finset ℕ) (C D:ℕ)
    (hS:S⊆I) (hC:0<C) (hD:0<D)
    (hI:∀ n∈I,0<n ∧ (if n∈R then n∣C else n∣D))
    (hs:∑ n∈S,(1:ℚ)/n=1) :
    S⊆arbitraryGridPrune I R C D := by
  classical
  have hR:I∩R⊆I:=Finset.inter_subset_left
  have hh:∀ n∈I,0<n ∧ (if n∈I∩R then n∣C else n∣D):=by
    intro n hn;simpa [hn] using hI n hn
  have h:=arbitrary_row_shared_modulus S I (I∩R) C D hS hR hC hD hh hs
  have he:S∩(I∩R)=S∩R:=by
    ext n;simp only [Finset.mem_inter];constructor
    · tauto
    · intro hn;exact ⟨hn.1,hS hn.1,hn.2⟩
  rw [he] at h
  have hmenu:S∩R∈arbitraryGridMenu (I∩R) C D:=Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.inter_subset_inter hS (Finset.Subset.refl _)),h⟩
  intro n hn
  by_cases hnR:n∈R
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S∩R,hmenu,Finset.mem_inter.mpr ⟨hn,hnR⟩⟩)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS hn,hnR⟩)

#print axioms arbitrary_row_shared_modulus
#print axioms arbitrary_grid_prune_safe
end Erdos287
