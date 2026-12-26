import AutomaticSharedGrids
open scoped BigOperators
namespace Erdos287

/-- Every exact shared-grid menu can equivalently be tested by
whether its reciprocal sum lies on the complementary grid.
This characterization permits monotonicity proofs as pools shrink. -/
theorem grid_menu_iff_den_dvd (A R:Finset ℕ) (C D:ℕ)
    (hA:A⊆R) (hC:0<C) (hD:0<D)
    (hR:∀ n∈R,0<n∧n∣C) :
    A∈arbitraryGridMenu R C D ↔ (∑ n∈A,(1:ℚ)/n).den∣D := by
  classical
  let N:=∑ n∈A,C/n
  have hsum:(∑ n∈A,(1:ℚ)/n)=(N:ℚ)/C:=by
    dsimp [N];push_cast;rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have h:=hR n (hA hn)
    have he:((C/n:ℕ):ℚ)*(n:ℚ)=C:=by exact_mod_cast Nat.div_mul_cancel h.2
    have hn0:(n:ℚ)≠0:=by exact_mod_cast h.1.ne'
    have hc0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    field_simp
    linarith
  let G:=Nat.gcd C D
  have hG:0<G:=Nat.gcd_pos_of_pos_left _ hC
  have he:C/G*G=C:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hden:((N:ℚ)/C).den∣C:=by
    have h:=Rat.den_dvd (N:ℤ) (C:ℤ)
    simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h
  constructor
  · intro h
    obtain ⟨k,hk⟩:=(Finset.mem_filter.mp h).2
    change N=C/G*k at hk
    have hq:(N:ℚ)/C=(k:ℚ)/G:=by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      exact_mod_cast (show N*G=k*C by rw [hk];nlinarith [congrArg (fun n:ℕ=>n*k) he])
    rw [hsum,hq]
    have h:=Rat.den_dvd (k:ℤ) (G:ℤ)
    exact (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h : ((k:ℚ)/G).den∣G).trans (Nat.gcd_dvd_right _ _)
  · intro h
    rw [hsum] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA,
      grid_numerator_divisibility N C G hC hG (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd hden h)⟩

theorem auto_row_grid_pos (I R:Finset ℕ) (hI:∀ n∈I,0<n) :
    0<autoRowGrid I R ∧ 0<autoComplementGrid I R := by
  constructor <;> apply Nat.pos_of_ne_zero
  · unfold autoRowGrid
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push Not
    exact fun n hn=>(hI n (Finset.mem_inter.mp hn).1).ne'
  · unfold autoComplementGrid
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push Not
    exact fun n hn=>(hI n (Finset.mem_sdiff.mp hn).1).ne'

/-- If a candidate pool shrinks, a previously excluded site
can never reappear after the same exact grid pruning rule.
No arithmetic assumption on row overlaps is needed. -/
theorem auto_grid_prune_monotone (I J R:Finset ℕ) (hIJ:I⊆J)
    (hJ:∀ n∈J,0<n) :
    autoGridPrune I R⊆autoGridPrune J R := by
  classical
  have hI:∀ n∈I,0<n:=fun n hn=>hJ n (hIJ hn)
  have hC:∀ n∈I∩R,0<n∧n∣autoRowGrid I R:=fun n hn=>⟨hI n (Finset.mem_inter.mp hn).1,Finset.dvd_lcm hn⟩
  have hC':∀ n∈J∩R,0<n∧n∣autoRowGrid J R:=fun n hn=>⟨hJ n (Finset.mem_inter.mp hn).1,Finset.dvd_lcm hn⟩
  have hD:autoComplementGrid I R∣autoComplementGrid J R:=by
    exact Finset.lcm_dvd (fun n hn=>Finset.dvd_lcm (Finset.sdiff_subset_sdiff_left R hIJ hn))
  obtain ⟨hc,hd⟩:=auto_row_grid_pos I R hI
  obtain ⟨hc',hd'⟩:=auto_row_grid_pos J R hJ
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · exact Finset.mem_union_left _ (Finset.sdiff_subset_sdiff_left R hIJ h)
  · obtain ⟨A,hA,hnA⟩:=Finset.mem_biUnion.mp h
    have hsub:A⊆I∩R:=Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hsum: (∑ n∈A,(1:ℚ)/n).den∣autoComplementGrid I R:=(grid_menu_iff_den_dvd A (I∩R) _ _ hsub hc hd hC).mp hA
    have hsub':A⊆J∩R:=hsub.trans (Finset.inter_subset_inter hIJ (Finset.Subset.refl _))
    have hm: A∈arbitraryGridMenu (J∩R) (autoRowGrid J R) (autoComplementGrid J R):=
      (grid_menu_iff_den_dvd A (J∩R) _ _ hsub' hc' hd' hC').mpr (hsum.trans hD)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A,hm,hnA⟩)
#print axioms grid_menu_iff_den_dvd
#print axioms auto_grid_prune_monotone
end Erdos287
