import TwoSiteBinaryCarry
open scoped BigOperators
namespace Erdos287

/-- Transfer targeted quotient checks to the two-site support of a
full fractional reciprocal vector. -/
theorem two_site_actual_carry (n d e D:ℕ) (W:ℕ→ℕ) (hd:d<n) (he:e<n)
    (hne:d≠e) (hu:0<W d) (hv:0<W e) (hW:W d≠W e):
    ∃ K:Finset ℕ,K.card≤4 ∧ ∀ x:ℕ→ℚ,
      (∀ j<n,j≠d→j≠e→carryInteger (x j))→
      (∑ j∈Finset.range n,(W j:ℚ)*x j=D)→
      (∀ k∈K,∃ z:ℤ,
        ∑ j∈Finset.range n,((W j%2^k:ℕ):ℚ)*x j =
          (D%2^k:ℕ)+((2^k:ℕ):ℚ)*(z:ℚ))→
      carryInteger (x d) ∧ carryInteger (x e):=by
  classical
  obtain ⟨K,hK,h⟩:=two_site_four_adaptive_dyadic (W d) (W e) hu hv hW
  refine ⟨K,hK,?_⟩
  intro x hI hmass hc
  apply h
  intro k hk
  let T:Finset ℕ:={d,e}
  have hT:T⊆Finset.range n:=by
    intro j hj
    have hj':j=d∨j=e:=by simpa [T] using hj
    rcases hj' with rfl|rfl <;> apply Finset.mem_range.mpr <;> assumption
  have hrow:=fractional_carry_implies_quotient n D (2^k) W x (by positivity) hmass (hc k hk)
  have ht:=restrict_integer_form (Finset.range n) T (fun j=>W j/2^k) x hT
    (fun j hj hnot=>hI j (Finset.mem_range.mp hj)
      (fun hh=>hnot (by simp [T,hh])) (fun hh=>hnot (by simp [T,hh]))) hrow
  simpa [T,Finset.sum_insert (show d∉({e}:Finset ℕ) by simpa using hne)] using ht

/-- A useful special case requiring only a coprime pair of
coefficient differences when the two fractional choices have
integer total count. -/
theorem two_site_count_diff_coprime (x y:ℚ) (u v a b:ℕ)
    (hxy:carryInteger (x+y))
    (h1:carryInteger ((u:ℚ)*x+v*y))
    (h2:carryInteger ((a:ℚ)*x+b*y))
    (hu:v≤u) (ha:b≤a)
    (hc:Nat.Coprime (u-v) (a-b))
    (hx:0≤x∧x≤1) (hy:0≤y∧y≤1):
    (x=0∨x=1) ∧ (y=0∨y=1):=by
  obtain ⟨c,hc'⟩:=hxy
  obtain ⟨r,hr⟩:=h1
  obtain ⟨s,hs⟩:=h2
  have h1':(0:ℚ)+((u-v:ℕ):ℚ)*x=(r-(v:ℤ)*c:ℤ):=by
    push_cast [Nat.cast_sub hu]
    nlinarith only [hc',hr]
  have h2':(0:ℚ)+((a-b:ℕ):ℚ)*x=(s-(b:ℤ)*c:ℤ):=by
    push_cast [Nat.cast_sub ha]
    nlinarith only [hc',hs]
  have h3:=(single_site_coprime_tests x (u-v) (a-b) 0 0 (r-(v:ℤ)*c) (s-(b:ℤ)*c) h1' h2' hc hx)
  refine ⟨h3,?_⟩
  have hY:∃ z:ℤ,y=z:=by
    rcases h3 with hh|hh
    · exact ⟨c,by rw [hh,zero_add] at hc';exact hc'⟩
    · exact ⟨c-1,by push_cast;rw [hh] at hc';linarith⟩
  obtain ⟨z,hz⟩:=hY
  rw [hz] at hy
  have h0:0≤z:=by exact_mod_cast hy.1
  have h1:z≤1:=by exact_mod_cast hy.2
  rcases (show z=0∨z=1 by omega) with hh|hh <;> simp [hz,hh]

#print axioms two_site_actual_carry
#print axioms two_site_count_diff_coprime
end Erdos287
