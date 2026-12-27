import ComplementaryRankAffine
open scoped BigOperators
namespace Erdos287
/-- Complementary rank congruences extend to any retained block
of indices, not only a single rank. -/
theorem complement_block_lattice {I:Type*} [Fintype I] [DecidableEq I]
    (A:Finset I) (x r:I→ℕ) (w:ℕ→ℤ) (G H:ℤ)
    (hm:∑ j,w (x j)=H)
    (hstep:∀ j∉A,G∣w (x j)-w (r j)):
    G∣H-(∑ j∈A,w (x j))-(∑ j∈Finset.univ\A,w (r j)) := by
  have hsub:A⊆(Finset.univ:Finset I):=Finset.subset_univ _
  have hpart:=Finset.sum_sdiff (f:=fun j=>w (x j)) hsub
  rw [hm] at hpart
  have hh:G∣∑ j∈Finset.univ\A,(w (x j)-w (r j)):=
    Finset.dvd_sum (fun j hj=>hstep j (Finset.mem_sdiff.mp hj).2)
  rw [Finset.sum_sub_distrib] at hh
  have he:H-(∑ j∈A,w (x j))=∑ j∈Finset.univ\A,w (x j):=by linarith
  rw [he]
  exact hh

/-- A two-rank filter can rule out pairs whose individual choices
survive all unary projections. It retains the exact rank-separation
condition as a second independent necessary test. -/
theorem complementary_pair_sound {h:ℕ}
    (X:Fin h→Finset ℕ) (x r:Fin h→ℕ) (w:ℕ→ℤ) (i j:Fin h)
    (hij:i<j) (G H:ℤ) (hx:∀ k,x k∈X k)
    (hm:∑ k,w (x k)=H) (hg:x i+2≤x j)
    (hstep:∀ k,k≠i→k≠j→∀ d∈X k,G∣w d-w (r k)):
    (x i,x j)∈((X i)×ˢ(X j)).filter (fun z=>z.1+2≤z.2 ∧
      G∣H-w z.1-w z.2-∑ k∈Finset.univ\{i,j},w (r k)) := by
  have hi:i≠j:=ne_of_lt hij
  have h:=complement_block_lattice ({i,j}:Finset (Fin h)) x r w G H hm
    (fun k hk=>hstep k (by intro he;apply hk; simp [he]) (by intro he;apply hk;simp [he]) (x k) (hx k))
  rw [Finset.sum_insert (by simp [hi]),Finset.sum_singleton] at h
  have he:H-w (x i)-w (x j)=H-(w (x i)+w (x j)):=by ring
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx i,hx j⟩,hg,by rw [he];exact h⟩
#print axioms complement_block_lattice
#print axioms complementary_pair_sound
end Erdos287

