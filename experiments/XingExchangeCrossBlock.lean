import XingShortExchangeRigidity
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- A large factor frozen inside a single modification block can
only be moved if another block carries the same prime power. This
is the exact cross-block coupling required for grid preservation. -/
theorem xing_exchange_cross_block (S T:Finset ℕ) (pos:ℕ→Bool) (a L K p e n:ℕ)
    (hp:p.Prime) (he:0<e) (hq:L<p^e) (hK:¬p^e∣K)
    (hT:T⊆S) (hn:n∈T) (hd:p^e∣n) (hS:∀ m∈S,0<m)
    (hspan:∀ m∈T,a≤m∧m≤a+L)
    (hgrid:(xingSignedGridMass S pos).den∣K):
    ∃ m∈S\T,p^e∣m := by
  by_contra! halt
  have hu:∀ m∈S,m≠n→¬p^e∣m:=by
    intro m hm hne hdm
    by_cases hmt:m∈T
    · have hspan':m≤n+L∧n≤m+L:=by
        have h1:=hspan m hmt
        have h2:=hspan n hn
        omega
      exact hne (xing_short_divisor_unique (p^e) m n L hq hspan' hdm hd)
    · exact halt m (Finset.mem_sdiff.mpr ⟨hm,hmt⟩) hdm
  exact hK ((xing_signed_unique_power_survives S pos n p e hp he (hT hn) hS hd hu).trans hgrid)

/-- If every other block lacks all of the large factors in this
block, the same frozen-site obstruction holds globally. -/
theorem xing_exchange_isolated_block_freeze (S T F:Finset ℕ)
    (pos:ℕ→Bool) (a L K Y:ℕ)
    (hT:T⊆S) (hS:∀ m∈S,0<m)
    (hspan:∀ m∈T,a≤m∧m≤a+L)
    (hKY:∀ p:ℕ,p.Prime→Y<p→¬p∣K)
    (hFactor:∀ n∈F,∃ p:ℕ,p.Prime∧L<p∧Y<p∧p∣n∧∀ m∈S\T,¬p∣m)
    (hgrid:(xingSignedGridMass S pos).den∣K):
    Disjoint T F := by
  apply Finset.disjoint_left.mpr
  intro n hn hf
  obtain ⟨p,hp,hL,hY,hd,hout⟩:=hFactor n hf
  obtain ⟨m,hm,hpm⟩:=xing_exchange_cross_block S T pos a L K p 1 n hp (by decide)
    (by simpa using hL) (by simpa using hKY p hp hY) hT hn (by simpa using hd) hS hspan hgrid
  exact hout m hm (by simpa using hpm)

#print axioms xing_exchange_cross_block
#print axioms xing_exchange_isolated_block_freeze
end
end Erdos287
