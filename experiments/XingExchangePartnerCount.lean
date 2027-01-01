import XingExchangeCrossBlock
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- If the grid misses large prime powers whose pairwise products
exceed M, each changed carrier in a short block consumes a distinct
changed carrier outside that block. -/
theorem xing_exchange_partner_count (S T F:Finset ℕ) (pos:ℕ→Bool)
    (a L K M:ℕ) (p e:ℕ→ℕ)
    (hT:T⊆S) (hF:F⊆T) (hS:∀ n∈S,0<n∧n≤M)
    (hspan:∀ n∈T,a≤n∧n≤a+L)
    (hP:∀ n∈F,(p n).Prime∧0<e n∧L<(p n)^(e n)∧¬(p n)^(e n)∣K∧(p n)^(e n)∣n)
    (hsep:∀ n∈F,∀ m∈F,n≠m→p n≠p m∧M<(p n)^(e n)*(p m)^(e m))
    (hgrid:(xingSignedGridMass S pos).den∣K):
    F.card≤(S\T).card := by
  have hex:∀ n∈F,∃ m∈S\T,(p n)^(e n)∣m:=by
    intro n hn
    obtain ⟨hp,he,hL,hK,hd⟩:=hP n hn
    exact xing_exchange_cross_block S T pos a L K (p n) (e n) n hp he hL hK hT (hF hn) hd
      (fun m hm=>(hS m hm).1) hspan hgrid
  let f:ℕ→ℕ:=fun n=>if h:n∈F then Classical.choose (hex n h) else 0
  have hf:∀ n∈F,f n∈S\T∧(p n)^(e n)∣f n:=by
    intro n hn
    simp only [f,dif_pos hn]
    exact Classical.choose_spec (hex n hn)
  apply Finset.card_le_card_of_injOn f (fun n hn=>(hf n hn).1)
  intro n hn m hm he
  by_contra hne
  obtain ⟨hneq,hprod⟩:=hsep n hn m hm hne
  have hp: (p n).Prime:=(hP n hn).1
  have hq: (p m).Prime:=(hP m hm).1
  have hcop:((p n)^(e n)).Coprime ((p m)^(e m)):=
    ((hp.coprime_iff_not_dvd.mpr (fun h=>hneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).pow_left _).pow_right _
  have hd:=hcop.mul_dvd_of_dvd_of_dvd (hf n hn).2 (he.symm ▸ (hf m hm).2)
  have hpos:=hS (f n) (Finset.mem_sdiff.mp (hf n hn).1).1
  exact (not_le_of_gt hprod) ((Nat.le_of_dvd hpos.1 hd).trans hpos.2)

#print axioms xing_exchange_partner_count
end
end Erdos287
