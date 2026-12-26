import OffsetBinaryRepair
open scoped BigOperators
namespace Erdos287

/-- For a weight system with a unique odd weight, remove it.
The next binary digit is determined solely by the count of weights
of exact valuation one, including the case of an empty layer. -/
theorem protected_two_low_digits_repair (E:Finset ℕ) (w:ℕ→ℤ) (x:ℕ)
    (hx:x∈E) (H P:Finset ℕ) (hxp:x∉P) (hpro:H.card%2=0 ∨ Disjoint H P) (hH:H⊆E.erase x)
    (hw:∀ n∈H,w n%4=2)
    (hz:∀ n∈(E.erase x)\H,4∣w n) :
    ∃ R⊆E, R.card≤2 ∧ Disjoint R P ∧ x∈R ∧ (∀ n∈R,n=x ∨ n∈H) ∧
      4∣∑ n∈E\R,w n := by
  classical
  let F:=E.erase x
  have hF:E\{x}=F:=by ext n;simp [F,and_comm]
  have hsum:(∑ n∈F,w n)%4 = (2*(H.card:ℤ))%4 := by
    have he:∑ n∈F\H,w n + ∑ n∈H,w n = ∑ n∈F,w n:=Finset.sum_sdiff hH
    have hd:4∣∑ n∈F\H,w n:=Finset.dvd_sum (fun n hn=>hz n hn)
    have hmod: (∑ n∈H,w n)%4=(2*(H.card:ℤ))%4:=by
      have hm:(∑ n∈H,w n) ≡ (∑ _n∈H,(2:ℤ)) [ZMOD 4] :=
        Int.ModEq.sum (fun n hn=>hw n hn)
      simpa [mul_comm,Int.ModEq] using hm
    rw [←he,Int.add_emod,Int.emod_eq_zero_of_dvd hd,zero_add,Int.emod_emod,hmod]
  by_cases h:4∣∑ n∈F,w n
  · exact ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp,Finset.disjoint_left.mpr (by simpa using hxp),by simp,by simp,by simpa [hF] using h⟩
  · have hne:H.Nonempty:=by
      by_contra! hh
      have hem:H=∅:=hh
      rw [hem] at hsum
      simp at hsum
      exact h hsum
    have hdis:Disjoint H P:=by
      rcases hpro with hh|hh
      · have he:(H.card:ℤ)%2=0:=by exact_mod_cast hh
        apply False.elim
        apply h
        apply Int.dvd_iff_emod_eq_zero.mpr
        omega
      · exact hh
    obtain ⟨y,hy⟩:=hne
    have hyF:y∈F:=hH hy
    have hyx:y≠x:=(Finset.mem_erase.mp hyF).1
    refine ⟨{x,y},?_,by simp [hyx,Ne.symm hyx],?_,by simp,?_,?_⟩
    · intro n hn
      simp at hn
      rcases hn with rfl|rfl
      · exact hx
      · exact (Finset.mem_erase.mp hyF).2
    · apply Finset.disjoint_left.mpr
      intro n hn hnp
      simp at hn
      rcases hn with rfl|rfl
      · exact hxp hnp
      · exact Finset.disjoint_left.mp hdis hy hnp
    · intro n hn
      simp at hn
      rcases hn with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr hy
    · have he:E\{x,y}=F.erase y:=by ext n;simp [F];tauto
      rw [he]
      have hm:=Finset.sum_erase_add F w hyF
      have hr:(∑ n∈F,w n)%4=2:=by
        have hn:=fun h0:(∑ n∈F,w n)%4=0=>h (Int.dvd_iff_emod_eq_zero.mpr h0)
        omega
      apply Int.dvd_iff_emod_eq_zero.mpr
      have hyw:=hw y hy
      omega
#print axioms protected_two_low_digits_repair
end Erdos287
