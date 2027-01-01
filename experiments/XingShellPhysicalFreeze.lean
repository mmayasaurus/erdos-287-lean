import XingCofactorShellIntFixtures
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- The lower shell boundary need only hold at actual row sites,
not uniformly at every denominator in the interval. -/
theorem xing_shell_3_11_physical_freeze (A B U:Finset ℕ) (M K p e a:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧a≤n∧n≤M) (hK:¬p^e∣K)
    (hM:M<12*p^e) (hlog:77<Real.log (p:ℝ))
    (hL:2*p^e<a)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K):
    ∀ n∈U,p^e∣n→(n∈A↔n∈B) :=by
  let R:=U.filter (fun n=>p^e∣n)
  have hheight:M/p^e≤11:=by
    have hh:M/p^e<12:=(Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by simpa [Nat.mul_comm] using hM)
    omega
  have hmass:=xing_equal_mass_log_row A B U M K p e 11 hp he hA hB
    (fun n hn=>⟨(hU n hn).1,(hU n hn).2.2⟩) hK hheight (by decide) (by norm_num;exact hlog) hgrid
  have cond (S:Finset ℕ) (hs:S⊆U):∀ n∈S∩R,0<n∧n≤M∧p^e∣n:=by
    intro n hn
    have hh:=hU n (hs (Finset.mem_inter.mp hn).1)
    exact ⟨hh.1,hh.2.2,(Finset.mem_filter.mp (Finset.mem_inter.mp hn).2).2⟩
  have hhL:∀ n∈(A∩R)∪(B∩R),3*p^e≤n:=by
    intro n hn
    have hnR:n∈R:=by rcases Finset.mem_union.mp hn with hn|hn <;> exact (Finset.mem_inter.mp hn).2
    obtain ⟨hnU,hnD⟩:=Finset.mem_filter.mp hnR
    have ha: a≤n:=(hU n hnU).2.1
    obtain ⟨k,hk⟩:=hnD
    have hk3:3≤k:=by
      by_contra! hlt
      have hle:=Nat.mul_le_mul_left (p^e) (show k≤2 by omega)
      rw [←hk,Nat.mul_comm] at hle
      omega
    have hle:=Nat.mul_le_mul_left (p^e) hk3
    rw [←hk,Nat.mul_comm] at hle
    exact hle
  have heta:A∩R=B∩R:=xing_interval_cofactor_row_unique _ _ _ M 3 11 (pow_pos hp.pos _) hM
    hhL xing_cofactor_3_11_inj (cond A hA) (cond B hB) hmass
  intro n hn hdiv
  have hh:=congrArg (fun S:Finset ℕ=>n∈S) heta
  simpa [R,hn,hdiv] using hh

#print axioms xing_shell_3_11_physical_freeze
end
end Erdos287
