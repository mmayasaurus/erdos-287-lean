import RoughDyadicPartner
import ProperPowerRelativeBudget
open scoped BigOperators
namespace Erdos287
/-- It suffices to count roots modulo the dyadic factor, not the
full composite slope. Injectivity still follows from the full slope. -/
theorem dyadic_factor_power_contact_budget (e t N m j:ℕ)
    [NeZero (2^e)] (ht:0<t) (hm:m.Coprime (2^e*t))
    (hj:0<j) (σ:ℤ) (hσ:σ=1∨σ= -1)
    (S:Finset ℕ) (f:ℕ→ℕ)
    (hf:∀ s∈S, f s≤N ∧ ((2^e*t:ℕ):ℤ)*s+σ=m*(f s:ℤ)^j) :
    S.card≤(N/2^e+1)*(2*j) := by
  have hd:0<(2^e:ℕ):=by positivity
  have hmD:m.Coprime (2^e):=hm.coprime_dvd_right (dvd_mul_right _ _)
  let u:(ZMod (2^e))ˣ:=ZMod.unitOfCoprime m hmD
  let v:(ZMod (2^e))ˣ:=if σ=1 then 1 else -1
  let a:(ZMod (2^e))ˣ:=u⁻¹*v
  have hv:(v:ZMod (2^e))=(σ:ZMod (2^e)):=by rcases hσ with rfl|rfl <;> simp [v]
  have ha:(m:ZMod (2^e))*(a:ZMod (2^e))=(σ:ZMod (2^e)):=by
    rw [←hv,←ZMod.coe_unitOfCoprime m hmD]
    change (u:ZMod (2^e))*((u⁻¹*v:(ZMod (2^e))ˣ):ZMod (2^e))=(v:ZMod (2^e))
    rw [←Units.val_mul,mul_inv_cancel_left]
  apply multiplier_root_witness_budget (2^e) N j (2*j) a S f
    (dyadic_unit_fiber_budget e j hj a)
  · intro s hs
    obtain ⟨hN,hcontact⟩:=hf s hs
    have hc:((2^e*t:ℕ):ℤ)*s+σ=m*((f s)^j:ℕ):=by push_cast;exact hcontact
    have hcp: ((f s)^j).Coprime (2^e*t):=(multiplier_contact_coprime (2^e*t) s m ((f s)^j) σ hσ hc).2.symm
    have hcop:(f s).Coprime (2^e):=((Nat.coprime_pow_left_iff hj (f s) (2^e*t)).mp hcp).coprime_dvd_right (dvd_mul_right _ _)
    have hcast:=congrArg (fun x:ℤ=>(x:ZMod (2^e))) hcontact
    push_cast at hcast
    have hzero:(2:ZMod (2^e))^e=0:=by exact_mod_cast (ZMod.natCast_self (2^e))
    have hh:(m:ZMod (2^e))*(f s:ZMod (2^e))^j=(σ:ZMod (2^e)):=by
      simpa only [Nat.cast_mul,Nat.cast_pow,Int.cast_natCast, hzero,zero_mul,zero_add] using hcast.symm
    refine ⟨hN,hcop,?_⟩
    rw [←ha] at hh
    exact u.isUnit.mul_left_cancel (by simpa only [u,ZMod.coe_unitOfCoprime] using hh)
  · intro s hs r hr he
    have h1:=(hf s hs).2
    have h2:=(hf r hr).2
    rw [he] at h1
    have hA:0<2^e*t:=mul_pos hd ht
    have hh:((2^e*t:ℕ):ℤ)*s=((2^e*t:ℕ):ℤ)*r:=by linarith
    exact Nat.eq_of_mul_eq_mul_left hA (by exact_mod_cast hh)
#print axioms dyadic_factor_power_contact_budget
end Erdos287

namespace Erdos287
theorem rough_all_bounded_power_contacts (e t N K J:ℕ)
    [NeZero (2^e)] (ht:0<t)
    (T:Finset ℕ) :
    (@Finset.filter ℕ (fun s : ℕ =>∃ m∈Finset.Icc 1 K, ∃ j∈Finset.Icc 1 J,
      ∃ sg:Bool, ∃ r∈Finset.range (N+1), ((2^e*t:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) (Classical.decPred _) T).card
      ≤ (2*K*J)*((N/2^e+1)*(2*J)) := by
  classical
  let I := (Finset.univ:Finset Bool).product ((Finset.Icc 1 K).product (Finset.Icc 1 J))
  let S : Bool × (ℕ×ℕ) → Finset ℕ := fun i =>
    @Finset.filter ℕ (fun s : ℕ =>∃ r∈Finset.range (N+1), ((2^e*t:ℕ):ℤ)*s+(if i.1 then 1 else -1)=i.2.1*(r:ℤ)^i.2.2) (Classical.decPred _) T
  have hI:I.card≤2*K*J:=by simp [I,Finset.card_product,Nat.card_Icc]; ring_nf; omega
  have hsub : @Finset.filter ℕ (fun s : ℕ =>∃ m∈Finset.Icc 1 K, ∃ j∈Finset.Icc 1 J,
      ∃ sg:Bool, ∃ r∈Finset.range (N+1), ((2^e*t:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) (Classical.decPred _) T ⊆ I.biUnion S := by
    intro s hs
    obtain ⟨hsT,m,hm,j,hj,sg,r,hr,hc⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs
    apply Finset.mem_biUnion.mpr
    refine ⟨(sg,m,j),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨hm,hj⟩⟩
    · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hsT,r,hr,hc⟩
  have hbig:∀ i∈I,(S i).card≤(N/2^e+1)*(2*J):=by
    rintro ⟨sg,m,j⟩ hi
    have hmj := Finset.mem_product.mp (Finset.mem_product.mp hi).2
    have hj:0<j:=(Finset.mem_Icc.mp hmj.2).1
    have hjJ:j≤J:=(Finset.mem_Icc.mp hmj.2).2
    let σ:ℤ:=if sg then 1 else -1
    have hσ:σ=1∨σ= -1:=by cases sg <;> simp [σ]
    by_cases hneS:(S (sg,m,j)).Nonempty
    · have hr : ∀ s∈S (sg,m,j), ∃ r∈Finset.range (N+1), ((2^e*t:ℕ):ℤ)*s+σ=m*(r:ℤ)^j := by
        intro s hs
        exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs).2
      choose f hf using hr
      let F:ℕ→ℕ:=fun s=>if h:s∈S (sg,m,j) then f s h else 0
      have hF:∀ s∈S (sg,m,j), F s≤N ∧ ((2^e*t:ℕ):ℤ)*s+σ=m*(F s:ℤ)^j := by
        intro s hs
        have hh := hf s hs
        simp only [F,dif_pos hs]
        exact ⟨by have := Finset.mem_range.mp hh.1; omega, hh.2⟩
      obtain ⟨s,hs⟩:=hneS
      have hc:((2^e*t:ℕ):ℤ)*s+σ=m*((F s)^j:ℕ) := by push_cast; exact (hF s hs).2
      have hmA:= (multiplier_contact_coprime (2^e*t) s m ((F s)^j) σ hσ hc).1.symm
      have hB := dyadic_factor_power_contact_budget e t N m j ht hmA hj σ hσ (S (sg,m,j)) F hF
      exact hB.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hjJ))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hneS]

  have hh:=finite_contact_union_budget I S (fun _=>(N/2^e+1)*(2*J)) hbig
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  exact (Finset.card_le_card hsub).trans (hh.trans (Nat.mul_le_mul_right _ hI))

theorem rough_all_proper_power_contacts (e t M K:ℕ)
    [NeZero (2^e)] (ht:0<t)
    (T:Finset ℕ) (S:Finset ℕ) (hS:S⊆T)
    (h:∀ s∈S, ∃ m j r:ℕ, ∃ sg:Bool,
      1≤m ∧ m≤K ∧ 2≤j ∧ 2≤r ∧ r^j≤M ∧
      ((2^e*t:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) :
    S.card≤(2*K*(Nat.log 2 M))*((M.sqrt/2^e+1)*(2*(Nat.log 2 M))) := by
  classical
  let B := @Finset.filter ℕ (fun s : ℕ =>∃ m∈Finset.Icc 1 K, ∃ j∈Finset.Icc 1 (Nat.log 2 M),
      ∃ sg:Bool, ∃ r∈Finset.range (M.sqrt+1), ((2^e*t:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j)
      (Classical.decPred _) T
  have hs:S⊆B:=by
    intro s hs
    obtain ⟨m,j,r,sg,hm,hmK,hj,hr,hpow,hcontact⟩:=h s hs
    obtain ⟨hrN,hjJ⟩:=bounded_proper_power_parameters M r j hr hj hpow
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hS hs,m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,
      j,Finset.mem_Icc.mpr ⟨by omega,hjJ⟩,sg,r,Finset.mem_range.mpr (by omega),hcontact⟩
  exact (Finset.card_le_card hs).trans (rough_all_bounded_power_contacts e t M.sqrt K (Nat.log 2 M) ht T)


#print axioms rough_all_bounded_power_contacts
#print axioms rough_all_proper_power_contacts
end Erdos287

namespace Erdos287
/-- Counting roots only modulo the dyadic factor still yields a
small proper-power loss when that factor is comparable to sqrt(M/T).
This avoids multiplying root counts across all factors of t. -/
theorem rough_dyadic_relative_power_budget (M d T B C D:ℕ)
    (hd:0<d) (hC:0<C) (hscale:M≤C*d^2*T)
    (hT:4*C*(D*B)^2≤T) (hT2:2*D*B≤T):
    D*(B*(M.sqrt/d+1))≤T := by
  let x:=M.sqrt/d
  let y:=D*B
  have hx:x*d≤M.sqrt:=Nat.div_mul_le_self _ _
  have hx2:(x*d)^2≤M:=by
    calc
      _≤M.sqrt^2:=Nat.pow_le_pow_left hx _
      _≤M:=by simpa [pow_two] using Nat.sqrt_le M
  have hxx:x^2≤C*T:=by
    have hh:d^2*x^2≤d^2*(C*T):=by
      have h:=hx2.trans hscale
      convert h using 1 <;> ring
    exact Nat.le_of_mul_le_mul_left hh (pow_pos hd _)
  have hT':4*C*y^2≤T:=hT
  have hTy:2*y≤T:=by simpa [y,mul_assoc] using hT2
  have hbound:2*y*x≤T:=by
    by_contra! hn
    have h1:T^2<(2*y*x)^2:=Nat.pow_lt_pow_left hn (by decide)
    have h2:(2*y*x)^2≤4*y^2*(C*T):=by
      rw [show (2*y*x)^2=4*y^2*x^2 by ring]
      exact Nat.mul_le_mul_left _ hxx
    have h3:4*y^2*(C*T)≤T^2:=by
      rw [show 4*y^2*(C*T)=(4*C*y^2)*T by ring,pow_two]
      exact Nat.mul_le_mul_right T (by simpa [pow_two] using hT')
    exact (not_lt_of_ge (h2.trans h3)) h1
  have hh:2*(y*(x+1))≤2*T:=by nlinarith only [hbound,hTy]
  have hhh:y*(x+1)≤T:=by omega
  simpa [y,x,mul_assoc] using hhh
#print axioms rough_dyadic_relative_power_budget
end Erdos287

namespace Erdos287
theorem rough_partner_power_fraction (e t M K C D:ℕ)
    [NeZero (2^e)] (ht:0<t) (hC:0<C)
    (T S:Finset ℕ) (hS:S⊆T)
    (hscale:M≤C*(2^e)^2*T.card)
    (hT:4*C*(D*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M))))^2≤T.card)
    (hT2:2*D*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)))≤T.card)
    (h:∀ s∈S, ∃ m j r:ℕ, ∃ sg:Bool,
      1≤m ∧ m≤K ∧ 2≤j ∧ 2≤r ∧ r^j≤M ∧
      ((2^e*t:ℕ):ℤ)*s+(if sg then 1 else -1)=m*(r:ℤ)^j) :
    D*S.card≤T.card := by
  have hB:=rough_all_proper_power_contacts e t M K ht T S hS h
  have hR:=rough_dyadic_relative_power_budget M (2^e) T.card
    ((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M))) C D
    (pow_pos (by decide) _) hC hscale hT hT2
  exact (Nat.mul_le_mul_left D hB).trans (by convert hR using 1 <;> ring)
#print axioms rough_partner_power_fraction
end Erdos287
