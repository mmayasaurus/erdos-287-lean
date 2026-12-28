import OrdinaryContactProgression
open Filter
open scoped Topology
namespace Erdos287

/-- Transfer the uniform sieve loss to powers of a dyadic scale.
The large fixed exponent is chosen after the desired loss fraction. -/
theorem ordinary_contact_dyadic_scale (p q e u T K a c D j:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hj:0<j)
    (hK:K≤2^(a*j)) (hT:2^(c*j)≤T)
    (hc:a+8*(162*D*(a+2)+32)≤c):
    D*((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (p^e*q) m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (p^e*q) m u T (-1)))).card)≤T := by
  by_cases hK0:K=0
  · subst K; simp
  let k:= (162*D*(a+2)+32)*j
  let b:=a*j
  have hk:32≤k:=by
    have h:32*1≤(162*D*(a+2)+32)*j:=Nat.mul_le_mul (by omega) hj
    simpa [k] using h
  have hKT:K≤T:=hK.trans ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j (show a≤c by omega))).trans hT)
  have hmargin:162*D*(b+2)≤k:=by
    have h2:b+2≤(a+2)*j:=by dsimp [b];nlinarith
    calc
      _≤162*D*((a+2)*j):=Nat.mul_le_mul_left _ h2
      _≤_:=by dsimp [k];nlinarith
  have hX:2^(8*k)≤T/K+1:=by
    have hprod:K*2^(8*k)≤T:=by
      calc
        _≤2^(a*j)*2^(8*k):=Nat.mul_le_mul_right _ hK
        _=2^(a*j+8*k):=by rw [pow_add]
        _≤2^(c*j):=Nat.pow_le_pow_right (by decide) (by dsimp [k];nlinarith)
        _≤T:=hT
    exact ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hK0)).mpr (by simpa [mul_comm] using hprod)).trans (Nat.le_succ _)
  exact ordinary_contact_actual_slope p q e u T K k b D hp hq hk hX hK hKT hmargin

#print axioms ordinary_contact_dyadic_scale
end Erdos287

namespace Erdos287
/-- Actual polynomial pool size in the binary logarithm of M.
A sufficiently large fixed degree guarantees any desired relative
ordinary-prime loss uniformly in changing row primes. -/
theorem ordinary_contact_polylog_scale (L a D:ℕ) :
    let c:=a+1+8*(162*D*(a+3)+32)
    ∀ᶠ n:ℕ in atTop, ∀ p q e u T K:ℕ,
      p.Prime→q.Prime→K≤L*n^a→n^(c+1)≤T→
      D*((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (p^e*q) m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (p^e*q) m u T (-1)))).card)≤T := by
  let c:=a+1+8*(162*D*(a+3)+32)
  filter_upwards [eventually_ge_atTop (max 2 (2*(L*2^a)))] with n hn
  intro p q e u T K hp hq hK hT
  let j:=Nat.log 2 n
  have hj:0<j:=by
    have h:2^1≤n:=by omega
    exact Nat.le_log_of_pow_le (by decide) h
  have hn0:0<n:=by omega
  have hlow:2^j≤n:=Nat.pow_log_le_self 2 hn0.ne'
  have hhi:n<2^(j+1):=Nat.lt_pow_succ_log_self (by decide) _
  -- absorb the constant and the extra factor of 2^a by taking j large
  have hL: L*2^a≤2^j:=by
    have hh:2*(L*2^a)≤n:= (le_max_right _ _).trans hn
    rw [pow_succ'] at hhi
    omega
  have hK':K≤2^((a+1)*j):=by
    calc
      _≤L*n^a:=hK
      _≤L*(2^(j+1))^a:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi.le _)
      _=(L*2^a)*2^(a*j):=by rw [←pow_mul,show (j+1)*a=a+a*j by ring,pow_add];ring
      _≤2^j*2^(a*j):=Nat.mul_le_mul_right _ hL
      _=2^((a+1)*j):=by rw [←pow_add];congr 1;ring
  have hT':2^(c*j)≤T:=by
    calc
      _=(2^j)^c:=by rw [←pow_mul,Nat.mul_comm]
      _≤n^c:=Nat.pow_le_pow_left hlow _
      _≤n^(c+1):=Nat.pow_le_pow_right hn0 (by omega)
      _≤T:=hT
  exact ordinary_contact_dyadic_scale p q e u T K (a+1) c D j hp hq hj hK' hT' (by dsimp [c];ring_nf;omega)

#print axioms ordinary_contact_polylog_scale
end Erdos287

namespace Erdos287
/-- Transfer from multiplier indices to the actual multiplier interval.
This is independent of any distribution or smoothness hypothesis. -/
theorem ordinary_contact_interval_transfer (p q e U V K k b D:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hUV:U≤V)
    (hk:32≤k) (hX:2^(8*k)≤(V-U+1)/K+1)
    (hK:K≤2^b) (hKT:K≤V-U+1) (hmargin:162*D*(b+2)≤k)
    (B:Finset ℕ)
    (hB:∀ s∈B,U≤s∧s≤V∧∃ m P:ℕ,∃ σ:ℤ,1≤m∧m≤K∧P.Prime∧
      (σ=1∨σ= -1)∧((p^e*q:ℕ):ℤ)*s+σ=m*P):
    D*B.card≤V-U+1 := by
  classical
  let f:ℕ→ℕ:=fun s=>s-U
  let A:=p^e*q
  let T:=V-U+1
  let C:=((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m U T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m U T (-1)))
  have hinj:Set.InjOn f B:=by
    intro s hs t ht h
    change s-U=t-U at h
    have hh:U≤s:=(hB s hs).1
    have ht':U≤t:=(hB t ht).1
    omega
  have hsub:B.image f⊆C:=by
    intro i hi
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨hUs,hsV,m,P,σ,hm,hmK,hp',hσ,hEq⟩:=hB s hs
    have hi:f s<T:=by dsimp [f,T];omega
    have he:(U:ℤ)+(f s:ℤ)=(s:ℤ):=by exact_mod_cast Nat.add_sub_of_le hUs
    have hmem:f s∈signedContactSet A m U T σ:=signedContactSet_contains A m U T (f s) P σ hm hi hp' hσ (by rw [he];exact hEq)
    rcases hσ with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,hmem⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,hmem⟩)
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  exact (Nat.mul_le_mul_left _ hcard).trans (ordinary_contact_actual_slope p q e U T K k b D hp hq hk hX hK hKT hmargin)

/-- The entire bad set of actual multipliers obeys the same
polylogarithmic estimate, regardless of interval location. -/
theorem ordinary_contact_polylog_interval (L a D:ℕ) :
    let c:=a+1+8*(162*D*(a+3)+32)
    ∀ᶠ n:ℕ in atTop,∀ p q e U V K:ℕ,∀ B:Finset ℕ,
      p.Prime→q.Prime→U≤V→K≤L*n^a→n^(c+1)≤V-U+1→
      (∀ s∈B,U≤s∧s≤V∧∃ m P:ℕ,∃ σ:ℤ,1≤m∧m≤K∧P.Prime∧
         (σ=1∨σ= -1)∧((p^e*q:ℕ):ℤ)*s+σ=m*P)→
      D*B.card≤V-U+1 := by
  classical
  have h:=ordinary_contact_polylog_scale L a D
  dsimp at h ⊢
  filter_upwards [h] with n hn
  intro p q e U V K B hp hq hUV hK hT hB
  let T:=V-U+1
  let A:=p^e*q
  let f:ℕ→ℕ:=fun s=>s-U
  let C:=((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m U T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m U T (-1)))
  have hinj:Set.InjOn f B:=by
    intro s hs t ht he
    change s-U=t-U at he
    have h1:U≤s:=(hB s hs).1
    have h2:U≤t:=(hB t ht).1
    omega
  have hsub:B.image f⊆C:=by
    intro i hi
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨hUs,hsV,m,P,σ,hm,hmK,hp',hσ,hEq⟩:=hB s hs
    have hi:f s<T:=by dsimp [f,T];omega
    have he:(U:ℤ)+(f s:ℤ)=(s:ℤ):=by exact_mod_cast Nat.add_sub_of_le hUs
    have hmem:f s∈signedContactSet A m U T σ:=signedContactSet_contains A m U T (f s) P σ hm hi hp' hσ (by rw [he];exact hEq)
    rcases hσ with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,hmem⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,hmem⟩)
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  exact (Nat.mul_le_mul_left _ hcard).trans (hn p q e U T K hp hq hK hT)

#print axioms ordinary_contact_interval_transfer
#print axioms ordinary_contact_polylog_interval
end Erdos287
