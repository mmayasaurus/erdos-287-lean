import IntegerStepSmallDifference
open scoped BigOperators
namespace Erdos287

/-- A normalized numerator menu is obtained from a fixed integer
baseline and all subset weights whose total is divisible by p. -/
def normalizedNumeratorMenu (J:Finset ℕ) (w:ℕ→ℤ) (F p:ℤ) : Finset ℤ :=
  ((J.powerset).filter (fun A=>p∣F+∑ j∈A,w j)).image
    (fun A=>(F+∑ j∈A,w j)/p)

theorem normalized_menu_mem (J A:Finset ℕ) (w:ℕ→ℤ) (F p z:ℤ)
    (hp:p≠0) (hA:A⊆J) (he:F+∑ j∈A,w j=p*z) :
    z∈normalizedNumeratorMenu J w F p := by
  apply Finset.mem_image.mpr
  refine ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA,⟨z,he⟩⟩,?_⟩
  rw [he,Int.mul_ediv_cancel_left _ hp]

/-- Full subset sums modulo p*q let us choose normalized numerators
with both residues 0 and 1 modulo q, even with an arbitrary baseline. -/
theorem composite_coverage_avoids_step_prime (J:Finset ℕ) (w:ℕ→ℤ) (F:ℤ) (p q:ℕ)
    (hp:0<p) (hq:1<q) (r:ℤ)
    (hcover:∀ a:ZMod (p*q),∃ A⊆J,∑ j∈A,(w j:ZMod (p*q))=a) :
    ¬q∣integerDifferenceStep (normalizedNumeratorMenu J w F p) r := by
  classical
  obtain ⟨A,hA,hAs⟩:=hcover (-(F:ZMod (p*q)))
  obtain ⟨B,hB,hBs⟩:=hcover ((p:ZMod (p*q))-(F:ZMod (p*q)))
  have hcastA:((F+∑ j∈A,w j:ℤ):ZMod (p*q))=0:=by push_cast;rw [hAs];ring
  have hcastB:((F+∑ j∈B,w j-(p:ℤ):ℤ):ZMod (p*q))=0:=by push_cast;rw [hBs];ring
  have hdA:((p*q:ℕ):ℤ)∣F+∑ j∈A,w j:=by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcastA
  have hdB:((p*q:ℕ):ℤ)∣F+∑ j∈B,w j-(p:ℤ):=by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcastB
  obtain ⟨u,hu⟩:=hdA
  obtain ⟨v,hv⟩:=hdB
  have hpz:(p:ℤ)≠0:=by exact_mod_cast hp.ne'
  have heA:F+∑ j∈A,w j=(p:ℤ)*((q:ℤ)*u):=by
    push_cast at hu;linarith
  have heB:F+∑ j∈B,w j=(p:ℤ)*((q:ℤ)*v+1):=by
    push_cast at hv;nlinarith
  have hmA:=normalized_menu_mem J A w F p ((q:ℤ)*u) hpz hA heA
  have hmB:=normalized_menu_mem J B w F p ((q:ℤ)*v+1) hpz hB heB
  apply int_step_prime_avoidance _ r _ _ q hmB hmA
  intro h
  have he:(q:ℤ)*v+1-(q:ℤ)*u=(q:ℤ)*(v-u)+1:=by ring
  rw [he] at h
  have hd:(q:ℤ)∣(q:ℤ)*(v-u):=dvd_mul_right _ _
  have hh:=dvd_sub h hd
  have he':(q:ℤ)*(v-u)+1-(q:ℤ)*(v-u)=1:=by ring
  rw [he'] at hh
  have hnat:q∣1:=by exact_mod_cast hh
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hnat)
#print axioms normalized_menu_mem
#print axioms composite_coverage_avoids_step_prime
end Erdos287
