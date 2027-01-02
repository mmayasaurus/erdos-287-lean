import CompactPengCollisionMertens
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_abs_decoration_density {k W:ℕ} (a:PrimeDecoration k W):
    compactPrimeDensity W (assemble a).1 (assemble a).2=
      compactAbsDecoration a/(W.totient:ℝ):=by
  unfold compactPrimeDensity
  rw [if_pos (compact_assemble_allowed a)]
  have h:∏ j,((Nat.lcm ((assemble a).1 j) ((assemble a).2 j)).totient:ℝ)=
      ∏ p∈a.support,((p:ℝ)-1):=by
    have H:=congrArg (fun n:ℕ=>(n:ℝ)) (assemble_totient_product a)
    push_cast at H
    refine H.trans ?_
    apply Finset.prod_congr rfl
    intro p hp
    exact Nat.cast_sub p.property.1.one_le
  rw [h]
  unfold compactAbsDecoration
  have he:∏ p∈a.support,compactAbsState (p:ℕ) (a p)=
      ∏ p∈a.support,1/((p:ℝ)-1):=by
    apply Finset.prod_congr rfl
    intro p hp
    rw [compactAbsState,if_neg (Finsupp.mem_support_iff.mp hp)]
  rw [he,Finset.prod_div_distrib]
  simp only [Finset.prod_const_one]
  ring

/-- A local prime contact on the absolute coefficient mass may be
bounded by all active decorations for that prime. -/
theorem compact_collision_single_prime_mass {k W:ℕ} (lam:(Fin k→ℕ)→₀ℝ)
    (P:Finset (OutsidePrime W)) (p:OutsidePrime W) (hp:p∈P) (j:Fin k)
    (hcoef:∀ d∈lam.support,|lam d|≤1)
    (hP:∀ d∈lam.support,∀ f∈lam.support,∀ a:PrimeDecoration k W,
      assemble a=(d,f)→a.support⊆P):
    (∑ d∈lam.support,∑ f∈lam.support,if (p:ℕ)∣Nat.lcm (d j) (f j)
      then |lam d*lam f*compactPrimeDensity W d f| else 0)≤
      ((3*(k:ℝ)/((p:ℝ)-1))*∏ r∈P.erase p,(1+3*(k:ℝ)/((r:ℝ)-1)))/(W.totient:ℝ):=by
  classical
  let S:Finset ((Fin k→ℕ)×(Fin k→ℕ)):=(lam.support.product lam.support).filter
    (fun x=>compactTupleAllowed W x∧(p:ℕ)∣Nat.lcm (x.1 j) (x.2 j))
  let T:Finset (PrimeDecoration k W):=(stateBox (M:=PrimeState k) P).filter (fun a=>p∈a.support)
  let weight:(Fin k→ℕ)×(Fin k→ℕ)→ℝ:=fun x=>|lam x.1*lam x.2*compactPrimeDensity W x.1 x.2|
  have hsum:(∑ d∈lam.support,∑ f∈lam.support,if (p:ℕ)∣Nat.lcm (d j) (f j)
        then weight (d,f) else 0)=∑ x∈S,weight x:=by
    unfold S
    rw [Finset.sum_filter]
    change _=∑ x∈lam.support×ˢlam.support,if compactTupleAllowed W x∧(p:ℕ)∣Nat.lcm (x.1 j) (x.2 j) then weight x else 0
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro f hf
    by_cases H:compactTupleAllowed W (d,f)
    · simp [H]
    · have hz:weight (d,f)=0:=by simp [weight,compactPrimeDensity,H]
      simp [H,hz]
  have H(x:(Fin k→ℕ)×(Fin k→ℕ))(hx:x∈S):∃ a:PrimeDecoration k W,assemble a=x:=
    compact_assemble_surjective x (mem_filter.mp hx).2.1
  let g:(Fin k→ℕ)×(Fin k→ℕ)→PrimeDecoration k W:=fun x=>if hx:x∈S then Classical.choose (H x hx) else 0
  have hg(x:(Fin k→ℕ)×(Fin k→ℕ))(hx:x∈S):assemble (g x)=x:=by
    unfold g
    rw [dif_pos hx]
    exact Classical.choose_spec (H x hx)
  have hmaps:∀ x∈S,g x∈T:=by
    intro x hx
    obtain ⟨hx0,hallow,hdiv⟩:=mem_filter.mp hx
    obtain ⟨hd,hf⟩:=mem_product.mp hx0
    have hs:=hP x.1 hd x.2 hf (g x) (hg x hx)
    refine mem_filter.mpr ⟨(mem_stateBox _ _).mpr hs,?_⟩
    have hh:(p:ℕ)∣(assemble (g x)).1 j∨(p:ℕ)∣(assemble (g x)).2 j:=by
      rw [hg x hx]
      exact (prime_dvd_lcm_iff p.property.1).mp hdiv
    rw [prime_dvd_assemble_left,prime_dvd_assemble_right] at hh
    apply Finsupp.mem_support_iff.mpr
    intro hzero
    simp [hzero,show (0:PrimeState k)=PrimeState.absent by rfl] at hh
  have hinj:Set.InjOn g (S:Set ((Fin k→ℕ)×(Fin k→ℕ))):=by
    intro x hx y hy h
    have h1:=hg x hx
    have h2:=hg y hy
    rw [h,h2] at h1
    exact h1.symm
  have hterm:∀ x∈S,weight x≤compactAbsDecoration (g x)/(W.totient:ℝ):=by
    intro x hx
    have he:=hg x hx
    obtain ⟨hd,hf⟩:=mem_product.mp (mem_filter.mp hx).1
    have hρ:compactPrimeDensity W x.1 x.2=compactAbsDecoration (g x)/(W.totient:ℝ):=by
      have HH:=compact_abs_decoration_density (g x)
      rw [he] at HH
      exact HH
    unfold weight
    rw [abs_mul,abs_mul,abs_of_nonneg (compact_prime_density_nonneg _ _ _),hρ]
    have ha:|lam x.1| * |lam x.2|≤1:=mul_le_one₀ (hcoef _ hd) (abs_nonneg _) (hcoef _ hf)
    exact mul_le_of_le_one_left (div_nonneg (compact_abs_decoration_nonneg _) (by positivity)) ha
  change (∑ d∈lam.support,∑ f∈lam.support,if (p:ℕ)∣Nat.lcm (d j) (f j) then weight (d,f) else 0)≤_
  rw [hsum]
  calc
    _≤∑ a∈T,compactAbsDecoration a/(W.totient:ℝ):=
      Finset.sum_le_sum_of_injOn g hinj (fun z hz=>by obtain ⟨x,hx,rfl⟩:=mem_image.mp hz;exact hmaps x hx) hterm (fun z _ _=>div_nonneg (compact_abs_decoration_nonneg _) (Nat.cast_nonneg _))
    _=_:=by rw [←Finset.sum_div];congr 1;exact compact_abs_stateBox_active_sum P p hp
#print axioms compact_abs_decoration_density
#print axioms compact_collision_single_prime_mass
end
end Erdos287.CompactPole
