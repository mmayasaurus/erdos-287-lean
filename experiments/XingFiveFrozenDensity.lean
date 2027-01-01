import XingFiveFrozenFiber
import AnchorQuantitativePrimeBand
open scoped BigOperators Topology
open Filter
namespace Erdos287
open Classical
noncomputable section
/-- All signed grid fibers lose sites from doubles through quintuples.
At sufficiently large scale, the combined cofactor bands in the
upper half contain at least M/(6 log M) frozen sites (already using
only the primes in a single wider band and one suitable cofactor). -/
theorem xing_five_frozen_density :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,∀ A:Finset ℕ,∀ C:Finset (Finset ℕ),
      0<a→2*a≤M→6*Y≤M→
      A⊆Finset.Icc a M→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      (∀ T∈C,T⊆Finset.Icc a M∧((∑ n∈A,(1:ℚ)/n)-(∑ n∈T,(1:ℚ)/n)).den∣K)→
      ∃ F⊆Finset.Icc a M,(M:ℝ)/6≤(F.card:ℝ)*Real.log M∧
        C.card≤2^((Finset.Icc a M).card-F.card) := by
  obtain ⟨B,hB⟩:=eventually_prime_count_band (1/6) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hlogev:∀ᶠ M:ℕ in atTop,(35:ℝ)<Real.log ((1/6:ℝ)*M):=by
    have htop:Tendsto (fun M:ℕ=>(1/6:ℝ)*M) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    exact (Real.tendsto_log_atTop.comp htop).eventually (eventually_gt_atTop _)
  obtain ⟨L,hL⟩:=eventually_atTop.mp hlogev
  refine ⟨max (max B L) 36,?_⟩
  intro M hM K Y a A C ha haM hYM hA hK hC
  have hM36:36≤M:=(le_max_right _ _).trans hM
  have hBM:B≤M:=(le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hLM:L≤M:=(le_max_right _ _).trans ((le_max_left _ _).trans hM)
  obtain ⟨P,hc,hP⟩:=hB M hBM
  let j:=fun p:ℕ=>if M<3*p then 2 else if M<4*p then 3 else if M<5*p then 4 else 5
  have hgeom:∀ p∈P,2≤j p∧j p≤5∧M≤2*(j p*p)∧j p*p≤M:=by
    intro p hp
    obtain ⟨hpr,hl,hu⟩:=hP p hp
    have hl':M<6*p:=by exact_mod_cast (show (M:ℝ)<6*(p:ℝ) by linarith)
    have hu':2*p≤M:=by exact_mod_cast (show 2*(p:ℝ)≤M by linarith)
    dsimp [j]
    split_ifs <;> omega
  let F:=P.image (fun p=>j p*p)
  have hF:F⊆Finset.Icc a M:=by
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    have h:=hgeom p hp
    exact Finset.mem_Icc.mpr ⟨by omega,h.2.2.2⟩
  have hlarge:∀ p∈P,5<p:=by
    intro p hp
    have hl: M<6*p:=by have h:=(hP p hp).2.1;exact_mod_cast (show (M:ℝ)<6*(p:ℝ) by linarith)
    omega
  have hinj:Set.InjOn (fun p=>j p*p) P:=by
    intro p hp q hq he
    change j p*p=j q*q at he
    have hpr:=(hP p hp).1
    have hd:p∣j q*q:=by rw [←he];exact dvd_mul_left _ _
    have hnot:¬p∣j q:=fun hh=>(not_le_of_gt ((hgeom q hq).2.1.trans_lt (hlarge p hp))) (Nat.le_of_dvd (by have h:=(hgeom q hq).1;omega) hh)
    exact ((hP q hq).1.eq_one_or_self_of_dvd _ (hpr.dvd_mul.mp hd |>.resolve_left hnot)).resolve_left hpr.ne_one
  refine ⟨F,hF,?_,?_⟩
  · dsimp [F]
    rw [Finset.card_image_of_injOn hinj]
    norm_num at hc
    linarith
  · apply xing_five_frozen_fiber C A (Finset.Icc a M) F M K hF hA
      (fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩) _ hC
    intro n hn
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hpr,hlo,hhi⟩:=hP p hp
    have hh:M<6*p:=by exact_mod_cast (show (M:ℝ)<6*(p:ℝ) by linarith)
    have hY:Y<p:=by omega
    have hlogp:35<Real.log (p:ℝ):=(hL M hLM).trans (Real.log_lt_log (by positivity) hlo)
    exact ⟨p,1,hpr,by decide,by simpa using hh,hlogp,by simpa using hK p hpr hY,by simp⟩
#print axioms xing_five_frozen_density
end
end Erdos287
