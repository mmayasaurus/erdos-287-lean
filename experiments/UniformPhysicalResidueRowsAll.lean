import ProtectedPhysicalResidueSupplyAll
import UniformPhysicalScaleMargin
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
/-- For any fixed positive power layer, a sufficiently large fixed
polylogarithmic separation from M supplies the protected sites uniformly.
The exponent depends on the density loss, not on M or the row prime. -/
theorem eventual_physical_rows_in_power_band_all (d f L b:ℕ) (hd:0<d) (hf:0<f):
    ∃ H:ℕ,∀ (M p e a K:ℕ→ℕ),
      (∀ n,(p n).Prime∧0<e n) →
      (∀ n,5*a n≤2*M n ∧ 100≤M n/(p n^e n*(d*n+2)^5)) →
      (∀ᶠ n in atTop,2^n≤M n ∧ M n≤2^(d*n) ∧ 2^(f*n)≤p n^e n ∧
        p n^e n*n^H≤M n ∧ K n≤L*(Nat.log 2 (M n))^b) →
      let W:ℕ→ℕ:=fun n=>(d*n+2)^5
      ∀ᶠ n in atTop,∀ ε:ℕ,ε<2→(p n=2→ε=1)→∃ s:ℕ,∃ J:Finset ℕ,
        (W n:ℝ)/(10*Real.log (2*(W n:ℝ)))≤(J.card:ℝ) ∧
        (∀ q∈J,q.Prime∧W n<q∧q≤2*W n∧
          a n<p n^e n*(s*q)∧p n^e n*(s*q)<M n∧(p n^e n*(s*q))%2=(if p n=2 then 0 else ε)∧
          (p n^e n*(s*q)).factorization (p n)=e n∧
          (∀ r:ℕ,r.Prime → r ≠ p n → r^((p n^e n*(s*q)).factorization r)<p n^e n)∧
          ∀ m j r:ℕ,∀ σ:ℤ,1≤m → m≤K n → 0<j → r.Prime → r^j≤M n → (σ=1∨σ= -1) →
            ((p n^e n*q:ℕ):ℤ)*s+σ ≠ m*(r:ℤ)^j) ∧
        ∀ r:ZMod (p n^e n),∃ S⊆J,(∑ q∈S,((s*q:ℕ):ZMod (p n^e n))⁻¹)=r := by
  obtain ⟨R,hR,hRde⟩:=root_depth_for_layer d f hf
  obtain ⟨ρ,hρ,D,hD,hsupply⟩:=eventual_physical_protected_residue_supply_all R L b hR
  let E:=b+2+8*(162*D*(b+3)+32)
  refine ⟨E+7,?_⟩
  intro M p e a K hp hB hscale W
  let N:ℕ→ℕ:=fun n=>d*n+2
  have hNtop:Tendsto N atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    have hdn:n≤d*n:=by simpa using Nat.mul_le_mul_right n hd
    dsimp [N];omega
  have hWtop:Tendsto W atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hNtop.eventually (eventually_ge_atTop (k+1))] with n hn
    have h1:1≤N n:=by omega
    have hh:N n≤(N n)^5:=by simpa using Nat.pow_le_pow_right h1 (show 1≤5 by decide)
    change k≤(N n)^5
    omega
  have hMtop:Tendsto M atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hscale,eventual_poly_lt_binary k 0 1 (by decide)] with n hn hh
    simp at hh
    exact hh.le.trans hn.1
  have hW0:∀ n,0<W n:=by intro n;dsimp [W];positivity
  have hdetail:∀ᶠ n in atTop,0<W n∧2*W n≤p n^e n∧Real.log (2*((p n^e n:ℕ):ℝ))≤N n∧
        20*(Nat.log 2 (M n))^E≤M n/(p n^e n*W n)∧100≤M n/(p n^e n*W n):=by
    filter_upwards [eventual_uniform_physical_scale d f E hd hf,hscale] with n h hn
    exact h (M n) (p n^e n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
  have hBtop:Tendsto (fun n=>M n/(p n^e n*W n)) atTop atTop:=by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hdetail,hscale,eventually_ge_atTop (k+1)] with n h hn hk
    have hl:n≤Nat.log 2 (M n):=Nat.le_log_of_pow_le (by decide) hn.1
    have h1:1≤Nat.log 2 (M n):=by omega
    have hE:1≤E:=by dsimp [E];omega
    have hh:Nat.log 2 (M n)≤(Nat.log 2 (M n))^E:=by simpa using Nat.pow_le_pow_right h1 hE
    exact (show k≤20*(Nat.log 2 (M n))^E by omega).trans h.2.2.2.1
  have hmargin:∀ᶠ n in atTop,2^(R*(4*R*R))*M n*(2*W n)^(R-1)<(p n^e n)^(R+1):=by
    filter_upwards [eventual_general_layer_margin R d f 6 (2^(R*(4*R*R))) 1 (by omega) hRde (by positivity),
      hscale,eventually_ge_atTop (2*(d+2)^5:ℕ)] with n hm h hn
    have hpos:0<(d+2)^5:=by positivity
    have h1:1≤n:=by omega
    have hN':N n≤(d+2)*n:=by dsimp [N];nlinarith
    have hw:W n≤((d+2)*n)^5:=Nat.pow_le_pow_left hN' _
    have hW':2*W n≤n^6:=by
      calc
        _≤2*((d+2)*n)^5:=Nat.mul_le_mul_left _ hw
        _=(2*(d+2)^5)*n^5:=by rw [mul_pow];ring
        _≤n*n^5:=Nat.mul_le_mul_right _ hn
        _=_:=by ring
    simpa using hm (M n) (p n^e n) (2*W n) h.2.1 h.2.2.1 hW'
  exact hsupply M p e a K W N hMtop hWtop hNtop hp hW0 (fun n=>⟨(hB n).2,(hB n).1⟩) hBtop
    (hscale.mono (fun n h=>h.2.2.2.2)) (hdetail.mono (fun n h=>h.2.2.2.1))
    (hdetail.mono (fun n h=>⟨rfl,h.2.1,h.2.2.1⟩)) hmargin

#print axioms eventual_physical_rows_in_power_band_all
end Erdos287
