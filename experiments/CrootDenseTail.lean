module
public import CrootReserveBarrier
public import PacketCardThresholdMass
@[expose] public section
namespace Erdos287
/-- A tail whose total mass is very small cannot be dense over
an interval with many disjoint adjacent pairs: at least one
unit fraction of weight ≥1/U must be paid for every pair. -/
theorem dense_reservoir_mass_floor (ys E : List Nat) (U : Nat)
    (hU : 0<U) (hpos : ∀ d∈ys,0<d) (hmax : ∀ d∈ys,d≤U)
    (hE : E.Nodup)
    (hgap : ∀ n∈E,n∈ys ∨ n+1∈ys)
    (hsep : ∀ n∈E,∀ m∈E,n≠m→n+1<m ∨ m+1<n)
    (hn : ys.Nodup) :
    (E.length:Rat)/U≤unitSum ys := by
  have hlen := gap_disjoint_edge_card ys [] E hn (by simp) hE
    (by simp) hgap (by simp) hsep
  have hweight : ∀ d∈ys,(1:Rat)/U≤(1:Rat)/d := by
    intro d hd
    exact one_div_le_one_div_of_le (by exact_mod_cast hpos d hd) (by exact_mod_cast hmax d hd)
  have helper : ∀ L : List Nat,(∀ d∈L,(1:Rat)/U≤(1:Rat)/d) →
      (L.length:Rat)/U≤unitSum L := by
    intro L
    induction L with
    | nil => simp [unitSum]
    | cons d L ih =>
      intro h
      have hd := h d (by simp)
      have hy := ih (fun x hx=>h x (by simp [hx]))
      simp [unitSum,Nat.cast_add,add_div] at *
      linarith
  have hsum := helper ys hweight
  have he : E.length≤ys.length := by simpa using hlen
  exact (div_le_div_of_nonneg_right (by exact_mod_cast he) (by exact_mod_cast Nat.zero_le U)).trans hsum
#print axioms dense_reservoir_mass_floor
end Erdos287

namespace Erdos287
/-- The dense tail cannot span 2K+1 consecutive sites with residual
mass less than K/U. This necessary scale restriction follows from
a matching of consecutive pairs independent of prime distribution. -/
theorem dense_tail_width_floor (ys : List Nat) (a K U : Nat)
    (hU : 0<U) (hpos : ∀ d∈ys,0<d) (hmax : ∀ d∈ys,d≤U)
    (hn : ys.Nodup)
    (hgap : ∀ n,a≤n→n<a+2*K→n∈ys ∨ n+1∈ys) :
    (K:Rat)/U≤unitSum ys := by
  let E := (List.range K).map (fun i=>a+2*i)
  have hE : E.Nodup := by
    apply List.Nodup.map_on
    · intro i hi j hj h;omega
    · exact List.nodup_range
  have hgap' : ∀ n∈E,n∈ys ∨ n+1∈ys := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    have hi' := List.mem_range.mp hi
    exact hgap _ (by omega) (by omega)
  have hsep : ∀ n∈E,∀ m∈E,n≠m→n+1<m ∨ m+1<n := by
    intro n hn m hm hne
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    omega
  have h := dense_reservoir_mass_floor ys E U hU hpos hmax hE hgap' hsep hn
  simpa [E] using h
#print axioms dense_tail_width_floor
end Erdos287

namespace Erdos287
theorem dense_reservoir_pair_mass (ys E : List Nat)
    (hpos : ∀ d∈ys,0<d) (hE : E.Nodup)
    (hgap : ∀ n∈E,n∈ys ∨ n+1∈ys)
    (hsep : ∀ n∈E,∀ m∈E,n≠m→n+1<m ∨ m+1<n)
    (hn : ys.Nodup) :
    unitSum (E.map (fun n=>n+1))≤unitSum ys := by
  classical
  let f := fun n : Nat=>if n∈ys then n else n+1
  let B := E.map f
  have hb : B.Nodup := by
    apply List.Nodup.map_on
    · intro n hn' m hm' he
      by_contra hne
      rcases hsep n hn' m hm' hne with h|h
      · dsimp [f] at he; split at he <;> split at he <;> omega
      · dsimp [f] at he; split at he <;> split at he <;> omega
    · exact hE
  have hBs : ∀ d∈B,d∈ys := by
    intro d hd
    obtain ⟨n,hn',rfl⟩ := List.mem_map.mp hd
    dsimp [f]
    split
    · assumption
    · exact (hgap n hn').resolve_left (by assumption)
  have hdom := rat_weighted_domination (fun d=>(1:Rat)/d) B ys hb hBs
    (fun d=>div_nonneg (by decide) (Nat.cast_nonneg d))
  change unitSum B≤unitSum ys at hdom
  have helper : ∀ A : List Nat, (∀ x∈A,0<f x ∧ f x≤x+1) →
      unitSum (A.map (fun n=>n+1))≤unitSum (A.map f) := by
    intro A
    induction A with
    | nil => simp [unitSum]
    | cons a A ih =>
      intro h
      obtain ⟨hp,hle⟩ := h a (by simp)
      have h1 : (1:Rat)/(a+1:Nat)≤(1:Rat)/(f a:Nat) :=
        one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast hle)
      have h2 := ih (fun x hx=>h x (by simp [hx]))
      simp [unitSum] at *
      linarith
  have hpos' : ∀ x∈E,0<f x ∧ f x≤x+1 := by
    intro x hx
    have hm := hBs (f x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    refine ⟨hpos _ hm,?_⟩
    dsimp [f];split <;> omega
  exact (helper E hpos').trans hdom
#print axioms dense_reservoir_pair_mass
end Erdos287

namespace Erdos287
theorem dense_tail_alternating_mass (ys : List Nat) (a K : Nat)
    (hpos : ∀ d∈ys,0<d) (hn : ys.Nodup)
    (hgap : ∀ n,a≤n→n<a+2*K→n∈ys ∨ n+1∈ys) :
    unitSum ((List.range K).map (fun i=>a+2*i+1))≤unitSum ys := by
  let E := (List.range K).map (fun i=>a+2*i)
  have hE : E.Nodup := by
    apply List.Nodup.map_on
    · intro i hi j hj h;omega
    · exact List.nodup_range
  have hgap' : ∀ n∈E,n∈ys ∨ n+1∈ys := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    have hi' := List.mem_range.mp hi
    exact hgap _ (by omega) (by omega)
  have hsep : ∀ n∈E,∀ m∈E,n≠m→n+1<m ∨ m+1<n := by
    intro n hn m hm hne
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    omega
  have h := dense_reservoir_pair_mass ys E hpos hE hgap' hsep hn
  simpa [E,List.map_map,Function.comp_def] using h
#print axioms dense_tail_alternating_mass
end Erdos287
