import CompactPengCollisionFiniteMass
import CompactPengPairStageSplit
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactCollisionPrimeSet (W:ℕ) (N:ℝ):Finset (OutsidePrime W):=
  let S:Finset ℕ:=(Ioc 0 ⌊N⌋₊).filter (fun p=>p.Prime∧¬p∣W)
  S.attach.map ⟨fun (p:S)=>⟨p.val,(Finset.mem_filter.mp p.property).2⟩,
    fun x y H=>Subtype.ext (congrArg (fun z:OutsidePrime W=>z.val) H)⟩

theorem compact_collision_source_supported (n:ℕ) (u:ℝ→ℝ) (a h δ N:ℝ) (W y:ℕ)
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hδ:δ+2*a≤1/1000):
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
    let P:=compactCollisionPrimeSet W N
    ∀ d∈lam.support,∀ f∈lam.support,∀ b:PrimeDecoration (n+2) W,assemble b=(d,f)→b.support⊆P:=by
  classical
  dsimp only
  intro d hd f hf b hb p hp
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa [Nat.cast_add] using hcap
  have hprod(x:Fin (n+2)→ℕ)(hx:x∈lam.support):((∏ j,x j:ℕ):ℝ)≤N^(1/1000:ℝ):=
    (compact_capped_support_product u a h δ N W y ha ha' hh hcap hN hs he x hx).trans (rpow_le_rpow_of_exponent_le hN.le hδ)
  have hpos(x:Fin (n+2)→ℕ)(hx:x∈lam.support):∀ j,0<x j:=fun j=>
    Nat.pos_of_ne_zero ((compact_capped_support_shape (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh hcap' hN he x hx).1 j).ne_zero
  have hpN: (p:ℝ)≤N:=by
    have hc: b p≠0:=Finsupp.mem_support_iff.mp hp
    have hpdiv: (∃ j,(p:ℕ)∣d j)∨(∃ j,(p:ℕ)∣f j):=by
      cases H:b p with
      | absent=>exact False.elim (hc H)
      | left j=>exact Or.inl ⟨j,by rw [←show (assemble b).1=d by exact congrArg Prod.fst hb];exact (prime_dvd_assemble_left b p j).mpr (Or.inl H)⟩
      | right j=>exact Or.inr ⟨j,by rw [←show (assemble b).2=f by exact congrArg Prod.snd hb];exact (prime_dvd_assemble_right b p j).mpr (Or.inl H)⟩
      | both j=>exact Or.inl ⟨j,by rw [←show (assemble b).1=d by exact congrArg Prod.fst hb];exact (prime_dvd_assemble_left b p j).mpr (Or.inr H)⟩
    have H (x:Fin (n+2)→ℕ)(hx:x∈lam.support)(hpdiv:∃ j,(p:ℕ)∣x j):(p:ℝ)≤N:=by
      obtain ⟨j,hj⟩:=hpdiv
      have hdvd:(p:ℕ)∣∏ l,x l:=hj.trans (Finset.dvd_prod_of_mem x (mem_univ j))
      have hle: (p:ℝ)≤((∏ l,x l:ℕ):ℝ):=by exact_mod_cast Nat.le_of_dvd (Finset.prod_pos (fun l _=>hpos x hx l)) hdvd
      exact hle.trans ((hprod x hx).trans ((rpow_le_rpow_of_exponent_le hN.le (by norm_num: (1/1000:ℝ)≤1)).trans_eq (rpow_one _)))
    exact hpdiv.elim (H d hd) (H f hf)
  unfold compactCollisionPrimeSet
  apply Finset.mem_map.mpr
  have hmem:(p:ℕ)∈(Ioc 0 ⌊N⌋₊).filter (fun p=>p.Prime∧¬p∣W):=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨p.property.1.pos,Nat.le_floor hpN⟩,p.property⟩
  exact ⟨⟨p.val,hmem⟩,mem_attach _ _,by apply Subtype.ext;rfl⟩

#print axioms compact_collision_source_supported
end
end Erdos287.CompactPole
