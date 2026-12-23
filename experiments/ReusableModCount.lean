module
public import PackedModularDigits
@[expose] public section
namespace Erdos287
/-- Precompute the repeating carry-guard mask only once. -/
def modCountPackedAux (p b mask : Nat) : List Nat → Nat
  | [] => 1%2^b
  | w::ws =>
    let bits := b+1
    let a := modCountPackedAux p b mask ws
    let s := (w%p)*bits
    let k := p*bits
    (a+(((a<<<s)&&&(2^k-1))||| (a>>>(k-s)))) &&& mask
theorem modCountPackedAux_eq (p b : Nat) (ws : List Nat) :
    modCountPackedAux p b (digitMask b p) ws=modCountPacked p b ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [modCountPackedAux,modCountPacked,ih]
theorem modCountFast_exact (p b : Nat) (hp : 0<p) (ws : List Nat) (r : Nat)
    (hr : r<p) :
    ((modCountPackedAux p b (digitMask b p) ws >>> ((b+1)*r)) &&& (2^(b+1)-1)) =
      (residueCount p r (allSubsetSums ws))%2^b := by
  rw [modCountPackedAux_eq,modPacked_exact p b hp ws r hr]
-- independently check Rosa's joint count low bits, using modular counter
def rosa1409Mod8 : Nat :=
  let ws := (List.range' 1 18).filter (fun j => !(j==13 || j==17)) |>.map (fun j => j^1407%1409)
  ((modCountPackedAux 1409 3 (digitMask 3 1409) ws >>> (4*121)) &&& 15)
theorem rosa1409_lowbits : rosa1409Mod8=4 := by decide +kernel
#print axioms modCountFast_exact
#print axioms rosa1409_lowbits
end Erdos287
