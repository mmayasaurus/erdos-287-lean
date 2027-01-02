import Std
namespace Windows

def sq (p x : Nat) := x * x % p

def start (p a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % p
  | i+1, k =>
    let t := sq p (start p a i (k / 2))
    if k % 2 == 1 then t * a % p else t

def iter (p x : Nat) (n : Nat) : Nat :=
  Nat.rec x (fun _ y => sq p y) n

def fast (p x n : Nat) : Nat :=
  Nat.rec (iter p x (n%32)) (fun _ y => iter p y 32) (n/32)

def number (k m : Nat) := k * 2^m + 1

def passed (k m a len : Nat) : Bool :=
  let p := number k m
  0 < k && 0 < m && k < 2^m && k < 2^len &&
  fast p (start p a len k) (m-1) == p-1

def dividesThrough (D : Nat) : Nat → Bool
 | 0 => true
 | n+1 => D % (n+1) == 0 && dividesThrough D n

def trial (p : Nat) : Nat → Bool
 | 0 => true
 | i+1 => !(p % (i+2) == 0) && trial p i

def trialOK (p l : Nat) : Bool :=
  1 < p && p < (l+2)*(l+2) && trial p l

def joins (lo hi x p q K D : Nat) : Bool :=
  1 ≤ x && x+1 ≤ lo && 10*hi ≤ 27*x &&
  x % p == 0 && (x+1) % q == 0 &&
  hi < p*(K+1) && hi < q*(K+1) &&
  K*D < p && K*D < q

inductive PrimeCert : Nat → Prop where
  | tiny (p l : Nat) (h : trialOK p l = true) : PrimeCert p
  | large (k m a len : Nat) (h : passed k m a len = true) : PrimeCert (number k m)

inductive Chain : Nat → Nat → Prop where
  | row {lo hi : Nat} (x : Nat) {p q K D : Nat}
      (pc : PrimeCert p) (qc : PrimeCert q)
      (dk : dividesThrough D K = true) (dp : 0 < D)
      (h : joins lo hi x p q K D = true) : Chain lo hi
  | join {lo hi : Nat} (mid : Nat) (a : Chain lo mid) (b : Chain (mid+1) hi) : Chain lo hi

end Windows
