import Mathlib.Tactic
namespace QuadJunctionData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def starts : List ℕ := [26, 29, 32, 35, 38, 44, 51, 56, 59, 62, 65, 68, 71, 74, 77, 87, 90, 93, 100, 107]
def fixed : List ℕ := [25, 28, 31, 34, 37, 40, 41, 42, 43, 46, 48, 50, 53, 55, 58, 61, 64, 67, 70, 73, 76, 79, 80, 81, 82, 84, 86, 89, 92, 95, 97, 99, 102, 104, 106, 109]
def D : ℕ := 8459186303771933270031071135011330564571916235200
def base : ℕ := 8438754856904674413484997538233646030309351921623
def start : Fin 20→ℕ := ![26,29,32,35,38,44,51,56,59,62,65,68,71,74,77,87,90,93,100,107]
def w (i : Fin 20) : ℕ := D/start i-D/(start i+1)
end QuadJunctionData
