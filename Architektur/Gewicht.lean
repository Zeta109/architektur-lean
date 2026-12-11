/-!
# S15 Gewicht auf einem freien Knoten / Weight on a free node

DE: Ring 36, Knoten 36 gehalten, 35 freie Knoten. Alles mit ganzen Zahlen, G wird mit 36
mal genommen: g i j = min(i,j) · (36 − max(i,j)). Es gilt: g ist die Inverse der Matrix
(Diagonale 2, Nachbarn −1) mal 36, der Widerstand R(d) = g d d / 36 = d(36 − d)/36, und die
Quadratsumme S(d) = Σ_k G(k,d)² ist 12 R² + R/6.
EN: Ring 36, node 36 held, 35 free nodes. Everything in integers, G is taken times 36:
g i j = min(i,j) · (36 − max(i,j)). Then g is 36 times the inverse of the matrix
(diagonal 2, neighbours −1), the resistance is R(d) = g d d / 36 = d(36 − d)/36, and the
square sum S(d) = Σ_k G(k,d)² equals 12 R² + R/6.
-/

namespace Architektur

/-- DE: 36 mal die Greensche Funktion des Rings mit gehaltener Null.
EN: 36 times the Green function of the ring with held null. -/
def g (i j : Nat) : Nat := min i j * (36 - max i j)

/-- DE: g 0 j = 0 und g 36 j = 0 (Null gehalten). EN: held null at 0 and 36. -/
theorem g_rand : ∀ j ∈ List.range 37, g 0 j = 0 ∧ g 36 j = 0 := by decide +kernel

/-- DE: g ist 36 mal die Inverse: 2 g(i,j) − g(i−1,j) − g(i+1,j) = 36 für i = j, sonst 0.
EN: g is 36 times the inverse: 2 g(i,j) − g(i−1,j) − g(i+1,j) = 36 for i = j, else 0. -/
theorem g_invers :
    ∀ i ∈ List.range' 1 35, ∀ j ∈ List.range' 1 35,
      (2 * g i j : Int) - g (i - 1) j - g (i + 1) j = if i = j then 36 else 0 := by
  decide +kernel

/-- DE: Widerstand: g d d = d (36 − d). EN: resistance: g d d = d (36 − d). -/
theorem g_diag : ∀ d ∈ List.range' 1 35, g d d = d * (36 - d) := by decide +kernel

/-- DE: Spur: Σ_d g d d = 7770, also Σ R(d) = 7770/36 = 1295/6.
EN: trace: Σ_d g d d = 7770, so Σ R(d) = 1295/6. -/
theorem spur : ((List.range' 1 35).map (fun d => g d d)).sum = 7770 := by decide +kernel

/-- DE: Quadratsumme: Σ_k g(k,d)² = 6 r (2 r + 1) mit r = d (36 − d); das ist
S(d) = 12 R² + R/6 nach Division durch 36². EN: square sum: Σ_k g(k,d)² = 6 r (2 r + 1),
r = d (36 − d); this is S(d) = 12 R² + R/6 after division by 36². -/
theorem quadratsumme :
    ∀ d ∈ List.range' 1 35,
      ((List.range' 1 35).map (fun k => g k d * g k d)).sum
        = 6 * (d * (36 - d)) * (2 * (d * (36 - d)) + 1) := by decide +kernel

end Architektur
