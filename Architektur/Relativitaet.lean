import Mathlib

/-!
# Relativitaet

Die Struktur der Lorentz-Transformation in Einheiten mit Grenzgeschwindigkeit 1.
Ein Punkt ist `(t, x)`. Ein Schub mit Schnelligkeit `φ` wirkt so:
`t' = cosh φ · t − sinh φ · x`, `x' = cosh φ · x − sinh φ · t`.
Gezeigt wird: das Intervall bleibt erhalten, zwei Schübe addieren ihre
Schnelligkeiten, und ein mitbewegter Punkt hat die Zeit `t / cosh φ`.
-/

open Real

namespace Architektur.Relativitaet

/-- Schub mit Schnelligkeit `φ`. -/
noncomputable def schub (φ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (cosh φ * p.1 - sinh φ * p.2, cosh φ * p.2 - sinh φ * p.1)

/-- Das Intervall `t² − x²` bleibt unter jedem Schub erhalten. -/
theorem intervall (φ : ℝ) (p : ℝ × ℝ) :
    (schub φ p).1 ^ 2 - (schub φ p).2 ^ 2 = p.1 ^ 2 - p.2 ^ 2 := by
  have h := Real.cosh_sq φ
  simp only [schub]
  linear_combination (p.1 ^ 2 - p.2 ^ 2) * h

/-- Zwei Schübe hintereinander sind ein Schub mit der Summe der Schnelligkeiten. -/
theorem schub_add (φ ψ : ℝ) (p : ℝ × ℝ) :
    schub φ (schub ψ p) = schub (φ + ψ) p := by
  refine Prod.ext ?_ ?_
  · simp only [schub, Real.cosh_add, Real.sinh_add]
    ring
  · simp only [schub, Real.cosh_add, Real.sinh_add]
    ring

/-- Der Schub mit Schnelligkeit null ändert nichts. -/
theorem schub_null (p : ℝ × ℝ) : schub 0 p = p := by
  simp [schub]

/-- Der Schub mit `−φ` macht den Schub mit `φ` rückgängig. -/
theorem schub_umkehr (φ : ℝ) (p : ℝ × ℝ) : schub (-φ) (schub φ p) = p := by
  rw [schub_add]
  simp [schub_null]

/-- Zeitdehnung: Ein Punkt, der sich mit `x = tanh φ · t` bewegt, ruht nach dem Schub
(`x' = 0`), und seine Zeit ist `t / cosh φ`. -/
theorem zeitdehnung (φ t : ℝ) :
    (schub φ (t, tanh φ * t)).2 = 0 ∧ (schub φ (t, tanh φ * t)).1 = t / cosh φ := by
  have hc : cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have h := Real.cosh_sq φ
  constructor
  · simp only [schub, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · simp only [schub, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination t * h

/-- Der Faktor `cosh φ` ist `1 / √(1 − v²)` mit `v = tanh φ`. -/
theorem faktor (φ : ℝ) : cosh φ = 1 / √(1 - tanh φ ^ 2) := by
  have hc : 0 < cosh φ := Real.cosh_pos φ
  have h := Real.cosh_sq φ
  have h1 : 1 - tanh φ ^ 2 = (1 / cosh φ) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination -h
  rw [h1, Real.sqrt_sq (by positivity)]
  field_simp

end Architektur.Relativitaet
