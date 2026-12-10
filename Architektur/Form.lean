import Mathlib

/-!
# Form

Die eine Form `Q = x² − t²/κ`. Sie bleibt unter dem Schub
`x' = γ (x − v t)`, `t' = γ (t − κ v x)` mit `γ² (1 − κ v²) = 1` erhalten.
Ihre Nullrichtung `κ x² = t²` bleibt ebenfalls erhalten. Mit `κ = 0` bleibt die Zeit unverändert.
Dieselbe Form steht in der Kette: `a² − 6ab + b² = (a − 3b)² − (2√2 · b)²`,
und die Matrix `[[6, −1], [1, 0]]` der Kette erhält sie, mit `cosh² − sinh² = 3² − (2√2)² = 1`.
-/

open Real

namespace Architektur.Form

/-- Die Form `x² − t²/κ` bleibt unter dem Schub erhalten. -/
theorem form_erhalten (κ v γ x t : ℝ) (hκ : 0 < κ) (hγ : γ ^ 2 * (1 - κ * v ^ 2) = 1) :
    (γ * (x - v * t)) ^ 2 - (γ * (t - κ * v * x)) ^ 2 / κ = x ^ 2 - t ^ 2 / κ := by
  have hk : κ ≠ 0 := hκ.ne'
  have h : κ * (γ * (x - v * t)) ^ 2 - (γ * (t - κ * v * x)) ^ 2 = κ * x ^ 2 - t ^ 2 := by
    linear_combination (κ * x ^ 2 - t ^ 2) * hγ
  have e1 : (γ * (x - v * t)) ^ 2 - (γ * (t - κ * v * x)) ^ 2 / κ
      = (κ * (γ * (x - v * t)) ^ 2 - (γ * (t - κ * v * x)) ^ 2) / κ := by
    field_simp
  have e2 : x ^ 2 - t ^ 2 / κ = (κ * x ^ 2 - t ^ 2) / κ := by
    field_simp
  rw [e1, e2, h]

/-- Die Grenzgeschwindigkeit ist die Nullrichtung der Form: Sie bleibt unter dem Schub erhalten. -/
theorem nullrichtung (κ v γ x t : ℝ) (hγ : γ ^ 2 * (1 - κ * v ^ 2) = 1)
    (h0 : κ * x ^ 2 = t ^ 2) :
    κ * (γ * (x - v * t)) ^ 2 = (γ * (t - κ * v * x)) ^ 2 := by
  have h : κ * (γ * (x - v * t)) ^ 2 - (γ * (t - κ * v * x)) ^ 2 = κ * x ^ 2 - t ^ 2 := by
    linear_combination (κ * x ^ 2 - t ^ 2) * hγ
  linarith

/-- Mit `κ = 0` bleibt die Zeit unverändert (klassische Kinematik). -/
theorem klassisch (v x t : ℝ) : t - 0 * v * x = t := by ring

/-- Die Matrix `[[6, −1], [1, 0]]` der Kette erhält `a² − 6ab + b²`. -/
theorem kette_erhalten (a b : ℝ) :
    (6 * a - b) ^ 2 - 6 * (6 * a - b) * a + a ^ 2 = a ^ 2 - 6 * a * b + b ^ 2 := by
  ring

/-- Dieselbe Form der Kette als `X² − (2√2 · b)²` mit `X = a − 3b`. -/
theorem kette_form (a b : ℝ) :
    a ^ 2 - 6 * a * b + b ^ 2 = (a - 3 * b) ^ 2 - (2 * √2 * b) ^ 2 := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (4 * b ^ 2) * h2

/-- `cosh = 3` und `sinh = 2√2` passen zusammen: `3² − (2√2)² = 1`. -/
theorem kette_schub : (3 : ℝ) ^ 2 - (2 * √2) ^ 2 = 1 := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-4) * h2

end Architektur.Form
