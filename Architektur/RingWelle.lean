import Mathlib
import Architektur.DieSechsunddreissig
import Architektur.Relativitaet

/-!
# RingWelle

Eine Welle auf dem Ring mit Eigenwerten `lam N k = 4 sin²(π k / N)`.
Jeder Knoten ändert sich je Schritt nur mit seinen zwei Nachbarn (Kopplung `s`) und
mit der Kopplung `μ²` zur zweiten Schicht. Das Muster `cos (ω t)` löst die Gleichung
`θ[t+1] − 2 θ[t] + θ[t−1] = −(s² · lam + μ²) θ[t]` genau dann,
wenn `4 sin²(ω/2) = s² · lam + μ²`.

Daraus folgt ohne Voraussetzung einer Grenzgeschwindigkeit:
`E² − q² = μ²` mit `E = 2 sin(ω/2)` und `q = s · 2 sin(π k / N)`,
und jede solche Welle ist ein Schub der Ruhewelle `(μ, 0)`.
-/

open Real

namespace Architektur.RingWelle

open Architektur.Relativitaet

/-- Zweite Differenz des Musters `cos (ω t)` in der Zeit. -/
theorem zweite_differenz (ω t : ℝ) :
    Real.cos (ω * (t + 1)) - 2 * Real.cos (ω * t) + Real.cos (ω * (t - 1))
      = -(4 * Real.sin (ω / 2) ^ 2) * Real.cos (ω * t) := by
  have h1 : Real.cos (ω * (t + 1))
      = Real.cos (ω * t) * Real.cos ω - Real.sin (ω * t) * Real.sin ω := by
    rw [mul_add, mul_one, Real.cos_add]
  have h2 : Real.cos (ω * (t - 1))
      = Real.cos (ω * t) * Real.cos ω + Real.sin (ω * t) * Real.sin ω := by
    rw [mul_sub, mul_one, Real.cos_sub]
  have e : Real.cos ω = Real.cos (2 * (ω / 2)) := by congr 1; ring
  have h3 : Real.cos ω = 1 - 2 * Real.sin (ω / 2) ^ 2 := by
    rw [e, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [h1, h2, h3]
  ring

/-- Die Wellengleichung des Rings: Das Muster `cos (ω t)` löst sie genau dann,
wenn `4 sin²(ω/2) = s² · lam + μ²`. -/
theorem welle (N : ℕ) (k s μ ω : ℝ)
    (h : 4 * Real.sin (ω / 2) ^ 2 = s ^ 2 * lam N k + μ ^ 2) (t : ℝ) :
    Real.cos (ω * (t + 1)) - 2 * Real.cos (ω * t) + Real.cos (ω * (t - 1))
      = -(s ^ 2 * lam N k + μ ^ 2) * Real.cos (ω * t) := by
  rw [zweite_differenz, h]

/-- Die Massenschale: `E² − q² = μ²` mit `E = 2 sin(ω/2)` und `q = s · 2 sin(π k / N)`. -/
theorem massenschale (N : ℕ) (k s μ ω : ℝ)
    (h : 4 * Real.sin (ω / 2) ^ 2 = s ^ 2 * lam N k + μ ^ 2) :
    (2 * Real.sin (ω / 2)) ^ 2 - (s * (2 * Real.sin (π * k / N))) ^ 2 = μ ^ 2 := by
  unfold lam at h
  linear_combination h

/-- Jede Welle auf der Massenschale ist ein Schub der Ruhewelle `(μ, 0)`. -/
theorem welle_ist_schub (μ q E : ℝ) (hμ : 0 < μ) (hE : 0 < E)
    (h : E ^ 2 - q ^ 2 = μ ^ 2) :
    ∃ φ : ℝ, E = μ * cosh φ ∧ q = μ * sinh φ ∧ q / E = tanh φ ∧
      (E, q) = schub (-φ) (μ, 0) := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hE0 : E ≠ 0 := hE.ne'
  have hc : E = μ * cosh (arsinh (q / μ)) := by
    rw [Real.cosh_arsinh]
    have h1 : 1 + (q / μ) ^ 2 = (E / μ) ^ 2 := by
      field_simp
      linarith
    rw [h1, Real.sqrt_sq (by positivity)]
    field_simp
  have hs : q = μ * sinh (arsinh (q / μ)) := by
    rw [Real.sinh_arsinh]
    field_simp
  refine ⟨arsinh (q / μ), hc, hs, ?_, ?_⟩
  · rw [Real.tanh_eq_sinh_div_cosh]
    conv_lhs => rw [hc, hs]
    field_simp
    positivity
  · refine Prod.ext ?_ ?_
    · simp only [schub, Real.cosh_neg, Real.sinh_neg]
      rw [hc]
      ring
    · simp only [schub, Real.cosh_neg, Real.sinh_neg]
      rw [hs]
      ring

end Architektur.RingWelle
