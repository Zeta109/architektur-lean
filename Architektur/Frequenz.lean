import Mathlib
import Architektur.Winkel

/-!
# S2 Frequenz / Frequency

DE: λ = 2(1 − cos θ) = 5/2 und ω = √λ = √10/2.
EN: λ = 2(1 − cos θ) = 5/2 and ω = √λ = √10/2.
-/

open Real

namespace Architektur

/-- DE: λ = 2(1 − cos θ) = 5/2. EN: λ = 2(1 − cos θ) = 5/2. -/
theorem lambda_theta : 2 * (1 - cos theta) = 5 / 2 := by
  rw [cos_theta]
  norm_num

/-- DE: √(5/2) = √10/2. EN: √(5/2) = √10/2. -/
theorem omega_gleich : √(5 / 2 : ℝ) = √10 / 2 := by
  have h : (5 / 2 : ℝ) = (√10 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h, Real.sqrt_sq (by positivity)]

/-- DE: ω = √(2(1 − cos θ)) = √10/2. EN: ω = √(2(1 − cos θ)) = √10/2. -/
theorem omega_theta : √(2 * (1 - cos theta)) = √10 / 2 := by
  rw [lambda_theta]
  exact omega_gleich

end Architektur
