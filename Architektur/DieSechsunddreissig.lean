import Mathlib

/-!
# S3 Die 36 / The 36

DE: 36 = 2²·3² = 6². Spiegelung j ↔ 36 − j auf {1,…,35}: 17 Paare und die feste 18.
Eigenwerte λ_j = 4 sin²(π j/36): gleich für j und 36 − j, Nullmodus 0.
EN: 36 = 2²·3² = 6². Mirror j ↔ 36 − j on {1,…,35}: 17 pairs and the fixed point 18.
Eigenvalues λ_j = 4 sin²(π j/36): equal for j and 36 − j, null mode 0.
-/

open Real

namespace Architektur

theorem sechsunddreissig_primfaktoren : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num

theorem sechsunddreissig_quadrat : (36 : ℕ) = 6 ^ 2 := by norm_num

/-- DE: Die einzige feste Stelle der Spiegelung j ↦ 36 − j auf {1,…,35} ist 18.
EN: The only fixed point of j ↦ 36 − j on {1,…,35} is 18. -/
theorem feste_stelle :
    (Finset.Icc 1 35).filter (fun j => 36 - j = j) = {18} := by
  decide +kernel

/-- DE: 17 Paare j < 36 − j. EN: 17 pairs j < 36 − j. -/
theorem siebzehn_paare :
    ((Finset.Icc 1 35).filter (fun j => j < 36 - j)).card = 17 := by
  decide +kernel

/-- DE: Die Spiegelung bildet {1,…,35} auf sich ab.
EN: The mirror maps {1,…,35} to itself. -/
theorem spiegel_bild (j : ℕ) (h : j ∈ Finset.Icc 1 35) : 36 - j ∈ Finset.Icc 1 35 := by
  simp only [Finset.mem_Icc] at h ⊢
  omega

/-- DE: Eigenwert λ_j = 4 sin²(π j/N). EN: Eigenvalue λ_j = 4 sin²(π j/N). -/
noncomputable def lam (N : ℕ) (j : ℝ) : ℝ := 4 * sin (π * j / N) ^ 2

/-- DE: Der Nullmodus hat den Eigenwert 0. EN: The null mode has eigenvalue 0. -/
theorem lam_null (N : ℕ) : lam N 0 = 0 := by
  unfold lam
  simp

/-- DE: Die Eigenwerte der Paare j und 36 − j sind gleich.
EN: The eigenvalues of the pair j and 36 − j are equal. -/
theorem lam_spiegel (j : ℝ) : lam 36 (36 - j) = lam 36 j := by
  unfold lam
  have h : π * (36 - j) / ((36 : ℕ) : ℝ) = π - π * j / ((36 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [h, Real.sin_pi_sub]

/-- DE: Der Eigenwert an der festen Stelle 18 ist λ_18 = 4. EN: The eigenvalue at the fixed point 18 is λ_18 = 4. -/
theorem lam_achtzehn : lam 36 18 = 4 := by
  unfold lam
  have h : π * (18 : ℝ) / ((36 : ℕ) : ℝ) = π / 2 := by
    push_cast
    ring
  rw [h, Real.sin_pi_div_two]
  norm_num

end Architektur
