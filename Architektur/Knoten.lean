import Mathlib

/-!
# S4 Lage der Knoten / Position of the nodes

DE: Auf dem Kreis (ganzzahlige Stellen, Periode N) gilt für Muster der Form
`sin (2π j (i − s)/N)` und `cos (2π j (i − s)/N)` dieselbe Gleichung L v = λ_j v mit
λ_j = 4 sin²(π j/N). Mit einem Halt κ > 0 an der Stelle s bleibt das Sinus-Muster
(Knoten bei s und s + N/2) unverändert, das Kosinus-Muster ändert sich, und der
Nullmodus (konstanter Vektor) hat nicht mehr den Wert 0.
EN: On the cycle (integer sites, period N) the patterns `sin (2π j (i − s)/N)` and
`cos (2π j (i − s)/N)` satisfy L v = λ_j v with λ_j = 4 sin²(π j/N). With a hold κ > 0
at site s the sine pattern (nodes at s and s + N/2) stays unchanged, the cosine pattern
changes, and the null mode (constant vector) no longer has value 0.
-/

open Real

namespace Architektur

/-- DE: Ring-Operator auf Funktionen über ℤ. EN: Ring operator on functions over ℤ. -/
def lap (x : ℤ → ℝ) (i : ℤ) : ℝ := 2 * x i - x (i + 1) - x (i - 1)

/-- DE: Ring-Operator mit Halt κ an der Stelle s. EN: Ring operator with hold κ at site s. -/
noncomputable def halt (κ : ℝ) (s : ℤ) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  lap x i + (if i = s then κ * x i else 0)

theorem zwei_minus_zwei_cos (h : ℝ) : 2 - 2 * cos h = 4 * sin (h / 2) ^ 2 := by
  have h1 : cos h = 2 * cos (h / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have h2 := Real.sin_sq_add_cos_sq (h / 2)
  linarith [h1, h2]

/-- DE: Sinus-Muster um s. EN: Sine pattern about s. -/
noncomputable def sinMuster (N : ℕ) (j : ℕ) (s : ℤ) (i : ℤ) : ℝ :=
  sin (2 * π * j * ((i : ℝ) - s) / N)

/-- DE: Kosinus-Muster um s. EN: Cosine pattern about s. -/
noncomputable def cosMuster (N : ℕ) (j : ℕ) (s : ℤ) (i : ℤ) : ℝ :=
  cos (2 * π * j * ((i : ℝ) - s) / N)

theorem lap_aux_sin (a x : ℝ) :
    2 * sin a - sin (a + 2 * x) - sin (a - 2 * x) = 4 * sin x ^ 2 * sin a := by
  rw [Real.sin_add, Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul]
  have hx := Real.sin_sq_add_cos_sq x
  linear_combination (-4 * sin a) * hx

theorem lap_aux_cos (a x : ℝ) :
    2 * cos a - cos (a + 2 * x) - cos (a - 2 * x) = 4 * sin x ^ 2 * cos a := by
  rw [Real.cos_add, Real.cos_sub, Real.sin_two_mul, Real.cos_two_mul]
  have hx := Real.sin_sq_add_cos_sq x
  linear_combination (-4 * cos a) * hx

theorem lap_sinMuster (N : ℕ) (hN : (N : ℝ) ≠ 0) (j : ℕ) (s i : ℤ) :
    lap (sinMuster N j s) i = (4 * sin (π * j / N) ^ 2) * sinMuster N j s i := by
  unfold lap sinMuster
  have e1 : 2 * π * j * (((i + 1 : ℤ) : ℝ) - s) / N
      = 2 * π * j * ((i : ℝ) - s) / N + 2 * (π * j / N) := by
    push_cast; ring
  have e2 : 2 * π * j * (((i - 1 : ℤ) : ℝ) - s) / N
      = 2 * π * j * ((i : ℝ) - s) / N - 2 * (π * j / N) := by
    push_cast; ring
  rw [e1, e2]
  exact lap_aux_sin _ _

theorem lap_cosMuster (N : ℕ) (hN : (N : ℝ) ≠ 0) (j : ℕ) (s i : ℤ) :
    lap (cosMuster N j s) i = (4 * sin (π * j / N) ^ 2) * cosMuster N j s i := by
  unfold lap cosMuster
  have e1 : 2 * π * j * (((i + 1 : ℤ) : ℝ) - s) / N
      = 2 * π * j * ((i : ℝ) - s) / N + 2 * (π * j / N) := by
    push_cast; ring
  have e2 : 2 * π * j * (((i - 1 : ℤ) : ℝ) - s) / N
      = 2 * π * j * ((i : ℝ) - s) / N - 2 * (π * j / N) := by
    push_cast; ring
  rw [e1, e2]
  exact lap_aux_cos _ _

/-- DE: Das Sinus-Muster hat an der Stelle s den Wert 0.
EN: The sine pattern is 0 at site s. -/
theorem sinMuster_bei_s (N j : ℕ) (s : ℤ) : sinMuster N j s s = 0 := by
  unfold sinMuster
  simp

/-- DE: Das Sinus-Muster hat auch bei s + N/2 den Wert 0 (N = 2m).
EN: The sine pattern is also 0 at s + N/2 (N = 2m). -/
theorem sinMuster_gegenueber (m j : ℕ) (hm : 0 < m) (s : ℤ) :
    sinMuster (2 * m) j s (s + m) = 0 := by
  unfold sinMuster
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : 2 * π * j * (((s + m : ℤ) : ℝ) - s) / ((2 * m : ℕ) : ℝ) = (j : ℝ) * π := by
    push_cast
    field_simp
    ring
  rw [h]
  exact Real.sin_nat_mul_pi j

/-- DE: Mit Halt bleibt das Sinus-Muster ein Eigenvektor mit demselben Eigenwert.
EN: With the hold the sine pattern remains an eigenvector with the same eigenvalue. -/
theorem halt_sinMuster (N : ℕ) (hN : (N : ℝ) ≠ 0) (j : ℕ) (κ : ℝ) (s i : ℤ) :
    halt κ s (sinMuster N j s) i = (4 * sin (π * j / N) ^ 2) * sinMuster N j s i := by
  unfold halt
  rw [lap_sinMuster N hN j s i]
  by_cases h : i = s
  · subst h
    simp [sinMuster_bei_s]
  · simp [h]

/-- DE: Mit Halt ist das Kosinus-Muster kein Eigenvektor mit diesem Eigenwert (κ ≠ 0).
EN: With the hold the cosine pattern is not an eigenvector for this eigenvalue (κ ≠ 0). -/
theorem halt_cosMuster_verschiebt (N : ℕ) (hN : (N : ℝ) ≠ 0) (j : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (s : ℤ) :
    halt κ s (cosMuster N j s) s ≠ (4 * sin (π * j / N) ^ 2) * cosMuster N j s s := by
  unfold halt
  rw [lap_cosMuster N hN j s s]
  have h1 : cosMuster N j s s = 1 := by
    unfold cosMuster
    simp
  simp [h1, hκ]

/-- DE: Der Ring allein hat den Nullmodus: L(1) = 0. EN: The ring alone has the null mode: L(1) = 0. -/
theorem lap_konstant (i : ℤ) : lap (fun _ => (1 : ℝ)) i = 0 := by
  unfold lap
  norm_num

/-- DE: Mit Halt κ > 0 an s ist (L + Halt)(1) an der Stelle s gleich κ, also nicht 0.
EN: With hold κ > 0 at s, (L + hold)(1) at site s equals κ, not 0. -/
theorem halt_konstant (κ : ℝ) (s : ℤ) : halt κ s (fun _ => (1 : ℝ)) s = κ := by
  unfold halt lap
  simp <;> norm_num

end Architektur
