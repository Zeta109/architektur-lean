import Mathlib

/-!
# S5 Einrastbedingung / Locking condition

DE: Zwei Schichten über ZMod N: Struktur θ_i mit Ring-Kopplung K, Halt −κ·sin θ_0 an der
Stelle 0, und Schicht φ_i mit Verstimmung δ_i und Kopplung g zur Struktur. Ist der Zustand
stationär, dann gilt Σ δ_i = κ·sin θ_0, also Σ δ_i ≤ κ.
EN: Two layers over ZMod N: structure θ_i with ring coupling K, hold −κ·sin θ_0 at site 0,
and layer φ_i with detuning δ_i and coupling g to the structure. If the state is stationary,
then Σ δ_i = κ·sin θ_0, hence Σ δ_i ≤ κ.
-/

open Real

namespace Architektur

variable {N : ℕ} [NeZero N]

/-- DE: Änderungsrate der Struktur. EN: Rate of change of the structure. -/
noncomputable def thetaRate (K κ g : ℝ) (θ φ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  K * (sin (θ (i + 1) - θ i) + sin (θ (i - 1) - θ i))
    - (if i = 0 then κ * sin (θ 0) else 0)
    + g * sin (φ i - θ i)

/-- DE: Änderungsrate der zweiten Schicht. EN: Rate of change of the second layer. -/
noncomputable def phiRate (g : ℝ) (δ : ZMod N → ℝ) (θ φ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  δ i + g * sin (θ i - φ i)

/-- DE: Die Ring-Terme heben sich auf. EN: The ring terms cancel. -/
theorem ring_summe (θ : ZMod N → ℝ) :
    ∑ i : ZMod N, (sin (θ (i + 1) - θ i) + sin (θ (i - 1) - θ i)) = 0 := by
  rw [Finset.sum_add_distrib]
  have h := (Equiv.addRight (1 : ZMod N)).sum_comp (fun i => sin (θ (i - 1) - θ i))
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
  have h0 : ∀ i : ZMod N, sin (θ (i + 1) - θ i) + sin (θ i - θ (i + 1)) = 0 := by
    intro i
    have : θ i - θ (i + 1) = -(θ (i + 1) - θ i) := by ring
    rw [this, Real.sin_neg]
    ring
  have h1 : ∑ i : ZMod N, (sin (θ (i + 1) - θ i) + sin (θ i - θ (i + 1))) = 0 :=
    Finset.sum_eq_zero (fun i _ => h0 i)
  rw [Finset.sum_add_distrib] at h1
  linarith [h, h1]

/-- DE: Die Kopplungs-Terme zwischen den Schichten heben sich auf.
EN: The coupling terms between the layers cancel. -/
theorem schicht_summe (θ φ : ZMod N → ℝ) :
    ∑ i : ZMod N, (sin (φ i - θ i) + sin (θ i - φ i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have : θ i - φ i = -(φ i - θ i) := by ring
  rw [this, Real.sin_neg]
  ring

/-- DE: Ist der Zustand stationär, dann ist Σ δ_i = κ·sin θ_0.
EN: If the state is stationary, then Σ δ_i = κ·sin θ_0. -/
theorem stationaer_summe (K κ g : ℝ) (δ θ φ : ZMod N → ℝ)
    (h1 : ∀ i, thetaRate K κ g θ φ i = 0) (h2 : ∀ i, phiRate g δ θ φ i = 0) :
    ∑ i : ZMod N, δ i = κ * sin (θ 0) := by
  have hsum : ∑ i : ZMod N, (thetaRate K κ g θ φ i + phiRate g δ θ φ i) = 0 :=
    Finset.sum_eq_zero (fun i _ => by simp [h1 i, h2 i])
  have hite : ∑ i : ZMod N, (if i = 0 then κ * sin (θ 0) else 0) = κ * sin (θ 0) := by
    simp
  have hexp : ∑ i : ZMod N, (thetaRate K κ g θ φ i + phiRate g δ θ φ i)
      = K * (∑ i : ZMod N, (sin (θ (i + 1) - θ i) + sin (θ (i - 1) - θ i)))
        - ∑ i : ZMod N, (if i = 0 then κ * sin (θ 0) else 0)
        + g * (∑ i : ZMod N, (sin (φ i - θ i) + sin (θ i - φ i)))
        + ∑ i : ZMod N, δ i := by
    simp only [thetaRate, phiRate, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexp, ring_summe θ, schicht_summe θ φ, hite] at hsum
  linarith [hsum]

/-- DE: Folgerung: Ist |sin θ_0| ≤ 1 und κ ≥ 0, dann gilt Σ δ_i ≤ κ.
EN: Consequence: if |sin θ_0| ≤ 1 and κ ≥ 0, then Σ δ_i ≤ κ. -/
theorem stationaer_schranke (K κ g : ℝ) (hκ : 0 ≤ κ) (δ θ φ : ZMod N → ℝ)
    (h1 : ∀ i, thetaRate K κ g θ φ i = 0) (h2 : ∀ i, phiRate g δ θ φ i = 0) :
    ∑ i : ZMod N, δ i ≤ κ := by
  rw [stationaer_summe K κ g δ θ φ h1 h2]
  have := Real.sin_le_one (θ 0)
  nlinarith [this]

/-- DE: Der Fall N = 36. EN: The case N = 36. -/
theorem stationaer_summe_36 (K κ g : ℝ) (δ θ φ : ZMod 36 → ℝ)
    (h1 : ∀ i, thetaRate K κ g θ φ i = 0) (h2 : ∀ i, phiRate g δ θ φ i = 0) :
    ∑ i : ZMod 36, δ i = κ * sin (θ 0) :=
  stationaer_summe K κ g δ θ φ h1 h2

end Architektur
