import Mathlib

/-!
# S17 Produkt der Eigenwerte / Product of the eigenvalues

DE: λ_m = 4 sin²(π m/36). Bewiesen: Π_{m=1}^{35} 2 sin(π m/36) = 36 (aus den Einheitswurzeln),
daraus Πλ_m = 1296 über m = 1…35, Πλ_m = 18 über m = 1…17 und Πλ_m = 72 über m = 18…35.
EN: λ_m = 4 sin²(π m/36). Proved: Π_{m=1}^{35} 2 sin(π m/36) = 36 (from roots of unity), hence
Πλ_m = 1296 over m = 1…35, Πλ_m = 18 over m = 1…17 and Πλ_m = 72 over m = 18…35.
-/

open Finset Complex

namespace Architektur

/-- DE: Sehne 2 sin(π m/36). EN: chord 2 sin(π m/36). -/
noncomputable def sf (m : ℕ) : ℝ := 2 * Real.sin (Real.pi * m / 36)

theorem sf_pos (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 35) : 0 < sf m := by
  unfold sf
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have hm2 : (m : ℝ) ≤ 35 := by exact_mod_cast h2
  have : 0 < Real.sin (Real.pi * m / 36) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · nlinarith [Real.pi_pos]
  linarith

/-- DE: Spiegelung sf (36 − m) = sf m. EN: mirror. -/
theorem sf_spiegel (m : ℕ) (h : m ≤ 36) : sf (36 - m) = sf m := by
  unfold sf
  rw [Nat.cast_sub h, Nat.cast_ofNat]
  have : Real.pi * (36 - (m : ℝ)) / 36 = Real.pi - Real.pi * m / 36 := by ring
  rw [this, Real.sin_pi_sub]

theorem sf_achtzehn : sf 18 = 2 := by
  unfold sf
  have : Real.pi * ((18 : ℕ) : ℝ) / 36 = Real.pi / 2 := by push_cast; ring
  rw [this, Real.sin_pi_div_two]; norm_num

/-- DE: Betrag der Einheitswurzel-Differenz. EN: norm of the root-of-unity difference. -/
theorem norm_eins_sub (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 35) :
    ‖(1 : ℂ) - (Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ))) ^ k‖ = sf k := by
  have e : (Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ))) ^ k
      = Complex.exp (Complex.I * ((2 * Real.pi * k / 36 : ℝ) : ℂ)) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
  have : 2 * Real.pi * k / 36 / 2 = Real.pi * k / 36 := by ring
  rw [this, Real.norm_eq_abs, abs_of_pos (by have := sf_pos k h1 h2; unfold sf at this; linarith)]
  rfl

/-- DE: Das Produkt der 35 Sehnen ist 36. EN: the product of the 35 chords is 36. -/
theorem prod_sf : ∏ k ∈ range 35, sf (k + 1) = 36 := by
  have hμ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ))) (35 + 1) :=
    Complex.isPrimitiveRoot_exp 36 (by norm_num)
  have h := hμ.prod_one_sub_pow_eq_order
  have h2 : ‖∏ k ∈ range 35, ((1 : ℂ) - (Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ))) ^ (k + 1))‖
      = 36 := by
    rw [h]; norm_num
  rw [norm_prod] at h2
  rw [← h2]
  apply Finset.prod_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  exact (norm_eins_sub (k + 1) (by omega) (by omega)).symm


/-- DE: Untere Hälfte A = Π_{m=1}^{17} sf m. EN: lower half. -/
noncomputable def A : ℝ := ∏ k ∈ range 17, sf (k + 1)

/-- DE: Spiegelung der oberen Hälfte auf die untere. EN: upper half equals lower half. -/
theorem obere_gleich : ∏ x ∈ range 17, sf (19 + x) = A := by
  unfold A
  rw [← Finset.prod_range_reflect (fun k => sf (k + 1)) 17]
  apply Finset.prod_congr rfl
  intro x hx
  rw [Finset.mem_range] at hx
  have h1 : 17 - 1 - x + 1 = 17 - x := by omega
  show sf (19 + x) = sf (17 - 1 - x + 1)
  rw [h1, ← sf_spiegel (17 - x) (by omega)]
  congr 1
  omega

theorem A_quadrat : 2 * A ^ 2 = 36 := by
  have h := prod_sf
  have h1 := Finset.prod_range_add (fun k => sf (k + 1)) 17 18
  have h2 := Finset.prod_range_succ' (fun x => sf (17 + x + 1)) 17
  have e : ∏ k ∈ range 35, sf (k + 1)
      = (∏ k ∈ range 17, sf (k + 1)) * ((∏ x ∈ range 17, sf (19 + x)) * sf 18) := by
    have h3 : ∏ k ∈ range 35, sf (k + 1) = ∏ k ∈ range (17 + 18), sf (k + 1) := rfl
    rw [h3, h1]
    have h4 : ∏ x ∈ range 18, sf (17 + x + 1) = ∏ x ∈ range (17 + 1), sf (17 + x + 1) := rfl
    rw [h4, h2]
    have h5 : ∏ x ∈ range 17, sf (17 + (x + 1) + 1) = ∏ x ∈ range 17, sf (19 + x) := by
      apply Finset.prod_congr rfl
      intro x _
      congr 1
      omega
    rw [h5]
  rw [e, obere_gleich, sf_achtzehn] at h
  unfold A at *
  nlinarith [h]

/-- DE: Πλ_m (m=1…17) = 18, mit λ_m = (2 sin(π m/36))². EN: product over lower half = 18. -/
theorem untere_haelfte : ∏ k ∈ range 17, (sf (k + 1)) ^ 2 = 18 := by
  rw [Finset.prod_pow]
  have := A_quadrat
  unfold A at this
  linarith

/-- DE: Πλ_m (m=18…35) = 72. EN: product over upper half incl. m=18 equals 72. -/
theorem obere_haelfte : (sf 18) ^ 2 * ∏ x ∈ range 17, (sf (19 + x)) ^ 2 = 72 := by
  rw [Finset.prod_pow, obere_gleich, sf_achtzehn]
  have := A_quadrat
  nlinarith [this]

/-- DE: Πλ_m (m=1…35) = 1296. EN: full product. -/
theorem gesamt : ∏ k ∈ range 35, (sf (k + 1)) ^ 2 = 1296 := by
  rw [Finset.prod_pow, prod_sf]; norm_num

end Architektur
