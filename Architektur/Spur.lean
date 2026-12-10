import Mathlib
import Architektur.DieSechsunddreissig
import Architektur.Knoten

/-!
# S3 Spur / Trace

DE: Für den Ring mit N Stellen und den Eigenwerten λ_j = 4 sin²(π j/N) gilt
Σ_{j=1}^{N-1} 1/λ_j = (N² − 1)/12. Für N = 36 ist das 1295/12.
EN: For the ring with N sites and eigenvalues λ_j = 4 sin²(π j/N),
Σ_{j=1}^{N-1} 1/λ_j = (N² − 1)/12. For N = 36 this is 1295/12.
-/

open Real Finset

namespace Architektur

theorem F_id (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ k ∈ range n, (k : ℂ) * z ^ k
      = ((n : ℂ) - 1) * z ^ n - ∑ m ∈ range n, z ^ m + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem F_wert (z : ℂ) (N : ℕ) (h1 : z ≠ 1) (hN : z ^ N = 1) :
    (z - 1) * ∑ k ∈ range N, (k : ℂ) * z ^ k = N := by
  rw [F_id, hN, geom_sum_eq h1, hN]
  simp

theorem orth (N : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω N) (k l : ℕ) (hk : k < N) (hl : l < N) :
    ∑ j ∈ range N, (ω ^ k * (ω ^ l)⁻¹) ^ j = if k = l then (N : ℂ) else 0 := by
  have hN0 : N ≠ 0 := by omega
  have hω0 : ω ≠ 0 := hω.ne_zero hN0
  by_cases h : k = l
  · subst h
    have h1 : ω ^ k * (ω ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hω0)
    simp [h1]
  · have hne : ω ^ k * (ω ^ l)⁻¹ ≠ 1 := by
      intro h1
      exact h (hω.pow_inj hk hl ((mul_inv_eq_one₀ (pow_ne_zero l hω0)).mp h1))
    have e1 : (ω ^ k) ^ N = 1 := by
      rw [← pow_mul, mul_comm k N, pow_mul, hω.pow_eq_one, one_pow]
    have e2 : (ω ^ l) ^ N = 1 := by
      rw [← pow_mul, mul_comm l N, pow_mul, hω.pow_eq_one, one_pow]
    have hpow : (ω ^ k * (ω ^ l)⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, e1, e2]
      simp
    rw [geom_sum_eq hne, hpow]
    simp [h]

theorem parseval (N : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω N) :
    ∑ j ∈ range N, ((∑ k ∈ range N, (k : ℂ) * (ω ^ j) ^ k) *
                    (∑ l ∈ range N, (l : ℂ) * ((ω ^ j)⁻¹) ^ l))
      = N * ∑ k ∈ range N, (k : ℂ) ^ 2 := by
  have step : ∀ j ∈ range N, ((∑ k ∈ range N, (k : ℂ) * (ω ^ j) ^ k) *
                    (∑ l ∈ range N, (l : ℂ) * ((ω ^ j)⁻¹) ^ l))
      = ∑ k ∈ range N, ∑ l ∈ range N, (k : ℂ) * l * (ω ^ k * (ω ^ l)⁻¹) ^ j := by
    intro j _
    rw [sum_mul_sum]
    refine sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => ?_))
    have h3 : (ω ^ j) ^ k * ((ω ^ j)⁻¹) ^ l = (ω ^ k * (ω ^ l)⁻¹) ^ j := by
      rw [mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm j k, mul_comm j l]
    calc (k : ℂ) * (ω ^ j) ^ k * ((l : ℂ) * ((ω ^ j)⁻¹) ^ l)
        = (k : ℂ) * l * ((ω ^ j) ^ k * ((ω ^ j)⁻¹) ^ l) := by ring
      _ = _ := by rw [h3]
  calc ∑ j ∈ range N, ((∑ k ∈ range N, (k : ℂ) * (ω ^ j) ^ k) *
                    (∑ l ∈ range N, (l : ℂ) * ((ω ^ j)⁻¹) ^ l))
      = ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
          (k : ℂ) * l * (ω ^ k * (ω ^ l)⁻¹) ^ j := sum_congr rfl step
    _ = ∑ k ∈ range N, ∑ l ∈ range N, ∑ j ∈ range N,
          (k : ℂ) * l * (ω ^ k * (ω ^ l)⁻¹) ^ j := by
        rw [sum_comm]
        exact sum_congr rfl (fun k _ => sum_comm)
    _ = ∑ k ∈ range N, ∑ l ∈ range N, (k : ℂ) * l * (if k = l then (N : ℂ) else 0) := by
        refine sum_congr rfl (fun k hk => sum_congr rfl (fun l hl => ?_))
        rw [← mul_sum, orth N ω hω k l (mem_range.mp hk) (mem_range.mp hl)]
    _ = ∑ k ∈ range N, (N : ℂ) * (k : ℂ) ^ 2 := by
        refine sum_congr rfl (fun k hk => ?_)
        rw [Finset.sum_eq_single k]
        · rw [if_pos rfl]; ring
        · intro l _ hl
          rw [if_neg (Ne.symm hl)]
          simp
        · intro hk'
          exact absurd hk hk'
    _ = N * ∑ k ∈ range N, (k : ℂ) ^ 2 := by rw [mul_sum]

theorem summe_eins (n : ℕ) : ∑ k ∈ range n, (k : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem summe_quadrat (n : ℕ) :
    ∑ k ∈ range n, (k : ℂ) ^ 2 = ((n : ℂ) - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

set_option maxHeartbeats 1000000 in
/-- DE: (z − 1)(z⁻¹ − 1) = λ_j für z = e^{2π i j/N}. -/
theorem kette_lam (N j : ℕ) (hN : N ≠ 0) :
    (Complex.exp (2 * π * Complex.I / N) ^ j - 1) *
      ((Complex.exp (2 * π * Complex.I / N) ^ j)⁻¹ - 1) = ((lam N (j : ℝ) : ℝ) : ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  set θ : ℝ := 2 * π * j / N with hθ
  have hz : Complex.exp (2 * π * Complex.I / N) ^ j = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    rw [hθ]
    push_cast
    ring
  rw [hz, ← Complex.exp_neg]
  have e1 := Complex.exp_mul_I (θ : ℂ)
  have e2 := Complex.exp_mul_I (-(θ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg, neg_mul] at e2
  have hm : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hc : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))
      = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [e1, e2]
    push_cast
    ring
  have h4 : (Complex.exp ((θ : ℂ) * Complex.I) - 1) *
        (Complex.exp (-((θ : ℂ) * Complex.I)) - 1)
      = ((2 - 2 * Real.cos θ : ℝ) : ℂ) := by
    have : (Complex.exp ((θ : ℂ) * Complex.I) - 1) *
        (Complex.exp (-((θ : ℂ) * Complex.I)) - 1)
        = 2 - (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) := by
      linear_combination hm
    rw [this, hc]
    push_cast
    ring
  rw [h4]
  congr 1
  unfold lam
  rw [zwei_minus_zwei_cos θ, hθ]
  congr 2
  ring

theorem spur (N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Ico 1 N, 1 / lam N (j : ℝ) = ((N : ℝ) ^ 2 - 1) / 12 := by
  have hN0 : N ≠ 0 := by omega
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  set ω : ℂ := Complex.exp (2 * π * Complex.I / N) with hωdef
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN0
  have hω0 : ω ≠ 0 := hω.ne_zero hN0
  -- Einzelterm für 1 ≤ j < N
  have term : ∀ j ∈ Ico 1 N,
      (∑ k ∈ range N, (k : ℂ) * (ω ^ j) ^ k) * (∑ l ∈ range N, (l : ℂ) * ((ω ^ j)⁻¹) ^ l)
        = (N : ℂ) ^ 2 * ((1 / lam N (j : ℝ) : ℝ) : ℂ) := by
    intro j hj
    rw [mem_Ico] at hj
    have hz1 : ω ^ j ≠ 1 := by
      intro h
      have := (hω.pow_eq_one_iff_dvd j).mp h
      have := Nat.le_of_dvd (by omega) this
      omega
    have hzN : (ω ^ j) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hz2 : (ω ^ j)⁻¹ ≠ 1 := by
      intro h
      exact hz1 (inv_eq_one.mp h)
    have hzN2 : ((ω ^ j)⁻¹) ^ N = 1 := by
      rw [inv_pow, hzN]; simp
    have hA := F_wert _ N hz1 hzN
    have hB := F_wert _ N hz2 hzN2
    have hP := kette_lam N j hN0
    have hlam : lam N (j : ℝ) ≠ 0 := by
      unfold lam
      have hpos : 0 < sin (π * (j : ℝ) / N) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have : (0 : ℝ) < j := by exact_mod_cast hj.1
          have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
          positivity
        · have hjN : (j : ℝ) < N := by exact_mod_cast hj.2
          have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
          rw [div_lt_iff₀ this]
          nlinarith [Real.pi_pos]
      positivity
    have hlamC : ((lam N (j : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlam
    have key : ((∑ k ∈ range N, (k : ℂ) * (ω ^ j) ^ k) *
          (∑ l ∈ range N, (l : ℂ) * ((ω ^ j)⁻¹) ^ l)) * ((lam N (j : ℝ) : ℝ) : ℂ)
        = (N : ℂ) ^ 2 := by
      rw [← hP]
      calc ((∑ k ∈ range N, (k : ℂ) * (ω ^ j) ^ k) *
            (∑ l ∈ range N, (l : ℂ) * ((ω ^ j)⁻¹) ^ l)) * ((ω ^ j - 1) * ((ω ^ j)⁻¹ - 1))
          = ((ω ^ j - 1) * ∑ k ∈ range N, (k : ℂ) * (ω ^ j) ^ k) *
            (((ω ^ j)⁻¹ - 1) * ∑ l ∈ range N, (l : ℂ) * ((ω ^ j)⁻¹) ^ l) := by ring
        _ = (N : ℂ) * N := by rw [hA, hB]
        _ = (N : ℂ) ^ 2 := by ring
    push_cast
    rw [one_div, ← div_eq_mul_inv, eq_div_iff hlamC]
    exact key
  have hsplit : ∀ f : ℕ → ℂ, ∑ j ∈ range N, f j = f 0 + ∑ j ∈ Ico 1 N, f j := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hsum := parseval N ω hω
  rw [summe_quadrat, hsplit] at hsum
  have h0 : (∑ k ∈ range N, (k : ℂ) * (ω ^ 0) ^ k) * (∑ l ∈ range N, (l : ℂ) * ((ω ^ 0)⁻¹) ^ l)
      = ((N : ℂ) * ((N : ℂ) - 1) / 2) ^ 2 := by
    simp only [pow_zero, inv_one, one_pow, mul_one]
    rw [summe_eins]
    ring
  rw [h0, sum_congr rfl term, ← mul_sum] at hsum
  have hc : ∑ j ∈ Ico 1 N, ((1 / lam N (j : ℝ) : ℝ) : ℂ)
      = ((∑ j ∈ Ico 1 N, 1 / lam N (j : ℝ) : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
  rw [hc] at hsum
  generalize (∑ j ∈ Ico 1 N, 1 / lam N (j : ℝ)) = S at hsum ⊢
  apply Complex.ofReal_injective
  push_cast
  apply mul_left_cancel₀ (pow_ne_zero 2 hN')
  linear_combination hsum

theorem spur_36 : ∑ j ∈ Ico (1 : ℕ) 36, 1 / lam 36 (j : ℝ) = 1295 / 12 := by
  rw [spur 36 (by norm_num)]
  norm_num

end Architektur
