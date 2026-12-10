import Mathlib

/-!
# S1 Winkel / Angle

DE: Der Winkel θ mit cos θ = −1/4 und seine Abhängigkeit vom Knotenhalt w.
EN: The angle θ with cos θ = −1/4 and its dependence on the node hold w.
-/

open Real

namespace Architektur

/-- DE: θ = arccos(−1/4). EN: θ = arccos(−1/4). -/
noncomputable def theta : ℝ := arccos (-1 / 4)

/-- DE: cos θ = −1/4. EN: cos θ = −1/4. -/
theorem cos_theta : cos theta = -1 / 4 := by
  unfold theta
  exact Real.cos_arccos (by norm_num) (by norm_num)

/-- DE: Der Ring mit n = 4: cos θ = 1 − (n²−1)/(3n) = −1/4.
EN: The ring with n = 4: cos θ = 1 − (n²−1)/(3n) = −1/4. -/
theorem kosinus_n_vier : 1 - (((4 : ℝ) ^ 2 - 1) / (3 * 4)) = -1 / 4 := by
  norm_num

/-- DE: −1/(2+3−1) = −1/4. EN: −1/(2+3−1) = −1/4. -/
theorem kosinus_zwei_drei : -1 / ((2 : ℝ) + 3 - 1) = -1 / 4 := by
  norm_num

/-- DE: cos(2π/3) = −1/2. EN: cos(2π/3) = −1/2. -/
theorem cos_hundertzwanzig : cos (2 * π / 3) = -1 / 2 := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- DE: Mittel aus cos 90° und cos 120° ist −1/4.
EN: The mean of cos 90° and cos 120° is −1/4. -/
theorem mittel_neunzig_hundertzwanzig :
    (cos (π / 2) + cos (2 * π / 3)) / 2 = -1 / 4 := by
  rw [Real.cos_pi_div_two, cos_hundertzwanzig]
  norm_num

/-- DE: cos ϑ(w) = (w − 2)/(w + 3). EN: cos ϑ(w) = (w − 2)/(w + 3). -/
noncomputable def kos (w : ℝ) : ℝ := (w - 2) / (w + 3)

/-- DE: Winkel in Abhängigkeit von w. EN: Angle as a function of w. -/
noncomputable def thetaW (w : ℝ) : ℝ := arccos (kos w)

/-- DE: Bei w = 1 ist cos ϑ = −1/4. EN: At w = 1, cos ϑ = −1/4. -/
theorem kos_eins : kos 1 = -1 / 4 := by
  unfold kos
  norm_num

/-- DE: Bei w = 1 ist ϑ = θ. EN: At w = 1, ϑ = θ. -/
theorem thetaW_eins : thetaW 1 = theta := by
  unfold thetaW theta
  rw [kos_eins]

/-- DE: Ableitung von (w−2)/(w+3) bei w = 1 ist 5/16.
EN: The derivative of (w−2)/(w+3) at w = 1 is 5/16. -/
theorem hasDerivAt_kos : HasDerivAt kos (5 / 16) 1 := by
  have hn : HasDerivAt (fun w : ℝ => w - 2) 1 1 := (hasDerivAt_id (1 : ℝ)).sub_const 2
  have hd : HasDerivAt (fun w : ℝ => w + 3) 1 1 := (hasDerivAt_id (1 : ℝ)).add_const 3
  have h := hn.div hd (by norm_num)
  have h' : HasDerivAt (fun w : ℝ => (w - 2) / (w + 3))
      ((1 * (1 + 3) - (1 - 2) * 1) / (1 + 3) ^ 2) 1 := h
  have e : ((1 : ℝ) * (1 + 3) - (1 - 2) * 1) / (1 + 3) ^ 2 = 5 / 16 := by norm_num
  rw [e] at h'
  exact h'

/-- DE: dϑ/dw bei w = 1 ist −5/(4·√15) (exakt). Im Gradmaß: mal 180/π.
EN: dϑ/dw at w = 1 equals −5/(4·√15) (exact). In degrees: times 180/π. -/
theorem ableitung_thetaW : HasDerivAt thetaW (-(5 / (4 * √15))) 1 := by
  have hx : kos 1 = -1 / 4 := kos_eins
  have h1 : kos 1 ≠ -1 := by rw [hx]; norm_num
  have h2 : kos 1 ≠ 1 := by rw [hx]; norm_num
  have ha := Real.hasDerivAt_arccos h1 h2
  have hc := ha.comp (1 : ℝ) hasDerivAt_kos
  have hs : √(1 - kos 1 ^ 2) = √15 / 4 := by
    rw [hx]
    have h15 : (0 : ℝ) < √15 := Real.sqrt_pos.mpr (by norm_num)
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
    nlinarith [this]
  have h15 : (0 : ℝ) < √15 := Real.sqrt_pos.mpr (by norm_num)
  have e : -(1 / √(1 - kos 1 ^ 2)) * (5 / 16) = -(5 / (4 * √15)) := by
    have hne : √15 ≠ 0 := ne_of_gt h15
    rw [hs]
    field_simp <;> norm_num
  rw [e] at hc
  exact hc

/-- DE: 5/(4·√15) = √15/12. EN: 5/(4·√15) = √15/12. -/
theorem fuenf_viertel : 5 / (4 * √15) = √15 / 12 := by
  have h15 : (0 : ℝ) < √15 := Real.sqrt_pos.mpr (by norm_num)
  have hne : √15 ≠ 0 := ne_of_gt h15
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  field_simp
  nlinarith [h]

end Architektur
