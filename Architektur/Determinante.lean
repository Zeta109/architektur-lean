import Mathlib

/-!
# S16 Determinante mit einem Gewicht / Determinant with one weight

DE: Ring 36, Knoten 36 gehalten, 35 freie Knoten. Bewiesen: det L = 36 (Zerlegung L = Lw · D · Lwᵀ
mit D_i = (i+2)/(i+1), Produkt 36), L · G = 1 mit G(i,j) = min(i,j)(36 − max(i,j))/36, und für jedes
Gewicht a auf dem Knoten d: det(L + a e_d e_dᵀ) = 36 · (1 + a · R(d)), R(d) = d(36 − d)/36.
EN: Ring 36, node 36 held, 35 free nodes. Proved: det L = 36 (factorisation L = Lw · D · Lwᵀ with
D_i = (i+2)/(i+1), product 36), L · G = 1, and for any weight a on node d:
det(L + a e_d e_dᵀ) = 36 · (1 + a · R(d)), R(d) = d(36 − d)/36.
-/

open Matrix
namespace Architektur

/-- Ring mit gehaltener Null: Diagonale 2, Nachbarn −1, 35 freie Knoten. -/
def Lf (i j : Fin 35) : ℚ :=
  if i = j then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0

def Lq : Matrix (Fin 35) (Fin 35) ℚ := Matrix.of Lf

/-- Greensche Funktion: min(i,j)(36 − max(i,j))/36 (Knotennummern ab 1). -/
def Gq : Matrix (Fin 35) (Fin 35) ℚ := Matrix.of fun i j =>
  ((min (i.val+1) (j.val+1) * (36 - max (i.val+1) (j.val+1)) : ℕ) : ℚ) / 36

theorem Lq_mul_Gq : Lq * Gq = 1 := by
  have h : ∀ i j : Fin 35, (Lq * Gq) i j = (1 : Matrix (Fin 35) (Fin 35) ℚ) i j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    revert i j
    decide +kernel
  ext i j
  exact h i j

/-- unteres Dreieck der LDL-Zerlegung -/
def Lwf (i j : Fin 35) : ℚ :=
  if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -(((i : ℕ) : ℚ)) / (((i : ℕ) : ℚ) + 1) else 0

def Lw : Matrix (Fin 35) (Fin 35) ℚ := Matrix.of Lwf

def Dd : Fin 35 → ℚ := fun i => (((i : ℕ) : ℚ) + 2) / (((i : ℕ) : ℚ) + 1)

theorem mitte : Matrix.diagonal Dd * Lwᵀ = Matrix.of fun i j => Dd i * Lw j i := by
  ext i j
  simp [Matrix.diagonal_mul]

theorem zerl_eintrag : ∀ i j : Fin 35,
    Lf i j = ∑ k : Fin 35, Lwf i k * (Dd k * Lwf j k) := by
  decide +kernel

theorem Lq_zerlegt : Lq = Lw * (Matrix.diagonal Dd * Lwᵀ) := by
  rw [mitte]
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact zerl_eintrag i j

theorem Lw_det : Lw.det = 1 := by
  have h : Lw.BlockTriangular OrderDual.toDual := by
    intro i j hij
    show Lwf i j = 0
    have : (i : ℕ) < (j : ℕ) := by
      have := hij
      simpa [OrderDual.toDual_lt_toDual] using this
    have h1 : i ≠ j := by intro e; rw [e] at this; exact lt_irrefl _ this
    have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    simp [Lwf, h1, h2]
  rw [Matrix.det_of_lowerTriangular Lw h]
  simp [Lw, Lwf]

theorem Dd_prod : ∏ i : Fin 35, Dd i = 36 := by
  unfold Dd
  decide +kernel

theorem Lq_det : Lq.det = 36 := by
  rw [Lq_zerlegt, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Lw_det, Dd_prod]
  norm_num


/-- Widerstand zur Null: R(d) = d (36 − d)/36 (Knotennummer d + 1 ab 1). -/
theorem Gq_diag : ∀ d : Fin 35,
    Gq d d = ((((d : ℕ) + 1) * (35 - (d : ℕ)) : ℕ) : ℚ) / 36 := by
  have h : ∀ d : Fin 35,
      ((min (d.val+1) (d.val+1) * (36 - max (d.val+1) (d.val+1)) : ℕ) : ℚ) / 36
        = ((((d : ℕ) + 1) * (35 - (d : ℕ)) : ℕ) : ℚ) / 36 := by
    decide +kernel
  intro d
  exact h d

/-- Matrix-Determinanten-Lemma für ein Gewicht a auf dem Knoten d. -/
theorem det_gewicht (a : ℚ) (d : Fin 35) :
    (Lq + Matrix.of (fun i j => if i = d ∧ j = d then a else 0)).det
      = 36 * (1 + a * Gq d d) := by
  have hU : IsUnit Lq.det := by
    rw [Lq_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hinv : Lq⁻¹ = Gq := Matrix.inv_eq_right_inv Lq_mul_Gq
  have hmat : (Matrix.of (fun i j => if i = d ∧ j = d then a else 0) : Matrix (Fin 35) (Fin 35) ℚ)
      = Matrix.replicateCol Unit (fun i => if i = d then a else 0)
        * Matrix.replicateRow Unit (fun j => if j = d then (1 : ℚ) else 0) := by
    ext i j
    simp [Matrix.mul_apply]
    split_ifs <;> simp_all
  rw [hmat, Matrix.det_add_replicateCol_mul_replicateRow hU, Lq_det, hinv, Matrix.det_unique]
  simp [Matrix.mul_apply, Finset.sum_ite_eq]
  ring

end Architektur
