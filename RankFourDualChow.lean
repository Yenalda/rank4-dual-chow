import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RankFourDualChow

/-- The incidence inequalities used in the note imply strict positivity of the
interlacing determinant. The hypotheses are numerical; this theorem does not
formalize matroids or the flag-counting argument. -/
theorem positive_gap {k e c p h m v : ℝ}
    (hk : 1 < k) (he : 0 < e) (hh : 0 ≤ h) (hp : h + 1 ≤ p)
    (hc : e ≤ (k - 1) * c) (hv : (k - 1) * (m * v) ≤ e * (p - 1)) :
    0 < (e + c) * p - e * (h - 1) - m * v := by
  have hk' : 0 < k - 1 := sub_pos.mpr hk
  have hp' : 0 ≤ p := by linarith
  have hp'' : 0 ≤ p - (h - 1) := by linarith
  have hpProduct := mul_nonneg (mul_nonneg hk'.le he.le) hp''
  have hcProduct := mul_le_mul_of_nonneg_right hc hp'
  by_contra! hneg
  have hscaled := mul_nonpos_of_nonneg_of_nonpos hk'.le hneg
  nlinarith only [he, hv, hpProduct, hcProduct, hscaled]

/-- The determinant computed without divisions from the flag counts. -/
theorem determinant_identity (k n e c p h v : ℝ) (hline : e = (k - 1) * c - (n - k)) :
    (v - h + 1 + p) * e - ((k - 1) * v - p) * c =
      (e + c) * p - e * (h - 1) - (n - k) * v := by
  rw [hline]
  ring

/-- Evaluating the augmented gamma polynomial at the zero of the linear gamma
polynomial gives the signed interlacing determinant. -/
theorem evaluate_at_linear_root (a d e c : ℝ) (hd : d ≠ 0) :
    a + (d + e) * (-a / d) + c * (-a / d)^2 =
      a / d^2 * (a * c - d * e) := by
  field_simp; ring

theorem positive_discriminant {a d e c : ℝ} (h : a * c < d * e) :
    0 < (d + e)^2 - 4 * a * c := by
  nlinarith only [sq_nonneg (d - e), h]

end RankFourDualChow
