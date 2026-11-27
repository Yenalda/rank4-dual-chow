import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OneLongLine

theorem ordinary_plane (m t k : ℝ) (ht : 0 ≤ t) (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hkt : k ≤ t + 1) :
    0 ≤ (m * t + t * (t - 1) / 2) * (k - 1) - t * (k * (k - 1) / 2) := by
  have bound : 0 ≤ 2 * m + t - 1 - k := by linarith
  have product := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hk)) bound
  nlinarith only [product]

theorem plane_with_line (m t s : ℝ) (ht : 0 ≤ t) (hm : 1 ≤ m)
    (hs : 0 ≤ s) (hst : s ≤ t - 1) :
    0 ≤ (m * t + t * (t - 1) / 2) * (s + 1) -
      t * (1 + m * s + s * (s - 1) / 2) := by
  have hm' := mul_nonneg ht (sub_nonneg.mpr hm)
  have hs' := mul_nonneg ht hs
  have bound : 0 ≤ t - 1 - s := by linarith
  have hs'' : 0 ≤ s + 1 := by linarith
  have product := mul_nonneg (mul_nonneg ht hs'') bound
  nlinarith only [hm', hs', product]

theorem gap (n h b j m t p C : ℝ) (he : 0 < C - t)
    (hpoints : 3 * n ≤ b) (hplanes : 3 * h ≤ b)
    (hlocal : 0 ≤ C * (b - h - (m - 2) * p) - t * j) :
    (j - b + h + (m - 2) * p - (C - t)) * C <
      (j + b - 2 * h - (C + 1) - n + 2) * (C - t) := by
  have incidence : 0 < b - 2 * h - n + 1 := by linarith
  calc
    (j - b + h + (m - 2) * p - (C - t)) * C =
        (j + b - 2 * h - (C + 1) - n + 2) * (C - t) -
          ((C - t) * (b - 2 * h - n + 1) + (C * (b - h - (m - 2) * p) - t * j)) := by ring
    _ < (j + b - 2 * h - (C + 1) - n + 2) * (C - t) := by
      linarith only [mul_pos he incidence, hlocal]

end OneLongLine
