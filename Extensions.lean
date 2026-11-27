import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LongLineExtensions

theorem gap_identity (n h b j T C d : ℝ) :
    (j + b - 2 * h - (C + 1) - n + 2) * (C - d) -
        (j - b + h + T - (C - d)) * C =
      (C - d) * (b - 2 * h - n + 1) + C * (b - h - T) - d * j := by ring

theorem positive_incidence_term (n h b E : ℝ) (he : 0 < E)
    (hpoint : 3 * n ≤ b) (hplane : 3 * h ≤ b) :
    0 < E * (b - 2 * h - n + 1) := by
  exact mul_pos he (by linarith)

theorem skew_base (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (t + 2 * a) * (3 + (t + a - 1) / 2) ≤
      a + 9 * a * (a + 1) / 2 + 3 * (a + 1) * t + t * (t - 1) / 2 := by
  have h := mul_nonneg ha ht
  nlinarith only [ha, sq_nonneg a, h]

theorem coplanar_origin (m v R c₀ : ℝ) (hm : 1 ≤ m) (hre : 0 ≤ R - (m - 2))
    (hc : m * (v - m) - (R - (m - 2)) ≤ c₀) : m * (v - 2 - R) ≤ c₀ := by
  have product := mul_nonneg (sub_nonneg.mpr hm) hre
  nlinarith only [product, hc]

theorem coplanar_regular_bound (m v t c₀ d₀ : ℝ) (ht : 1 ≤ t)
    (hd : d₀ ≤ v - m) (hmv : m ≤ v) (hc : m * d₀ ≤ c₀) :
    (t + d₀) * (m + (t - 1) / 2) ≤ c₀ + v * t + t * (t - 1) / 2 := by
  have factor := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ht)
  have remaining : 0 ≤ v - m := sub_nonneg.mpr hmv
  have larger : 0 ≤ t + 1 := by linarith
  have remainder := mul_nonneg remaining larger
  nlinarith only [factor, remainder, hc]

theorem coplanar_nonnegative_bundle (C d p J : ℝ) (hd : 0 ≤ d) (he : d < C)
    (hp : 0 ≤ p) (hJ : J ≤ C + 1 + p) :
    0 < C * (d + 1 + p) - d * J := by
  have positive := mul_pos (show 0 < 1 + p by linarith) (sub_pos.mpr he)
  have nonnegative := mul_nonneg hd (sub_nonneg.mpr hJ)
  nlinarith only [positive, nonnegative]

theorem coplanar_negative_line_count (k u q p R J : ℝ) (hu : 1 ≤ u)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hR : u - 1 ≤ R - k)
    (hJ : q + p + u * (R + 2 * q) ≤ J) :
    q - 1 + k * u + u * (u - 1) / 2 ≤ J := by
  have hu₀ : 0 ≤ u := by linarith
  have nonnegative := mul_nonneg hu₀ (sub_nonneg.mpr hR)
  have square := mul_nonneg hu₀ (sub_nonneg.mpr hu)
  have extra := mul_nonneg hu₀ hq
  nlinarith only [nonnegative, square, extra, hp, hJ]

theorem coplanar_negative_bundle (C d u q p J : ℝ) (hC : 0 < C)
    (hd : d ≤ 0) (hu : 0 ≤ u) (hq : 1 ≤ q) (hp : 0 ≤ p) (hJ : C ≤ J) :
    0 < C * (d + 1 + u * (q - 1) + p) - d * J := by
  have product := mul_nonneg hu (sub_nonneg.mpr hq)
  have positive := mul_pos hC (show 0 < 1 + u * (q - 1) + p by linarith)
  have nonnegative := mul_nonneg (neg_nonneg.mpr hd) (sub_nonneg.mpr hJ)
  nlinarith only [positive, nonnegative]

end LongLineExtensions
