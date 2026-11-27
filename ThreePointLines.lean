import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ThreePointLines

noncomputable section

def coefficient (n r : ℝ) : ℝ := n * (n - 1) / 2 - 2 * r - 1
def deficit (n r : ℝ) : ℝ := n - 2 - r
def planeLines (k u : ℝ) : ℝ := k * (k - 1) / 2 - 2 * u

theorem extraCoefficientPositive (n r : ℝ) (hn : 4 ≤ n) (hr : r ≤ n - 2) :
    0 < coefficient n r - deficit n r := by
  have product := mul_nonneg (show 0 ≤ n - 4 by linarith) (show 0 ≤ n - 1 by linarith)
  unfold coefficient deficit
  nlinarith only [hn, hr, product]

theorem trianglePlane (n r : ℝ) (hn : 4 ≤ n) (hr : r ≤ n - 2) :
    0 ≤ 2 * coefficient n r - 3 * deficit n r := by
  have product := mul_nonneg (show 0 ≤ n - 4 by linarith) (show 0 ≤ n - 2 by linarith)
  unfold coefficient deficit
  nlinarith only [hn, hr, product]

theorem largerPlane (n r k u : ℝ) (hk : 4 ≤ k) (hn : k + 1 ≤ n)
    (hur : u ≤ r) (hsparse : 2 * u ≤ k + 1) :
    0 ≤ coefficient n r * (k - 1 - u) - deficit n r * planeLines k u := by
  let b := k - 1 - u
  let w := n - k - 1
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hw : 0 ≤ w := by dsimp [w]; linarith
  have hbracket : 0 ≤ b * ((2 * k + 1 + w) / 2) - planeLines k u := by
    have hterm := mul_nonneg hb hw
    have hdiff := mul_nonneg (show 0 ≤ (k + 1) / 2 - u by linarith)
      (show 0 ≤ k - 3 / 2 by linarith)
    dsimp [b] at hterm ⊢
    unfold planeLines
    nlinarith only [hterm, hdiff, hk]
  have hbase := mul_nonneg (show 0 ≤ k - 1 by linarith) hb
  have hsize := mul_nonneg hw hbracket
  have houtside := mul_nonneg (sub_nonneg.mpr hur)
    (mul_nonneg (show 0 ≤ k - 1 by linarith) (show 0 ≤ (k - 4) / 2 by linarith))
  calc
    0 ≤ (k - 1) * b + w * (b * ((2 * k + 1 + w) / 2) - planeLines k u) +
        (r - u) * ((k - 1) * ((k - 4) / 2)) := by linarith only [hbase, hsize, houtside]
    _ = coefficient n r * (k - 1 - u) - deficit n r * planeLines k u := by
      dsimp [b, w, coefficient, deficit, planeLines]
      ring

end

end ThreePointLines
