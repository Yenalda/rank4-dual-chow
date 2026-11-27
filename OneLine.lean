import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OneLine

noncomputable section

def lines (m t : ℝ) : ℝ := t * (t - 1) / 2 + m * t + 1
def planes (m t : ℝ) : ℝ := t * (t - 1) * (t - 2) / 6 + m * (t * (t - 1) / 2) + t
def constantGamma (m t : ℝ) : ℝ := planes m t + (m - 1) * t - lines m t + 1
def linearGamma (m t : ℝ) : ℝ := 4 * planes m t + (2 * m - 5) * t - lines m t - m + 2
def extraLinear (m t : ℝ) : ℝ := lines m t - t - 1
def quadraticGamma (m t : ℝ) : ℝ := lines m t - 1

theorem positive_gap (u s : ℝ) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    constantGamma (u + 2) (s + 2) * quadraticGamma (u + 2) (s + 2) <
      linearGamma (u + 2) (s + 2) * extraLinear (u + 2) (s + 2) := by
  have identity : 12 * (linearGamma (u + 2) (s + 2) * extraLinear (u + 2) (s + 2) -
      constantGamma (u + 2) (s + 2) * quadraticGamma (u + 2) (s + 2)) =
    228 + 550*s + 488*s^2 + 203*s^3 + 40*s^4 + 3*s^5 +
    u*(288 + 618*s + 453*s^2 + 138*s^3 + 15*s^4) +
    u^2*(96 + 180*s + 102*s^2 + 18*s^3) := by
    unfold linearGamma extraLinear constantGamma quadraticGamma planes lines
    ring
  have positive : 0 < 228 + 550*s + 488*s^2 + 203*s^3 + 40*s^4 + 3*s^5 +
    u*(288 + 618*s + 453*s^2 + 138*s^3 + 15*s^4) +
    u^2*(96 + 180*s + 102*s^2 + 18*s^3) := by positivity
  linarith only [identity, positive]

end

end OneLine
