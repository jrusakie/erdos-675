import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring a signed sieve through a family of characters

The finite space is equipped with counting measure. For the application,
A indexes residue classes in the group of units and H indexes distinct
primitive characters. Take u to be the conjugate character and v to be
the character divided by the order of the group.
-/

open Finset
noncomputable section
namespace Erdos675.Sieve

variable {A H : Type*} [Fintype A]

def pairing (f : A → ℝ) (u : A → ℂ) : ℂ :=
  ∑ a, (f a : ℂ) * u a

def modeSum (s : Finset H) (u v : H → A → ℂ) (f : A → ℝ) (a : A) : ℂ :=
  ∑ h ∈ s, pairing f (u h) * v h a

theorem pairing_le (f : A → ℝ) {u : A → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) :
    ‖pairing f u‖ ≤ ∑ a, |f a| := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu a)

theorem parse_sum (f e : A → ℝ) {s : Finset H} {u v : H → A → ℂ}
    (hexp : ∀ a, (f a : ℂ) = modeSum s u v f a) :
    ((∑ a, f a * e a : ℝ) : ℂ) =
      ∑ h ∈ s, pairing f (u h) * pairing e (v h) := by
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ a, ∑ h ∈ s, pairing f (u h) * ((e a : ℂ) * v h a) := by
      refine sum_congr rfl fun a _ ↦ ?_
      rw [Complex.ofReal_mul,hexp a,modeSum,sum_mul]
      exact sum_congr rfl fun h _ ↦ by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ ↦ ?_
      rw [← mul_sum]
      rfl

/-- Only one error per distinct mode is charged. The signed function is
allowed to be a sum of many more pieces than the number of modes. -/
theorem spectral_discrepancy (f e : A → ℝ) {s : Finset H} {u v : H → A → ℂ}
    (hu : ∀ h ∈ s, ∀ a, ‖u h a‖ ≤ 1)
    (hexp : ∀ a, (f a : ℂ) = modeSum s u v f a)
    {δ : ℝ} (herr : (∑ h ∈ s, ‖pairing e (v h)‖) ≤ δ) :
    |∑ a, f a * e a| ≤ (∑ a, |f a|) * δ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, parse_sum f e hexp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ s, (∑ a, |f a|) * ‖pairing e (v h)‖ := by
      refine sum_le_sum fun h hh ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (pairing_le f (hu h hh)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left herr (sum_nonneg fun _ _ ↦ abs_nonneg _)

end Erdos675.Sieve
