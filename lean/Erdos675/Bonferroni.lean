import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A signed lower bound for two ranges of primes

Here z counts forbidden events in the first range and w counts events in
the second. The first range is sieved to two consecutive orders. It matters
that the total absolute mass can be estimated *after* forming the minorant.
-/

open Finset
noncomputable section
namespace Erdos675.Sieve

def trunc (r z : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (-1:ℝ)^j * (z.choose j : ℝ)

theorem trunc_succ (r z : ℕ) :
    trunc r (z+1) = (-1:ℝ)^r * (z.choose r : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ)
    (Int.alternating_sum_range_choose_eq_choose (n := z) (m := r))
  simpa only [trunc, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast] using h

@[simp] theorem trunc_zero (r : ℕ) : trunc r 0 = 1 := by
  induction r with
  | zero => simp [trunc]
  | succ r ih =>
    unfold trunc at *
    rw [sum_range_succ, ih, Nat.choose_zero_succ]
    simp

theorem upper_lower (r z : ℕ) :
    trunc (2*r+1) z ≤ (if z = 0 then (1:ℝ) else 0) ∧
    (if z = 0 then (1:ℝ) else 0) ≤ trunc (2*r) z := by
  cases z with
  | zero => simp
  | succ z =>
    rw [trunc_succ, trunc_succ, pow_succ, pow_mul]
    norm_num

theorem trunc_gap (r z : ℕ) :
    trunc (2*r) z - trunc (2*r+1) z = (z.choose (2*r+1) : ℝ) := by
  unfold trunc
  rw [sum_range_succ _ (2*r+1), pow_succ, pow_mul]
  norm_num

def pass (b : ℝ) (z : ℕ) : ℝ := if z = 0 then b else 0

def score (r : ℕ) (b : ℝ) (z w : ℕ) : ℝ :=
  b * (trunc (2*r+1) z - trunc (2*r) z * w)

def leakage (r : ℕ) (b : ℝ) (z w : ℕ) : ℝ :=
  b * ((z.choose (2*r+1) : ℝ) + trunc (2*r) z * w)

lemma pass_eq (b : ℝ) (z : ℕ) :
    pass b z = b * (if z = 0 then (1:ℝ) else 0) := by
  by_cases h : z = 0 <;> simp [h,pass]

theorem signed_minorant (r z w : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ pass b z ∧ score r b z w ≤ pass b z ∧
    pass b z - score r b z w ≤ leakage r b z w ∧
    (0 < score r b z w → 0 < b ∧ z = 0 ∧ w = 0) := by
  obtain ⟨hl,hu⟩ := upper_lower r z
  have hpos : (0:ℝ) ≤ (if z = 0 then (1:ℝ) else 0) := by split <;> norm_num
  have hsub : score r b z w ≤ pass b z := by
    rw [pass_eq, score]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg (hpos.trans hu) (by positivity))).trans hl) hb
  refine ⟨(pass_eq b z).symm ▸ mul_nonneg hb hpos, hsub, ?_, ?_⟩
  · rw [pass_eq, score, leakage, ← trunc_gap, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hb
    linarith
  · intro hs
    have g := hs.trans_le hsub
    by_cases hz : z = 0
    · subst z
      simp only [pass, ite_true] at g
      refine ⟨g, rfl, ?_⟩
      by_contra hn
      have hw : (1:ℝ) ≤ w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simp only [score, trunc_zero, one_mul] at hs
      exact hs.not_ge (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hw))
    · simp [pass,hz] at g

end Erdos675.Sieve
