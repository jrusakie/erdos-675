import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Translation of initial blocks

The first two definitions follow Formal Conjectures, Erdős 675.
We include zero in the ambient set of sums of two squares.
Translation is tested only at the positive arguments 1 through n.
-/

namespace Erdos675

def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (a ∈ A ↔ a + t ∈ A)

def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

def E : Set ℕ := {a | ∃ x y : ℕ, a = x ^ 2 + y ^ 2}

theorem mem_of_int {a : ℕ} (x y : ℤ) (h : (a : ℤ) = x ^ 2 + y ^ 2) : a ∈ E := by
  refine ⟨x.natAbs, y.natAbs, ?_⟩
  apply Int.ofNat_inj.mp
  rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]

lemma bad_residue {n : ℕ} (he : n ∈ E) :
    n % 8 ≠ 3 ∧ n % 8 ≠ 6 ∧ n % 8 ≠ 7 := by
  obtain ⟨x,y,rfl⟩ := he
  have sqmod (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    have h := Nat.mod_lt x (by decide : 0 < 8)
    rw [Nat.pow_mod x]
    generalize x % 8 = r at *
    interval_cases r <;> decide
  rw [Nat.add_mod]
  rcases sqmod x with h|h|h <;> rcases sqmod y with g|g|g <;> rw [h,g] <;> decide

end Erdos675
