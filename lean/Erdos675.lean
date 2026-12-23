import Erdos675.Sharp
import Erdos675.Conic
import Erdos675.Density
import Erdos675.Moments
import Erdos675.Obstruction
import Erdos675.Prime
import Erdos675.Relax
import Erdos675.Returns

/-!
# Erdős problem 675

Part (ii) in the formulation of Formal Conjectures, strengthened to both
colours. For part (i) we obtain infinitely many shifts of nine entries
and a sparse relaxation for arbitrary lengths. There is no assertion
of unrestricted recurrence for the original sums of two squares.

For part (iii), see the finite sieve in Sieve.prime_sieve and the
weighted identity in Kernel.projected_minorant. The asymptotic arguments
and the analytic number theory used in the paper are external to Lean.
-/

open Filter Asymptotics

namespace Erdos675

theorem erdos_675.parts.ii :
    ∃ P : Set ℕ, P ⊆ {p : ℕ | p.Prime} ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop] (fun x ↦ ((P ∩ Set.Iic x).ncard : ℝ)) ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
        (fun x ↦ ((({p : ℕ | p.Prime} \ P) ∩ Set.Iic x).ncard : ℝ)) ∧
      HasTranslationProperty (composedOf P) :=
  ⟨chosen,chosen_primes,chosen_density,other_density,chosen_both.1⟩

theorem erdos_675.both :
    ∃ P : Set ℕ, P ⊆ {p : ℕ | p.Prime} ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop] (fun x ↦ ((P ∩ Set.Iic x).ncard : ℝ)) ∧
      (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
        (fun x ↦ ((({p : ℕ | p.Prime} \ P) ∩ Set.Iic x).ncard : ℝ)) ∧
      HasTranslationProperty (composedOf P) ∧
      HasTranslationProperty (composedOf ({p : ℕ | p.Prime} \ P)) :=
  ⟨chosen,chosen_primes,chosen_density,other_density,chosen_both⟩

end Erdos675
