import Erdos675.Balance
import Erdos675.Bonferroni

/-!
# A finite version of the prime sieve

The arithmetic input is an aggregate bound for the errors of the distinct
modes. This file proves the transfer from that bound to a surviving point.
It does not prove a prime number theorem.
-/

open Finset
noncomputable section
namespace Erdos675.Sieve

variable {A H : Type*} [Fintype A]

lemma mass_bounds (f g : A → ℝ) (hg : ∀ a, 0 ≤ g a)
    (hle : ∀ a, f a ≤ g a)
    (hgap : (∑ a, (g a - f a)) ≤ (∑ a, g a) / 16) :
    (∑ a, g a) * (15/16) ≤ ∑ a, f a ∧
    (∑ a, |f a|) ≤ 2 * ∑ a, g a := by
  have hh : (∑ a, |f a|) ≤ ∑ a, (g a + (g a - f a)) := by
    refine sum_le_sum fun a _ ↦ abs_le.mpr ⟨?_,?_⟩
    · linarith [hg a]
    · linarith [hle a]
  rw [sum_add_distrib] at hh
  have hn := sum_nonneg (s := univ) (fun a _ ↦ hg a)
  rw [sum_sub_distrib] at hgap hh
  constructor <;> linarith

/-- Either the exceptional character is constant on the support, or
it has zero mean against the ideal sieve. In the first case the small
factor multiplies the *whole* signed sum, including its negative part. -/
theorem exceptional_bound (f g χ : A → ℝ) {D τ : ℝ}
    (hD : 0 ≤ D) (hD' : D ≤ 1) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hχ : ∀ a, |χ a| ≤ 1) (hg : ∀ a, 0 ≤ g a)
    (hle : ∀ a, f a ≤ g a)
    (hgap : (∑ a, (g a - f a)) ≤ (∑ a, g a) / 16)
    (halign : (∃ c : ℝ, τ ≤ 1 - D * c ∧ ∀ a, f a ≠ 0 → χ a = c) ∨ ∑ a, g a * χ a = 0) :
    τ * (∑ a, g a) * (7/8) ≤ ∑ a, f a * (1 - D * χ a) := by
  have hmass := (mass_bounds f g hg hle hgap).1
  have hn := sum_nonneg (s := univ) (fun a _ ↦ hg a)
  rcases halign with ⟨c,hgain,hconst⟩ | hcancel
  · have hs : (∑ a, f a * (1 - D * χ a)) = (∑ a, f a) * (1 - D * c) := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      by_cases h : f a = 0
      · simp [h]
      · rw [hconst a h]
    rw [hs, mul_comm _ (1-D*c), mul_assoc]
    exact mul_le_mul hgain (by linarith) (by positivity) (ht.le.trans hgain)
  · have hcomp : (∑ a, g a * (1 - D * χ a)) = ∑ a, g a := by
      simp_rw [mul_sub, mul_one, mul_left_comm (g _) D, sum_sub_distrib, ← mul_sum,
        hcancel, mul_zero, sub_zero]
    have hdiff : (∑ a, (g a * (1 - D * χ a) - f a * (1 - D * χ a))) ≤
        ∑ a, 2 * (g a - f a) := by
      apply sum_le_sum
      intro a _
      have hlow := mul_le_mul_of_nonneg_left (abs_le.mp (hχ a)).1 hD
      rw [← sub_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hle a))
    rw [sum_sub_distrib,hcomp,← mul_sum] at hdiff
    have := mul_le_mul_of_nonneg_right ht' hn
    linarith

/-- The measured prime weights are m. We can discard a final nonnegative
weight l, accounting for primes hit by a large prime power. -/
theorem effective_survivor (f g χ m l : A → ℝ) {D τ : ℝ}
    (hD : 0 ≤ D) (hD' : D ≤ 1) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hχ : ∀ a, |χ a| ≤ 1) (hg : ∀ a, 0 ≤ g a) (hv : 0 < ∑ a, g a)
    (hunit : ∀ a, g a ≤ 1) (hle : ∀ a, f a ≤ g a)
    (hgap : (∑ a, (g a - f a)) ≤ (∑ a, g a) / 16)
    (halign : (∃ c : ℝ, τ ≤ 1 - D * c ∧ ∀ a, f a ≠ 0 → χ a = c) ∨ ∑ a, g a * χ a = 0)
    (hl : ∀ a, 0 ≤ l a) (hm : ∀ a, l a ≤ m a)
    (htail : (∑ a, l a) ≤ τ * (∑ a, g a) / 8)
    {s : Finset H} {u v : H → A → ℂ}
    (hu : ∀ h ∈ s, ∀ a, ‖u h a‖ ≤ 1)
    (hexp : ∀ a, (f a : ℂ) = modeSum s u v f a)
    (herr : (∑ h ∈ s, ‖pairing (fun a ↦ m a - (1 - D * χ a)) (v h)‖) ≤ τ / 16) :
    ∃ a, 0 < f a ∧ l a < m a := by
  have he := exceptional_bound f g χ hD hD' ht ht' hχ hg hle hgap halign
  have hw := (mass_bounds f g hg hle hgap).2
  have heps := spectral_discrepancy f (fun a ↦ m a - (1 - D * χ a)) hu hexp herr
  have hpos := abs_le.mp (heps.trans (mul_le_mul_of_nonneg_right hw (by positivity)))
  have hb : (∑ a, f a * m a) - (∑ a, f a * (1 - D * χ a)) =
      ∑ a, f a * (m a - (1 - D * χ a)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ (mul_sub _ _ _).symm
  rw [← hb] at hpos
  by_contra hn
  have hsmall : (∑ a, f a * m a) ≤ ∑ a, l a := by
    apply sum_le_sum
    intro a _
    by_cases h : 0 < f a
    · have hml := le_of_not_gt (fun h' ↦ hn ⟨a,h,h'⟩ : ¬ l a < m a)
      exact (mul_le_of_le_one_left ((hl a).trans (hm a))
        ((hle a).trans (hunit a))).trans hml
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) ((hl a).trans (hm a))).trans (hl a)
  linarith [mul_pos ht hv]

/-- Finite prime sieve with an exceptional direction. The integer z a
counts hits of the balanced masks and w a counts the later hits. A point
of positive remaining weight has survived both ranges. -/
theorem prime_sieve (r : ℕ) (b : A → ℝ) (z w : A → ℕ) (χ m l : A → ℝ)
    {D τ : ℝ} (hD : 0 ≤ D) (hD' : D ≤ 1) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hχ : ∀ a, |χ a| ≤ 1) (hb : ∀ a, 0 ≤ b a) (hb' : ∀ a, b a ≤ 1)
    (hv : 0 < ∑ a, pass (b a) (z a))
    (hgap : (∑ a, leakage r (b a) (z a) (w a)) ≤ (∑ a, pass (b a) (z a)) / 16)
    (halign : (∃ c : ℝ, τ ≤ 1 - D * c ∧ ∀ a, b a ≠ 0 → χ a = c) ∨ ∑ a, pass (b a) (z a) * χ a = 0)
    (hl : ∀ a, 0 ≤ l a) (hm : ∀ a, l a ≤ m a)
    (htail : (∑ a, l a) ≤ τ * (∑ a, pass (b a) (z a)) / 8)
    {s : Finset H} {u v : H → A → ℂ}
    (hu : ∀ h ∈ s, ∀ a, ‖u h a‖ ≤ 1)
    (hexp : ∀ a, (score r (b a) (z a) (w a) : ℂ) =
      modeSum s u v (fun i ↦ score r (b i) (z i) (w i)) a)
    (herr : (∑ h ∈ s, ‖pairing (fun a ↦ m a - (1 - D * χ a)) (v h)‖) ≤ τ / 16) :
    ∃ a, 0 < b a ∧ z a = 0 ∧ w a = 0 ∧ l a < m a := by
  let f := fun a ↦ score r (b a) (z a) (w a)
  let g := fun a ↦ pass (b a) (z a)
  have he a := signed_minorant r (z a) (w a) (hb a)
  have hunit (a : A) : g a ≤ 1 := by
    unfold g pass
    split
    · exact hb' a
    · norm_num
  have ha : (∃ c : ℝ, τ ≤ 1 - D * c ∧ ∀ a, f a ≠ 0 → χ a = c) ∨ ∑ a, g a * χ a = 0 := by
    rcases halign with ⟨c,hlow,hconst⟩ | heq
    · exact Or.inl ⟨c,hlow, fun a hn ↦ hconst a (left_ne_zero_of_mul hn)⟩
    · exact Or.inr heq
  have hle : (∑ a, (g a - f a)) ≤ (∑ a, g a) / 16 :=
    (sum_le_sum (fun a _ ↦ (he a).2.2.1)).trans hgap
  obtain ⟨a,hf,hs⟩ := effective_survivor f g χ m l hD hD' ht ht' hχ
    (fun a ↦ (he a).1) hv hunit (fun a ↦ (he a).2.1) hle ha hl hm htail hu hexp herr
  obtain ⟨hp,hz,hw⟩ := (he a).2.2.2 hf
  exact ⟨a,hp,hz,hw,hs⟩

end Erdos675.Sieve
