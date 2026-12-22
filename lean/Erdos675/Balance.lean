import Erdos675.Spectrum

/-!
# Balanced fibres and support

A mask with the same number of forbidden lifts over each residue can be
indexed so that the forbidden lifts come first in every fibre. The mask
then depends only on the lift index. The first coordinate of the product
below is the residue, and the second includes all other coordinates.
-/

open Finset
noncomputable section
namespace Erdos675.Sieve

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem balanced_cancellation (e : A ≃ B × C) (f χ : A → ℝ)
    (g : C → ℝ) (hf : ∀ b c, f (e.symm (b,c)) = g c)
    (hχ : ∀ c, ∑ b, χ (e.symm (b,c)) = 0) :
    ∑ a, f a * χ a = 0 := by
  rw [← Equiv.sum_comp e.symm (fun a ↦ f a * χ a), Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro c _
  simp_rw [hf, ← mul_sum,hχ,mul_zero]

/-- A mode vanishes on a periodic summand when a permutation preserving
that summand acts on the mode by a non-trivial scalar. -/
theorem pairing_vanishes (e : Equiv.Perm A) (f : A → ℝ) (u : A → ℂ) {c : ℂ}
    (hc : c ≠ 1) (hf : ∀ a, f (e a) = f a) (hu : ∀ a, u (e a) = c * u a) :
    pairing f u = 0 := by
  have he : pairing f u = c * pairing f u := by
    unfold pairing
    refine (Equiv.sum_comp e (fun a ↦ (f a : ℂ) * u a)).symm.trans ?_
    rw [mul_sum]
    exact sum_congr rfl fun a _ ↦ by rw [hf,hu]; ring
  exact (mul_eq_zero.mp (show (c - 1) * pairing f u = 0 by
    rw [sub_mul,one_mul,sub_eq_zero]; exact he.symm)).resolve_left (sub_ne_zero.mpr hc)

theorem pairing_sum {ι : Type*} (s : Finset ι) (f : ι → A → ℝ) (u : A → ℂ) :
    pairing (fun a ↦ ∑ i ∈ s, f i a) u = ∑ i ∈ s, pairing (f i) u := by
  unfold pairing
  simp_rw [Complex.ofReal_sum, sum_mul]
  exact sum_comm

/-- After character inversion, discard all the frequencies that are
absent on every periodic summand of the weight. -/
theorem restrict_modes {H ι : Type*} {s t : Finset H} {u v : H → A → ℂ}
    {d : Finset ι} {g : ι → A → ℝ} {f : A → ℝ}
    (hst : s ⊆ t) (hf : f = fun a ↦ ∑ i ∈ d, g i a)
    (hexp : ∀ a, (f a : ℂ) = modeSum t u v f a)
    (hzero : ∀ h ∈ t, h ∉ s → ∀ i ∈ d, pairing (g i) (u h) = 0) :
    ∀ a, (f a : ℂ) = modeSum s u v f a := by
  intro a
  rw [hexp a]
  symm
  apply sum_subset hst
  intro h ht hs
  rw [hf, pairing_sum, sum_eq_zero (hzero h ht hs),zero_mul]

end Erdos675.Sieve
