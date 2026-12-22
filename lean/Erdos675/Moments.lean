import Erdos675.Boundary

/-!
# The cost of the square of a projection

The sieve cost counts hits in the middle range. The expected cost
is a weighted sum of the boundary masses, even for an inhomogeneous
cutoff on the product of the moduli.
-/

open Finset
noncomputable section
namespace Erdos675.Kernel

variable {J : Type*} [DecidableEq J] [Fintype J]

def hit (ω : J → Bool) (i : J) : ℝ := if ω i then 1 else 0
def count (ω : J → Bool) : ℝ := ∑ i, hit ω i

lemma hit_mass (ρ : J → ℝ) (i : J) (ω : J → Bool) :
    mass ρ ∅ ω * hit ω i = mass ρ {i} ω := by
  cases he : ω i with
  | false =>
    have hz : mass ρ {i} ω = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [factor,he]
    simp [hit,he,hz]
  | true =>
    simp only [hit,he,ite_true,mul_one]
    apply prod_congr rfl
    intro j _
    by_cases h : j = i
    · simp [factor,h,he]
    · simp [factor,h]

theorem projected_cost (ρ z : J → ℝ) (h : ∀ i, (1 - ρ i)*z i = ρ i)
    (D : Finset (Finset J)) (hD : ClosedBelow D) :
    (∑ ω, mass ρ ∅ ω * (proj z D ω)^2 * count ω) =
      ∑ i, ρ i * total z (boundary D i) := by
  simp_rw [count,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← boundary_mass ρ z h D hD i]
  exact sum_congr rfl fun ω _ ↦ by rw [← hit_mass, mul_right_comm]

theorem projected_minorant (ρ z : J → ℝ) (h : ∀ i, (1 - ρ i)*z i = ρ i)
    (D : Finset (Finset J)) (hD : ClosedBelow D) :
    (∑ ω, mass ρ ∅ ω * (proj z D ω)^2 * (1 - count ω)) =
      total z D - ∑ i, ρ i * total z (boundary D i) := by
  have he := square_mass ρ z h ∅ D (fun _ _ ↦ by simp)
  rw [prod_empty, one_mul] at he
  simp_rw [mul_sub,mul_one,sum_sub_distrib,projected_cost ρ z h D hD,he]

/-- If all coordinates have nonnegative cost, the sublevel family
is hereditary. -/
def budget (w : J → ℝ) (L : ℝ) : Finset (Finset J) :=
  {S ∈ (univ : Finset J).powerset | ∑ i ∈ S, w i ≤ L}

omit [DecidableEq J] in
lemma budget_mem {w : J → ℝ} {S : Finset J} {L : ℝ} :
    S ∈ budget w L ↔ ∑ i ∈ S, w i ≤ L := by
  simp [budget]

omit [DecidableEq J] in
theorem budget_closed {w : J → ℝ} (hw : ∀ i, 0 ≤ w i) (L : ℝ) :
    ClosedBelow (budget w L) := by
  intro S hs T hts
  exact budget_mem.mpr ((sum_le_sum_of_subset_of_nonneg hts (fun i _ _ ↦ hw i)).trans
    (budget_mem.mp hs))

theorem boundary_window {w : J → ℝ} {L : ℝ} {i : J} {S : Finset J}
    (hs : S ∈ boundary (budget w L) i) :
    L - w i < ∑ j ∈ S, w j ∧ ∑ j ∈ S, w j ≤ L := by
  obtain ⟨hl,hi,hb⟩ := mem_filter.mp hs
  have h := lt_of_not_ge (mt budget_mem.mpr hb)
  rw [sum_insert hi] at h
  exact ⟨by linarith, budget_mem.mp hl⟩

end Erdos675.Kernel
