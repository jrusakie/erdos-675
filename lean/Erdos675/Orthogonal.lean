import Mathlib.Algebra.BigOperators.Ring.Finset
import Erdos675.Bonferroni

/-!
# Orthogonality on the product of two-point spaces

Write ρ for the success probability and z for its odds. The basis on
one coordinate takes values z and -1. We can prescribe successes on
a set B disjoint from all coordinates of the expansion.
-/

open Finset
noncomputable section
namespace Erdos675.Kernel

variable {J : Type*} [DecidableEq J]

def factor (ρ : J → ℝ) (B : Finset J) (i : J) (b : Bool) : ℝ :=
  if b then ρ i else if i ∈ B then 0 else 1 - ρ i

def term (z : J → ℝ) (i : J) (b : Bool) : ℝ :=
  if b then -1 else z i

def mon (z : J → ℝ) (S : Finset J) (ω : J → Bool) : ℝ :=
  ∏ i ∈ S, term z i (ω i)

def proj (z : J → ℝ) (D : Finset (Finset J)) (ω : J → Bool) : ℝ :=
  ∑ S ∈ D, mon z S ω

def total (z : J → ℝ) (D : Finset (Finset J)) : ℝ :=
  ∑ S ∈ D, ∏ i ∈ S, z i

variable [Fintype J]

def mass (ρ : J → ℝ) (B : Finset J) (ω : J → Bool) : ℝ :=
  ∏ i, factor ρ B i (ω i)

lemma over_all (S : Finset J) (f : J → ℝ) :
    (∏ i ∈ S, f i) = ∏ i, if i ∈ S then f i else 1 := by
  rw [← prod_filter]
  simp

lemma mon_all (z : J → ℝ) (S : Finset J) (ω : J → Bool) :
    mon z S ω = ∏ i, if i ∈ S then term z i (ω i) else 1 :=
  over_all S _

omit [Fintype J] in
lemma coord (ρ z : J → ℝ) (h : ∀ i, (1 - ρ i)*z i = ρ i)
    (B S T : Finset J) (hS : Disjoint B S) (hT : Disjoint B T) (i : J) :
    (∑ b : Bool, factor ρ B i b * (if i ∈ S then term z i b else 1) *
        (if i ∈ T then term z i b else 1)) =
    (if i ∈ B then ρ i else 1) *
      (if i ∈ S then (if i ∈ T then z i else 0) else (if i ∈ T then 0 else 1)) := by
  rw [Fintype.sum_bool]
  by_cases hb : i ∈ B
  · have hs := disjoint_left.mp hS hb
    have ht := disjoint_left.mp hT hb
    simp [factor, hb, hs, ht]
  · by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      simp [factor,term,hb,hs,ht] <;> nlinarith [h i,congrArg (· * z i) (h i)]

theorem orthogonal (ρ z : J → ℝ) (h : ∀ i, (1 - ρ i)*z i = ρ i)
    (B S T : Finset J) (hS : Disjoint B S) (hT : Disjoint B T) :
    (∑ ω, mass ρ B ω * mon z S ω * mon z T ω) =
      if S = T then (∏ i ∈ B, ρ i) * ∏ i ∈ S, z i else 0 := by
  simp_rw [mass, mon_all, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : J ↦ Bool)
    (fun i b ↦ factor ρ B i b * (if i ∈ S then term z i b else 1) *
      (if i ∈ T then term z i b else 1))]
  simp_rw [coord ρ z h B S T hS hT]
  rw [prod_mul_distrib, ← over_all B]
  by_cases he : S = T
  · subst T
    rw [ite_eq_left (show S = S from rfl), over_all S z]
    congr 1
    exact prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! hst
      exact he (Finset.ext hst)
    have hzero : (∏ i : J, if i ∈ S then (if i ∈ T then z i else 0)
        else (if i ∈ T then 0 else 1)) = 0 := by
      apply prod_eq_zero (mem_univ i)
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs,ht] at hi ⊢
    rw [hzero,mul_zero]

theorem square_mass (ρ z : J → ℝ) (h : ∀ i, (1 - ρ i)*z i = ρ i)
    (B : Finset J) (D : Finset (Finset J)) (hd : ∀ S ∈ D, Disjoint B S) :
    (∑ ω, mass ρ B ω * (proj z D ω)^2) = (∏ i ∈ B, ρ i) * total z D := by
  unfold proj total
  simp_rw [sq,sum_mul_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S hs ↦ ?_
  rw [sum_comm]
  calc
    _ = ∑ T ∈ D, if S = T then (∏ i ∈ B, ρ i) * ∏ i ∈ S, z i else 0 := by
      apply sum_congr rfl
      intro T ht
      simp_rw [← mul_assoc]
      exact orthogonal ρ z h B S T (hd S hs) (hd T ht)
    _ = _ := by simp [hs]

end Erdos675.Kernel
