import Erdos675.Transfer
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Set.Card

/-!
# An explicit lower density bound for both colours

The ground colouring alternates in the increasing list of primes. We
only need the elementary Chebyshev bound in Mathlib and the fourth-power
instance of the sparse change theorem.
-/

open Filter Finset Asymptotics
open scoped Classical
noncomputable section
namespace Erdos675

def alternating : Set ℕ := {p | p.Prime ∧ Nat.primeCounting' p % 2 = 0}
def chosen := recolour alternating

theorem chosen_primes : chosen ⊆ {p : ℕ | p.Prime} :=
  recolour_primes fun _ h ↦ h.1

theorem chosen_both :
    HasTranslationProperty (composedOf chosen) ∧
    HasTranslationProperty (composedOf (other chosen)) := both_colours _

/-- Each pair of consecutive primes contributes once to each initial
colour. The worst loss for either colour is the size of the change set. -/
private theorem count_lower (P : Set ℕ) (c : ℕ) (hc : c ≤ 1)
    (hcol : ∀ p : ℕ, p.Prime → Nat.primeCounting' p % 2 = c → p ∉ U → p ∈ P)
    (x : ℕ) :
    Nat.primeCounting x ≤ 2*((P ∩ Set.Iic x).ncard + #(portion U x)) + 1 := by
  let f (i : ℕ) := Nat.nth Nat.Prime (2*i+c)
  have he : #(range (Nat.primeCounting x / 2)) ≤ #(portion P x ∪ portion U x) := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      have hi' := mem_range.mp hi
      have hp : (f i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
      have hlt : 2*i+c < Nat.primeCounting x := by omega
      have hx : f i < x+1 := Nat.nth_lt_of_lt_count (p := Nat.Prime) hlt
      have hmem : f i ∈ Icc 1 x := mem_Icc.mpr ⟨hp.pos,Nat.le_of_lt_succ hx⟩
      by_cases h : f i ∈ U
      · exact mem_union_right _ (mem_filter.mpr ⟨hmem,h⟩)
      · have hv : Nat.primeCounting' (f i) % 2 = c := by
          unfold f
          rw [Nat.primeCounting'_nth_eq]
          omega
        exact mem_union_left _ (mem_filter.mpr ⟨hmem,hcol _ hp hv h⟩)
    · intro i _ j _ heq
      have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq
      omega
  have hc' : #(portion P x) ≤ (P ∩ Set.Iic x).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ ((Set.finite_Iic x).subset Set.inter_subset_right)
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact ⟨hp,(mem_Icc.mp hi).2⟩
  have hh := he.trans (card_union_le _ _)
  rw [card_range] at hh
  omega

private theorem numeric_bound {x d h : ℕ} (hx : 1048576 ≤ x) (hd : d^4 ≤ x)
    (hc : Nat.primeCounting x ≤ 2*(h+d)+1) :
    (x : ℝ) / Real.log x ≤ 8*h := by
  have h1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have h0 := Real.log_pos h1
  let u := Real.sqrt x
  have hu : u^2 = (x : ℝ) := Real.sq_sqrt (by positivity)
  have us : 1024 ≤ u := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    norm_num
    exact hx
  have hu' : 32 * (d : ℝ) ≤ u := by
    by_cases h : d < 32
    · have h' : (d : ℝ) < 32 := by exact_mod_cast h
      linarith
    have h' : (32 : ℝ) ≤ d := by exact_mod_cast not_lt.mp h
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    calc
      _ ≤ ((d : ℝ) * d)^2 := by gcongr
      _ = (d : ℝ)^4 := by ring
      _ ≤ x := by exact_mod_cast hd
  have hl : Real.log x ≤ 2*u := by
    have h := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
    rw [show Real.log u = Real.log x / 2 from Real.log_sqrt (by positivity)] at h
    linarith
  have hl' : Real.log ((x : ℝ)+1) ≤ 1+2*u := by
    calc
      _ ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : (2*(d : ℝ)+1) * Real.log x + Real.log ((x : ℝ)+1) ≤ (x : ℝ)/4 := by
    have h₁ := mul_le_mul_of_nonneg_right hu' (by linarith : 0 ≤ u)
    have h₂ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*(d : ℝ)+1)
    have h₃ := mul_le_mul_of_nonneg_left us (by linarith : 0 ≤ u)
    linarith
  have hp := (div_le_iff₀ h0).mp (Chebyshev.pi_ge x)
  have hc' : (Nat.primeCounting x : ℝ) ≤ 2*((h : ℝ)+d)+1 := by exact_mod_cast hc
  have hq := mul_le_mul_of_nonneg_right hc' h0.le
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    rw [show (1:ℝ)/2 = 1 - (2 : ℝ)⁻¹ by norm_num]
    exact Real.one_sub_inv_le_log_of_pos (by norm_num)
  apply (div_le_iff₀ h0).mpr
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) x)]

theorem colour_density (P : Set ℕ) (c : ℕ) (hc : c ≤ 1)
    (hcol : ∀ p : ℕ, p.Prime → Nat.primeCounting' p % 2 = c → p ∉ U → p ∈ P) :
    (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
      fun x : ℕ ↦ ((P ∩ Set.Iic x).ncard : ℝ) := by
  refine isBigO_iff.mpr ⟨8,?_⟩
  filter_upwards [U_sparse 4, eventually_ge_atTop 1048576] with x hd hx
  have ht := numeric_bound hx hd (count_lower P c hc hcol x)
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg x) (Real.log_natCast_nonneg x)),
    Real.norm_of_nonneg (by positivity)]
  exact ht

theorem chosen_density :
    (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
      fun x : ℕ ↦ ((chosen ∩ Set.Iic x).ncard : ℝ) := by
  refine colour_density _ 0 (by decide) ?_
  exact fun _ hp hc hu ↦ (sparse_recolouring alternating hu).1.mpr ⟨hp,hc⟩

theorem other_density :
    (fun x : ℕ ↦ (x : ℝ) / Real.log x) =O[atTop]
      fun x : ℕ ↦ ((other chosen ∩ Set.Iic x).ncard : ℝ) := by
  refine colour_density _ 1 le_rfl ?_
  intro p hp hc hu
  refine (sparse_recolouring alternating hu).2.mpr ⟨hp,?_⟩
  intro h
  exact one_ne_zero (hc.symm.trans h.2)

end Erdos675
