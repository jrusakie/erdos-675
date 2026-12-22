import Erdos675.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Keeping the number of small prime divisors low

A column of linear forms 1 + c i is tested over i = 1,...,L. For fixed
p the successful indices lie in a single residue class. We sum the
resulting bound even over composite p. No sieve theorem is needed here.
-/

open Finset
namespace Erdos675

def slope (y a : ℕ) := y.factorial / a * y.factorial

def cofactor (y i a : ℕ) := 1 + slope y a * i

def shift (y i : ℕ) := y.factorial * y.factorial * i

lemma shift_identity {a y : ℕ} (h : 0 < a) (hay : a ≤ y) (i : ℕ) :
    a + shift y i = a * cofactor y i a := by
  unfold cofactor slope shift
  rw [mul_add,mul_one,← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.dvd_factorial h hay)]

lemma large_prime {p y i a : ℕ} (hp : p ∈ (cofactor y i a).primeFactors) : y < p := by
  obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hp
  by_contra! h
  have hd' : p ∣ slope y a * i :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) _) _
  exact hp.not_dvd_one ((Nat.dvd_add_left hd').mp hd)

def support (n y i : ℕ) : Finset ℕ :=
  (Icc 1 n).biUnion fun a ↦ (cofactor y i a).primeFactors

lemma mem_support {n y i p : ℕ} :
    p ∈ support n y i ↔ ∃ a ∈ Icc 1 n, p ∈ (cofactor y i a).primeFactors :=
  mem_biUnion

lemma support_prime {n y i p : ℕ} (h : p ∈ support n y i) : y < p ∧ p.Prime := by
  obtain ⟨a,-,hp⟩ := mem_support.mp h
  exact ⟨large_prime hp, Nat.prime_of_mem_primeFactors hp⟩

private lemma same_residue {i j c p : ℕ} (hi : p ∣ 1 + c * i) (hj : p ∣ 1 + c * j) :
    i % p = j % p := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hi
  have g := (ZMod.natCast_eq_zero_iff _ _).mpr hj
  push_cast at h g
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  linear_combination (i : ZMod p) * g - (j : ZMod p) * h

private theorem residue_bound (c p L : ℕ) :
    #{i ∈ Icc 1 L | p ∣ 1 + c * i} ≤ L / p + 1 := by
  calc
    _ ≤ #(range (L / p + 1)) := by
      refine card_le_card_of_injOn (fun i ↦ i / p) ?_ ?_
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hi).1).2))
      · intro i hi j hj e
        have h := same_residue (mem_filter.mp hi).2 (mem_filter.mp hj).2
        change i / p = j / p at e
        exact (Nat.mod_add_div i p).symm.trans (by rw [h,e,Nat.mod_add_div])
    _ = _ := card_range _

private theorem count_by_modulus (n y p L : ℕ) :
    #{i ∈ Icc 1 L | p ∈ support n y i} ≤ n * (L / p + 1) := by
  let f (a : ℕ) := {i ∈ Icc 1 L | p ∣ 1 + slope y a * i}
  calc
    _ ≤ #((Icc 1 n).biUnion f) := by
      apply card_le_card
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      obtain ⟨a,ha,hd⟩ := mem_support.mp hp
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hi,(Nat.mem_primeFactors.mp hd).2.1⟩⟩
    _ ≤ ∑ a ∈ Icc 1 n, #(f a) := card_biUnion_le
    _ ≤ ∑ _a ∈ Icc 1 n, (L / p + 1) := sum_le_sum fun a _ ↦ residue_bound (slope y a) p L
    _ = _ := by simp

private lemma average_term {p L : ℕ} (hp : p ∈ Icc 1 L) :
    ((L / p + 1 : ℕ) : ℝ) ≤ 2 * L * (p : ℝ)⁻¹ := by
  have h1 : (0 : ℝ) < p := by exact_mod_cast (mem_Icc.mp hp).1
  rw [← div_eq_mul_inv, le_div_iff₀ h1]
  exact_mod_cast (show (L / p + 1) * p ≤ 2 * L by
    rw [add_mul,one_mul]
    have := (mem_Icc.mp hp).2
    have := Nat.div_mul_le_self L p
    omega)

theorem few_small (n y : ℕ) {L : ℕ} (hL : 0 < L) :
    ∃ i ∈ Icc 1 L, (#{p ∈ Icc 1 L | p ∈ support n y i} : ℝ)
      ≤ 2 * n * (1 + Real.log L) := by
  apply exists_le_of_sum_le (nonempty_Icc.mpr hL)
      (g := fun _ ↦ 2 * (n : ℝ) * (1 + Real.log L))
  calc
    _ = ∑ p ∈ Icc 1 L, (#{i ∈ Icc 1 L | p ∈ support n y i} : ℝ) := by
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact sum_comm
    _ ≤ ∑ p ∈ Icc 1 L, (2 * n * L : ℝ) * (p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp ↦ ?_
      have h := count_by_modulus n y p L
      have hh := mul_le_mul_of_nonneg_left (average_term hp) (Nat.cast_nonneg (α := ℝ) n)
      calc
        _ ≤ (n : ℝ) * ((L / p + 1 : ℕ) : ℝ) := by exact_mod_cast h
        _ ≤ _ := hh.trans_eq (by ring)
    _ = 2 * n * L * (harmonic L : ℝ) := by
      rw [← mul_sum]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 2 * n * L * (1 + Real.log L) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log L) (by positivity)
    _ = _ := by simp; ring

end Erdos675
