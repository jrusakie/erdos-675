import Erdos675.Size

/-!
# Disjoint rows of forcing primes

The j-th row provides a shift for the first j+1 indices. Each new row lies
beyond a cutoff that contains all earlier primes. At any x there is just
one row where we need the quantitative extension estimate.
-/

open Finset Filter
open scoped Classical
noncomputable section
namespace Erdos675

def cut : ℕ → ℕ
  | 0 => 2
  | j+1 =>
      let b := cut j
      let S := stage j b
      b+1+(support (j+1) S.y S.i).sup id

def entry (j : ℕ) := stage j (cut j)
def row (j : ℕ) := support (j+1) (entry j).y (entry j).i
def threshold (j : ℕ) := (cut j)^(j+1)
def U : Set ℕ := {p | ∃ j, p ∈ row j}

def portion (A : Set ℕ) (x : ℕ) : Finset ℕ := {p ∈ Icc 1 x | p ∈ A}

theorem cut_succ (j : ℕ) : cut (j+1) = cut j + 1 + (row j).sup id := by
  rw [cut]
  rfl

theorem cut_strict : StrictMono cut :=
  strictMono_nat_of_lt_succ fun j ↦ by rw [cut_succ]; omega

theorem cut_pos (j : ℕ) : 0 < cut j :=
  lt_of_lt_of_le (by decide : 0 < cut 0) (cut_strict.monotone (Nat.zero_le j))

theorem cut_le_threshold (j : ℕ) : cut j ≤ threshold j :=
  Nat.le_self_pow (Nat.succ_ne_zero _) _

theorem threshold_mono : Monotone threshold := by
  intro i j h
  exact (Nat.pow_le_pow_left (cut_strict.monotone h) _).trans
    (Nat.pow_le_pow_right (cut_pos _) (Nat.succ_le_succ h))

lemma row_lt {j p : ℕ} (h : p ∈ row j) : p < cut (j+1) := by
  have hp : p ≤ (row j).sup id := le_sup (f := id) h
  rw [cut_succ]
  omega

lemma row_gt {j p : ℕ} (h : p ∈ row j) : threshold j < p :=
  lt_of_le_of_lt (entry j).old (support_prime h).1

lemma row_prime {j p : ℕ} (h : p ∈ row j) : p.Prime :=
  (support_prime h).2

lemma row_unique {i j p : ℕ} (hi : p ∈ row i) (hj : p ∈ row j) : i = j := by
  have aux {a b : ℕ} (ha : p ∈ row a) (hb : p ∈ row b) : b ≤ a := by
    by_contra! h
    exact (row_lt ha).not_ge ((cut_strict.monotone h).trans
      ((cut_le_threshold _).trans (row_gt hb).le))
  exact le_antisymm (aux hj hi) (aux hi hj)

theorem U_primes : U ⊆ {p : ℕ | p.Prime} := by
  rintro p ⟨j,h⟩
  exact row_prime h

private lemma locate {x r : ℕ} (hx : threshold r ≤ x) :
    ∃ j, r ≤ j ∧ threshold j ≤ x ∧ x < threshold (j+1) := by
  have he : ∃ n, x < threshold n :=
    ⟨x+1, lt_of_lt_of_le (Nat.lt_succ_self x)
      ((cut_strict.id_le _).trans (cut_le_threshold _))⟩
  have hs := Nat.find_spec he
  have hr : r < Nat.find he := by
    by_contra! h
    exact hs.not_ge ((threshold_mono h).trans hx)
  let j := Nat.find he - 1
  have heq : j+1 = Nat.find he := by unfold j; omega
  refine ⟨j,by omega,le_of_not_gt (Nat.find_min he (show j < Nat.find he by omega)),?_⟩
  rwa [heq]

lemma rows_count {x j : ℕ} (hl : threshold j ≤ x) (hu : x < threshold (j+1)) :
    #(portion U x) ^ (j+1) ≤ x := by
  have hs : portion U x ⊆ Icc 1 (cut j) ∪ upTo (row j) x := by
    intro p hp
    obtain ⟨hp,i,hi⟩ := mem_filter.mp hp
    obtain ⟨hpos,hpx⟩ := mem_Icc.mp hp
    rcases lt_trichotomy i j with hij | hij | hij
    · exact mem_union_left _ (mem_Icc.mpr
        ⟨hpos,(row_lt hi).le.trans (cut_strict.monotone hij)⟩)
    · subst i
      exact mem_union_right _ (mem_filter.mpr ⟨hi,hpx⟩)
    · exact (hu.not_ge ((threshold_mono hij).trans ((row_gt hi).le.trans hpx))).elim
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.pow_le_pow_left hc _).trans ((entry j).bound x hl)

/-- The change set has at most x^(1/r) members below x for each fixed
positive r and all sufficiently large x. This includes all points
between consecutive stages. -/
theorem U_sparse (r : ℕ) :
    ∀ᶠ x in atTop, #(portion U x) ^ r ≤ x := by
  filter_upwards [eventually_ge_atTop (threshold r)] with x hx
  obtain ⟨j,hj,hl,hu⟩ := locate hx
  have hpos := (cut_pos r).trans_le ((cut_le_threshold r).trans hx)
  rcases Nat.eq_zero_or_pos #(portion U x) with he|he
  · rw [he]
    exact (Nat.pow_le_pow_left (Nat.zero_le 1) r).trans (by rw [one_pow]; exact hpos)
  · exact (Nat.pow_le_pow_right he (by omega : r ≤ j+1)).trans (rows_count hl hu)

end Erdos675
