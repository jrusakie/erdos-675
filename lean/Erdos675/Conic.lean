import Erdos675.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# A finite obstruction for rational identities on Pell conics

The three four-term results of González-Jiménez and Xarles are explicit
hypotheses. The reduction from functions on the conic to the three
alternatives in Criterion is in the accompanying paper.
-/

namespace Erdos675.Conic

def Pattern (j : ℚ) : Prop :=
  ∀ s d : ℚ, 0 < d → IsSquare s → IsSquare (s + d) →
    IsSquare (s + j*d) → IsSquare (s + (j+1)*d) → False

def Criterion (A D a : ℚ) : Prop :=
  IsSquare (A*a) ∨ IsSquare (D*a/A-1) ∨ IsSquare (A/a-D)

theorem low {A D a : ℚ} (hA : 0 < A) (ha : 0 < a) (le : a*D ≤ A)
    (h : Criterion A D a) (ex : ¬ IsSquare (A*a)) : IsSquare (A/a-D) := by
  rcases h with h | h | h
  · exact (ex h).elim
  · have eq : D*a = A := by
      have u := (le_div_iff₀ hA).mp (sub_nonneg.mp h.nonneg)
      linarith
    rw [div_eq_iff ha.ne' |>.mpr eq.symm, sub_self]
    exact IsSquare.zero
  · exact h

theorem high {A D a : ℚ} (hA : 0 < A) (ha : 0 < a) (le : A ≤ a*D)
    (h : Criterion A D a) (ex : ¬ IsSquare (A*a)) : IsSquare (D*a/A-1) := by
  rcases h with h | h | h
  · exact (ex h).elim
  · exact h
  · have eq : D*a = A := by
      have u := (le_div_iff₀ ha).mp (sub_nonneg.mp h.nonneg)
      linarith
    rw [eq, div_self hA.ne', sub_self]
    exact IsSquare.zero

theorem separate {A a b : ℚ} (hA : 0 < A)
    (h : IsSquare (A*a)) (h' : ¬ IsSquare (a*b)) : ¬ IsSquare (A*b) := by
  intro g
  apply h'
  have e : a*b = (A*a)*(A*b)/(A*A) := by field_simp
  rw [e]
  exact (h.mul g).div ⟨A, rfl⟩

theorem gap {n k : ℕ} (h : k*k < n) (h' : n < (k+1)*(k+1)) :
    ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  rcases Nat.lt_or_ge k r with l | l
  · exact (not_le.mpr h') (hr ▸ Nat.mul_le_mul l l)
  · exact (not_le.mpr h) (hr ▸ Nat.mul_le_mul l l)

theorem cutoff (p3 : Pattern 3) (p4 : Pattern 4) (p5 : Pattern 5) {A D : ℚ}
    (hA : 0 < A) (hD : 0 < D)
    (h : ∀ a : ℕ, 1 ≤ a → a ≤ 101 → (∃ x y : ℕ, a = x^2 + y^2) → Criterion A D a) :
    False := by
  have t4 : Criterion A D 4 := by
    exact_mod_cast h 4 (by decide) (by decide) ⟨0, 2, by decide⟩
  have t5 : Criterion A D 5 := by
    exact_mod_cast h 5 (by decide) (by decide) ⟨1, 2, by decide⟩
  have t8 : Criterion A D 8 := by
    exact_mod_cast h 8 (by decide) (by decide) ⟨2, 2, by decide⟩
  have t10 : Criterion A D 10 := by
    exact_mod_cast h 10 (by decide) (by decide) ⟨1, 3, by decide⟩
  have t18 : Criterion A D 18 := by
    exact_mod_cast h 18 (by decide) (by decide) ⟨3, 3, by decide⟩
  have t20 : Criterion A D 20 := by
    exact_mod_cast h 20 (by decide) (by decide) ⟨2, 4, by decide⟩
  have t25 : Criterion A D 25 := by
    exact_mod_cast h 25 (by decide) (by decide) ⟨0, 5, by decide⟩
  have t29 : Criterion A D 29 := by
    exact_mod_cast h 29 (by decide) (by decide) ⟨2, 5, by decide⟩
  have t36 : Criterion A D 36 := by
    exact_mod_cast h 36 (by decide) (by decide) ⟨0, 6, by decide⟩
  have t37 : Criterion A D 37 := by
    exact_mod_cast h 37 (by decide) (by decide) ⟨1, 6, by decide⟩
  have t40 : Criterion A D 40 := by
    exact_mod_cast h 40 (by decide) (by decide) ⟨2, 6, by decide⟩
  have t41 : Criterion A D 41 := by
    exact_mod_cast h 41 (by decide) (by decide) ⟨4, 5, by decide⟩
  have t45 : Criterion A D 45 := by
    exact_mod_cast h 45 (by decide) (by decide) ⟨3, 6, by decide⟩
  have t49 : Criterion A D 49 := by
    exact_mod_cast h 49 (by decide) (by decide) ⟨0, 7, by decide⟩
  have t50 : Criterion A D 50 := by
    exact_mod_cast h 50 (by decide) (by decide) ⟨1, 7, by decide⟩
  have t52 : Criterion A D 52 := by
    exact_mod_cast h 52 (by decide) (by decide) ⟨4, 6, by decide⟩
  have t53 : Criterion A D 53 := by
    exact_mod_cast h 53 (by decide) (by decide) ⟨2, 7, by decide⟩
  have t61 : Criterion A D 61 := by
    exact_mod_cast h 61 (by decide) (by decide) ⟨5, 6, by decide⟩
  have t65 : Criterion A D 65 := by
    exact_mod_cast h 65 (by decide) (by decide) ⟨1, 8, by decide⟩
  have t72 : Criterion A D 72 := by
    exact_mod_cast h 72 (by decide) (by decide) ⟨6, 6, by decide⟩
  have t90 : Criterion A D 90 := by
    exact_mod_cast h 90 (by decide) (by decide) ⟨3, 9, by decide⟩
  have t97 : Criterion A D 97 := by
    exact_mod_cast h 97 (by decide) (by decide) ⟨4, 9, by decide⟩
  have t98 : Criterion A D 98 := by
    exact_mod_cast h 98 (by decide) (by decide) ⟨7, 7, by decide⟩
  have t100 : Criterion A D 100 := by
    exact_mod_cast h 100 (by decide) (by decide) ⟨0, 10, by decide⟩
  have t101 : Criterion A D 101 := by
    exact_mod_cast h 101 (by decide) (by decide) ⟨1, 10, by decide⟩
  have row0 (e4 : ¬ IsSquare (A*4))
      (e5 : ¬ IsSquare (A*5))
      (e10 : ¬ IsSquare (A*10))
      (e20 : ¬ IsSquare (A*20))
      (e25 : ¬ IsSquare (A*25))
      (e29 : ¬ IsSquare (A*29))
      (e37 : ¬ IsSquare (A*37))
      (e41 : ¬ IsSquare (A*41)) : False := by
    rcases le_total (20*D) A with v | v
    · apply p3 (A/20-D) (A/20) (by positivity)
      · exact low hA (by norm_num) (by linarith) t20 e20
      · convert low hA (by norm_num) (by linarith) t10 e10 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t5 e5 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t4 e4 using 1
        ring
    · apply p3 (D*25/A-1) (D*4/A) (by positivity)
      · exact high hA (by norm_num) (by linarith) t25 e25
      · convert high hA (by norm_num) (by linarith) t29 e29 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t37 e37 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t41 e41 using 1
        ring
  have row1 (e8 : ¬ IsSquare (A*8))
      (e10 : ¬ IsSquare (A*10))
      (e20 : ¬ IsSquare (A*20))
      (e40 : ¬ IsSquare (A*40))
      (e41 : ¬ IsSquare (A*41))
      (e45 : ¬ IsSquare (A*45))
      (e61 : ¬ IsSquare (A*61))
      (e65 : ¬ IsSquare (A*65)) : False := by
    rcases le_total (40*D) A with v | v
    · apply p3 (A/40-D) (A/40) (by positivity)
      · exact low hA (by norm_num) (by linarith) t40 e40
      · convert low hA (by norm_num) (by linarith) t20 e20 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t10 e10 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t8 e8 using 1
        ring
    · apply p5 (D*41/A-1) (D*4/A) (by positivity)
      · exact high hA (by norm_num) (by linarith) t41 e41
      · convert high hA (by norm_num) (by linarith) t45 e45 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t61 e61 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t65 e65 using 1
        ring
  have row2 (e36 : ¬ IsSquare (A*36))
      (e40 : ¬ IsSquare (A*40))
      (e72 : ¬ IsSquare (A*72))
      (e90 : ¬ IsSquare (A*90))
      (e97 : ¬ IsSquare (A*97))
      (e98 : ¬ IsSquare (A*98))
      (e100 : ¬ IsSquare (A*100))
      (e101 : ¬ IsSquare (A*101)) : False := by
    rcases le_total (90*D) A with v | v
    · apply p5 (A/90-D) (A/360) (by positivity)
      · exact low hA (by norm_num) (by linarith) t90 e90
      · convert low hA (by norm_num) (by linarith) t72 e72 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t40 e40 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t36 e36 using 1
        ring
    · apply p3 (D*97/A-1) (D*1/A) (by positivity)
      · exact high hA (by norm_num) (by linarith) t97 e97
      · convert high hA (by norm_num) (by linarith) t98 e98 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t100 e100 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t101 e101 using 1
        ring
  have row3 (e18 : ¬ IsSquare (A*18))
      (e20 : ¬ IsSquare (A*20))
      (e36 : ¬ IsSquare (A*36))
      (e45 : ¬ IsSquare (A*45))
      (e49 : ¬ IsSquare (A*49))
      (e50 : ¬ IsSquare (A*50))
      (e52 : ¬ IsSquare (A*52))
      (e53 : ¬ IsSquare (A*53)) : False := by
    rcases le_total (45*D) A with v | v
    · apply p5 (A/45-D) (A/180) (by positivity)
      · exact low hA (by norm_num) (by linarith) t45 e45
      · convert low hA (by norm_num) (by linarith) t36 e36 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t20 e20 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t18 e18 using 1
        ring
    · apply p3 (D*49/A-1) (D*1/A) (by positivity)
      · exact high hA (by norm_num) (by linarith) t49 e49
      · convert high hA (by norm_num) (by linarith) t50 e50 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t52 e52 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t53 e53 using 1
        ring
  have row4 (e4 : ¬ IsSquare (A*4))
      (e5 : ¬ IsSquare (A*5))
      (e10 : ¬ IsSquare (A*10))
      (e20 : ¬ IsSquare (A*20))
      (e25 : ¬ IsSquare (A*25))
      (e40 : ¬ IsSquare (A*40))
      (e45 : ¬ IsSquare (A*45)) : False := by
    rcases le_total (20*D) A with v | v
    · apply p3 (A/20-D) (A/20) (by positivity)
      · exact low hA (by norm_num) (by linarith) t20 e20
      · convert low hA (by norm_num) (by linarith) t10 e10 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t5 e5 using 1
        ring
      · convert low hA (by norm_num) (by linarith) t4 e4 using 1
        ring
    · apply p4 (D*20/A-1) (D*5/A) (by positivity)
      · exact high hA (by norm_num) (by linarith) t20 e20
      · convert high hA (by norm_num) (by linarith) t25 e25 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t40 e40 using 1
        ring
      · convert high hA (by norm_num) (by linarith) t45 e45 using 1
        ring
  by_cases e4 : IsSquare (A*4)
  · refine row1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply separate hA e4
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 5) (by decide) (by decide)
    · apply separate hA e4
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 6) (by decide) (by decide)
    · apply separate hA e4
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 8) (by decide) (by decide)
    · apply separate hA e4
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 12) (by decide) (by decide)
    · apply separate hA e4
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 12) (by decide) (by decide)
    · apply separate hA e4
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 13) (by decide) (by decide)
    · apply separate hA e4
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 15) (by decide) (by decide)
    · apply separate hA e4
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 16) (by decide) (by decide)
  by_cases e5 : IsSquare (A*5)
  · refine row2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply separate hA e5
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 13) (by decide) (by decide)
    · apply separate hA e5
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 14) (by decide) (by decide)
    · apply separate hA e5
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 18) (by decide) (by decide)
    · apply separate hA e5
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 21) (by decide) (by decide)
    · apply separate hA e5
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 22) (by decide) (by decide)
    · apply separate hA e5
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 22) (by decide) (by decide)
    · apply separate hA e5
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 22) (by decide) (by decide)
    · apply separate hA e5
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 22) (by decide) (by decide)
  by_cases e10 : IsSquare (A*10)
  · refine row3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply separate hA e10
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 13) (by decide) (by decide)
    · apply separate hA e10
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 14) (by decide) (by decide)
    · apply separate hA e10
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 18) (by decide) (by decide)
    · apply separate hA e10
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 21) (by decide) (by decide)
    · apply separate hA e10
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 22) (by decide) (by decide)
    · apply separate hA e10
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 22) (by decide) (by decide)
    · apply separate hA e10
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 22) (by decide) (by decide)
    · apply separate hA e10
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 23) (by decide) (by decide)
  by_cases e20 : IsSquare (A*20)
  · refine row2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply separate hA e20
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 26) (by decide) (by decide)
    · apply separate hA e20
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 28) (by decide) (by decide)
    · apply separate hA e20
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 37) (by decide) (by decide)
    · apply separate hA e20
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 42) (by decide) (by decide)
    · apply separate hA e20
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 44) (by decide) (by decide)
    · apply separate hA e20
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 44) (by decide) (by decide)
    · apply separate hA e20
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 44) (by decide) (by decide)
    · apply separate hA e20
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 44) (by decide) (by decide)
  by_cases e25 : IsSquare (A*25)
  · refine row1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply separate hA e25
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 14) (by decide) (by decide)
    · apply separate hA e25
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 15) (by decide) (by decide)
    · apply separate hA e25
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 22) (by decide) (by decide)
    · apply separate hA e25
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 31) (by decide) (by decide)
    · apply separate hA e25
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 32) (by decide) (by decide)
    · apply separate hA e25
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 33) (by decide) (by decide)
    · apply separate hA e25
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 39) (by decide) (by decide)
    · apply separate hA e25
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 40) (by decide) (by decide)
  by_cases e29 : IsSquare (A*29)
  · refine row4 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply separate hA e29
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 10) (by decide) (by decide)
    · apply separate hA e29
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 12) (by decide) (by decide)
    · apply separate hA e29
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 17) (by decide) (by decide)
    · apply separate hA e29
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 24) (by decide) (by decide)
    · apply separate hA e29
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 26) (by decide) (by decide)
    · apply separate hA e29
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 34) (by decide) (by decide)
    · apply separate hA e29
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 36) (by decide) (by decide)
  by_cases e37 : IsSquare (A*37)
  · refine row4 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply separate hA e37
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 12) (by decide) (by decide)
    · apply separate hA e37
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 13) (by decide) (by decide)
    · apply separate hA e37
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 19) (by decide) (by decide)
    · apply separate hA e37
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 27) (by decide) (by decide)
    · apply separate hA e37
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 30) (by decide) (by decide)
    · apply separate hA e37
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 38) (by decide) (by decide)
    · apply separate hA e37
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 40) (by decide) (by decide)
  by_cases e41 : IsSquare (A*41)
  · refine row4 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · apply separate hA e41
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 12) (by decide) (by decide)
    · apply separate hA e41
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 14) (by decide) (by decide)
    · apply separate hA e41
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 20) (by decide) (by decide)
    · apply separate hA e41
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 28) (by decide) (by decide)
    · apply separate hA e41
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 32) (by decide) (by decide)
    · apply separate hA e41
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 40) (by decide) (by decide)
    · apply separate hA e41
      norm_num [Rat.isSquare_ofNat_iff]
      exact gap (k := 42) (by decide) (by decide)
  exact row0 e4 e5 e10 e20 e25 e29 e37 e41


/-- The dilation used for counting missed positions. -/
theorem dilate (p3 : Pattern 3) {A D k : ℚ} (hA : 0 < A) (hk : 0 < k)
    (a : IsSquare (A/(4*k)-D)) (b : IsSquare (A/(5*k)-D))
    (c : IsSquare (A/(10*k)-D)) (d : IsSquare (A/(20*k)-D)) : False := by
  apply p3 (A/(20*k)-D) (A/(20*k)) (by positivity) d
  · convert c using 1
    field_simp
    ring
  · convert b using 1
    field_simp
    ring
  · convert a using 1
    field_simp
    ring

end Erdos675.Conic
