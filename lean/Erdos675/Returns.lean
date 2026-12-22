import Erdos675.Pell

/-!
# Exact returns for sums of two squares

The positive positions in the block of length nine are 1, 2, 4, 5, 8 and 9.
The explicit identities use integers, then take absolute values. A single
congruence modulo eight excludes the three negative positions.
-/

namespace Erdos675

theorem nine_return {x y : ℕ} (hy : 0 < y)
    (h : x ^ 2 = 1 + 17 * y ^ 2) (hx : x % 17 = 1) (he : 2 ∣ y) :
    IsTranslation E 9 (36 * y ^ 2) := by
  obtain ⟨c,hc⟩ : ∃ c : ℕ, x = 17*c+1 := ⟨x / 17, by omega⟩
  subst x
  have ht : 8 ∣ 36 * y ^ 2 := by
    obtain ⟨z,rfl⟩ := he
    exact ⟨18*z^2, by ring⟩
  have hm := Nat.mod_eq_zero_of_dvd ht
  have hbad (a : ℕ) (ha : a = 3 ∨ a = 6 ∨ a = 7) :
      a ∈ E ↔ a + 36 * y ^ 2 ∈ E := by
    constructor
    · intro h'
      have := bad_residue h'
      omega
    · intro h'
      have hr := bad_residue h'
      rw [Nat.add_mod,hm] at hr
      omega
  have hp : (17*(c : ℤ)+1)^2 = 1 + 17*(y : ℤ)^2 := by exact_mod_cast h
  have hpos : y ^ 2 > 0 := by positivity
  refine ⟨by omega, ?_⟩
  intro a ha hb
  interval_cases a
  · exact iff_of_true ⟨1,0,by decide⟩ ⟨1,6*y,by ring⟩
  · refine iff_of_true ⟨1,1,by decide⟩
      (mem_of_int (17*c+1+y) (17*(c : ℤ)+1-y) ?_)
    push_cast
    linear_combination -2 * hp
  · exact hbad 3 (by decide)
  · exact iff_of_true ⟨2,0,by decide⟩ ⟨2,6*y,by ring⟩
  · refine iff_of_true ⟨2,1,by decide⟩
      (mem_of_int (6*c+2) (24*c+1) ?_)
    push_cast
    apply mul_left_cancel₀ (by decide : (17 : ℤ) ≠ 0)
    linear_combination -36 * hp
  · exact hbad 6 (by decide)
  · exact hbad 7 (by decide)
  · refine iff_of_true ⟨2,2,by decide⟩
      (mem_of_int (6*(c : ℤ)-2) (24*c+2) ?_)
    push_cast
    apply mul_left_cancel₀ (by decide : (17 : ℤ) ≠ 0)
    linear_combination -36 * hp
  · exact iff_of_true ⟨3,0,by decide⟩ ⟨3,6*y,by ring⟩

/-- Every block of length at most nine returns arbitrarily far along any
specified progression of multiples. The shift can be taken to be a square. -/
theorem nine_multiples (n M B : ℕ) (hn : n ≤ 9) (hM : 0 < M) :
    ∃ t : ℕ, B < t ∧ M ∣ t ∧ IsSquare t ∧ IsTranslation E n t := by
  let m := 34 * M * (B+1)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨x,y,hy,h,hx,hd⟩ := pell_period hm
  have h17 : 17 ∣ m := by unfold m; exact ⟨2*M*(B+1),by ring⟩
  have h2 : 2 ∣ m := by unfold m; exact ⟨17*M*(B+1),by ring⟩
  have h1 : x % 17 = 1 := by
    rw [← Nat.mod_mod_of_dvd x h17, hx, Nat.mod_mod_of_dvd 1 h17]
  have h9 := nine_return hy h h1 (h2.trans hd)
  have hB : B+1 ∣ m := dvd_mul_left _ _
  have hM' : M ∣ m := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ht : m ∣ 36 * y ^ 2 := dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _
  refine ⟨36*y^2, Nat.le_of_dvd h9.1 (hB.trans ht), hM'.trans ht, ⟨6*y,by ring⟩,
    h9.1, ?_⟩
  exact fun a h₁ h₂ ↦ h9.2 a h₁ (h₂.trans hn)

end Erdos675
