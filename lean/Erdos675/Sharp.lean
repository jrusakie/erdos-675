import Erdos675.Defs
import Mathlib.Tactic.FieldSimp

/-! Reduction of the low offsets to rational points on five elliptic curves.
The rational point bounds are hypotheses, proved by descent in the paper. -/
namespace Erdos675.Sharp

def Point (a b x y : ℚ) : Prop := y^2 = x * (x+a) * (x+b)
def NoPositive (a b : ℚ) : Prop := ∀ x y, Point a b x y → 0 < x → False
def Low (s q k : ℚ) : Prop := ∃ w : ℚ, w^2 = s * (1/k-q)

theorem triple {s q i j k d a b : ℚ} (hi : Low s q i) (hj : Low s q j)
    (hk : Low s q k) (ea : d^2 * s * (1/j - 1/k) = a)
    (eb : d^2 * s * (1/i - 1/k) = b)
    (pos : 0 < d^2 * s * (1/k-q)) (bound : NoPositive a b) : False := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  obtain ⟨w,hw⟩ := hk
  apply bound _ (d^3*u*v*w) _ pos
  unfold Point
  simp only [mul_pow, hu, hv, hw, ← ea, ← eb]
  ring

theorem one {q : ℚ} (hq : q ≤ 1/10) (a : Low 1 q 2) (b : Low 1 q 5)
    (c : Low 1 q 8) (bound : NoPositive 30 150) : False :=
  triple (d := 20) a b c (by norm_num) (by norm_num) (by linarith) bound

theorem two {q : ℚ} (hq : q ≤ 1/10) (a : Low 2 q 1) (b : Low 2 q 4)
    (c : Low 2 q 9) (bound : NoPositive 10 64) : False :=
  triple (d := 6) a b c (by norm_num) (by norm_num) (by linarith) bound

theorem five {q : ℚ} (hq : q ≤ 1/10) (a : Low 5 q 1) (b : Low 5 q 2)
    (c : Low 5 q 4) (bound : NoPositive 5 15) : False :=
  triple (d := 2) a b c (by norm_num) (by norm_num) (by linarith) bound

theorem ten {q : ℚ} (hq : q ≤ 1/9) (a : Low 10 q 1) (b : Low 10 q 2)
    (c : Low 10 q 4) (bound : NoPositive 10 30) : False :=
  triple (d := 2) a b c (by norm_num) (by norm_num) (by linarith) bound

theorem four_offsets {q s : ℚ} (hs : 0 < s) (hq : 0 < q) (h : q < 1/10)
    (a : Low s q 1) (b : Low s q 2) (c : Low s q 5) (d : Low s q 10)
    (bound : ∀ x y, Point 5 32 x y → 0 < x → x < 4 → False) : False := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨w,hw⟩ := c
  obtain ⟨z,hz⟩ := d
  have pq : 0 < 1-q := by linarith
  have pu : u^2 ≠ 0 := by rw [hu, div_one]; exact (mul_pos hs pq).ne'
  let x := (4-40*q)/(1-q)
  have ex : x = 40*z^2/u^2 := by
    unfold x
    rw [hu,hz]
    field_simp
    ring
  have ey : x+5 = 45*w^2/u^2 := by
    unfold x
    rw [hu,hw]
    field_simp
    ring
  have ez : x+32 = 72*v^2/u^2 := by
    unfold x
    rw [hu,hv]
    field_simp
    ring
  apply bound x (360*z*w*v/u^3)
  · unfold Point
    rw [ey,ez,ex]
    ring
  · exact div_pos (by linarith) pq
  · exact (div_lt_iff₀ pq).mpr (by linarith)

end Erdos675.Sharp
