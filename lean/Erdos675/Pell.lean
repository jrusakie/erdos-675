import Erdos675.Defs

/-!
# An unbounded family of nine-term returns

The norm identity is X² = 1 + 17 Y². A finite orbit modulo any prescribed
modulus allows us to make Y divisible by that modulus. We use 36 Y² for
the shift, and impose X = 1 mod 17 and Y = 0 mod 2 at the same time.
-/

namespace Erdos675
open Function

/-- An injective self-map on a finite state space returns to the starting point. -/
theorem finite_return {α : Type*} [Finite α] (f : α → α) (hf : Injective f) (x : α) :
    ∃ k : ℕ, 0 < k ∧ f^[k] x = x := by
  have aux (i j : ℕ) (h : i < j) (e : f^[i] x = f^[j] x) :
      ∃ k : ℕ, 0 < k ∧ f^[k] x = x := by
    refine ⟨j-i, by omega, hf.iterate i ?_⟩
    rw [← iterate_add_apply, Nat.add_sub_of_le h.le, ← e]
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ f^[k] x)
  rcases lt_or_gt_of_ne h with h | h
  · exact aux i j h e
  · exact aux j i h e.symm

def step {R : Type*} [Semiring R] (p : R × R) : R × R :=
  (33*p.1 + 136*p.2, 8*p.1 + 33*p.2)

private lemma reversible (m : ℕ) :
    Injective (step : ZMod m × ZMod m → ZMod m × ZMod m) := by
  let g : ZMod m × ZMod m → ZMod m × ZMod m :=
    fun p ↦ (33*p.1 - 136*p.2, 33*p.2 - 8*p.1)
  have he : LeftInverse g step := by
    intro p
    ext <;> simp only [g, step] <;> ring
  exact he.injective

def point (k : ℕ) : ℕ × ℕ := step^[k] (1,0)

lemma point_prop (k : ℕ) :
    (point k).1 ^ 2 = 1 + 17 * (point k).2 ^ 2 ∧ k ≤ (point k).2 := by
  induction k with
  | zero => simp [point]
  | succ k ih =>
    rw [show point (k+1) = step (point k) from iterate_succ_apply' step k _]
    have h := ih.1
    have hx : 0 < (point k).1 := Nat.pos_of_ne_zero (by intro hc; rw [hc] at h; simp at h; omega)
    simp only [step]
    constructor
    · nlinarith
    · have := ih.2
      omega

private lemma point_mod (k m : ℕ) :
    (((point k).1 : ZMod m), ((point k).2 : ZMod m)) = step^[k] (1,0) := by
  induction k with
  | zero => simp [point]
  | succ k ih =>
    rw [show point (k+1) = step (point k) from iterate_succ_apply' step k _,
      iterate_succ_apply', ← ih]
    ext <;> simp [step]

theorem pell_period {m : ℕ} (hm : 0 < m) :
    ∃ x y : ℕ, 0 < y ∧ x ^ 2 = 1 + 17 * y ^ 2 ∧ x % m = 1 % m ∧ m ∣ y := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨k,hk,h⟩ := finite_return step (reversible m) (1,0)
  rw [← point_mod] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  refine ⟨(point k).1,(point k).2,hk.trans_le (point_prop k).2, (point_prop k).1,
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp ?_, (ZMod.natCast_eq_zero_iff _ _).mp hy⟩
  simpa only [Nat.cast_one] using hx

end Erdos675
