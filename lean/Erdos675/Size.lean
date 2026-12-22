import Erdos675.Hits

/-!
# Large factors, and a single sparse extension

We use two cutoffs Y and L = Y^(4k). The first filters out all the old
primes, and a product bound controls the number of primes beyond the
second. Only the primes up to L require the averaging argument.
-/

open Finset
namespace Erdos675

theorem size_one {y k i : ℕ} (a : ℕ) (hy : 2 ≤ y) (hi : i ≤ y ^ (4*k)) :
    #(cofactor y i a).primeFactors ≤ 2*y+4*k+1 := by
  let v := cofactor y i a
  have hb : 1 < y := hy
  have hp : 0 < v := Nat.add_pos_left (by decide : 0 < 1) _
  have hw : slope y a * i ≤ y ^ (2*y+4*k) := by
    rw [pow_add,two_mul,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul
      ((Nat.div_le_self _ _).trans (Nat.factorial_le_pow y))
      (Nat.factorial_le_pow y)) hi
  apply (Nat.pow_le_pow_iff_right hb).mp
  calc
    _ = ∏ _p ∈ v.primeFactors, y := by simp [v]
    _ ≤ ∏ p ∈ v.primeFactors, p := prod_le_prod fun _ h ↦ (large_prime h).le
    _ ≤ v := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd v)
    _ ≤ 2 * y ^ (2*y+4*k) := by
      have hw' : 0 < y ^ (2*y+4*k) := by positivity
      unfold v cofactor
      omega
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hy

theorem size_all {n y k i : ℕ} (hn : n ≤ y) (hy : 7 ≤ y) (hk : k ≤ y)
    (hi : i ≤ y ^ (4*k)) :
    #(support n y i) ≤ y^3 := by
  calc
    _ ≤ ∑ a ∈ Icc 1 n, #(cofactor y i a).primeFactors := card_biUnion_le
    _ ≤ ∑ _a ∈ Icc 1 n, (2*y+4*k+1) :=
      sum_le_sum fun a _ ↦ size_one a (by omega) hi
    _ = n * (2*y+4*k+1) := by simp
    _ ≤ y * (7*y) := Nat.mul_le_mul hn (by omega)
    _ ≤ y * (y*y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hy)
    _ = y^3 := by ring

/-- For fixed n,k the averaging bound is only logarithmic in the
auxiliary parameter. Taking a square leaves a convenient linear margin. -/
private lemma margin (b n k : ℕ) :
    ∃ R : ℕ, 7 ≤ R ∧ b ≤ R ∧ n ≤ R ∧ k ≤ R ∧
      (b : ℝ) + 2 * n * (1 + Real.log (((R^k)^(4*k) : ℕ) : ℝ)) ≤ R := by
  let z := b + n + k + 7 + 2*n + 16*n*k*k
  have hz : 7 ≤ z := by unfold z; omega
  have hz' : z ≤ z^2 := Nat.le_self_pow (by decide) _
  refine ⟨z^2, hz.trans hz', le_trans ?_ hz', le_trans ?_ hz', le_trans ?_ hz', ?_⟩
  · unfold z; omega
  · unfold z; omega
  · unfold z; omega
  have hp : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have he : (b : ℝ) + 2*n + 16*n*k*k ≤ z := by
    exact_mod_cast (show b + 2*n + 16*n*k*k ≤ z by unfold z; omega)
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hl : Real.log z ≤ z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc
    _ ≤ (b : ℝ) + 2*n * (1 + (4*k) * (k * (2 * z))) := by gcongr
    _ = (b : ℝ) + 2*n + 16*n*k*k*z := by ring
    _ ≤ ((b : ℝ) + 2*n + 16*n*k*k)*z := by
      linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (b : ℝ)+2*n by positivity)]
    _ ≤ (z : ℝ)^2 := by rw [sq]; gcongr

def upTo (s : Finset ℕ) (x : ℕ) : Finset ℕ := {p ∈ s | p ≤ x}

lemma card_upTo_mono {s t : Finset ℕ} (h : s ⊆ t) (x : ℕ) :
    #(upTo s x) ≤ #(upTo t x) :=
  card_le_card (filter_subset_filter _ h)

/-- The invariant for one step. The previous stages together have at most
b primes. All factors introduced here exceed b^k. -/
structure Stage (k b : ℕ) where
  y : ℕ
  i : ℕ
  i_pos : 0 < i
  k_le : k ≤ y
  old : b^k ≤ y
  bound : ∀ x : ℕ, b^k ≤ x → (b + #(upTo (support k y i) x))^k ≤ x

theorem stage_exists (k b : ℕ) (hk : 0 < k) : Nonempty (Stage k b) := by
  obtain ⟨R,hR,hb,_,hkr,marginR⟩ := margin b k k
  let y := R^k
  let L := y^(4*k)
  have hy : R ≤ y := Nat.le_self_pow hk.ne' _
  have h7 : 7 ≤ y := hR.trans hy
  have hL : 0 < L := pow_pos (by omega) _
  have hky : k ≤ y := hkr.trans hy
  obtain ⟨i,hi,hfew⟩ := few_small k y hL
  let s := support k y i
  have hsmall : b + #{p ∈ Icc 1 L | p ∈ s} ≤ R := by
    have e : (b : ℝ) + (#{p ∈ Icc 1 L | p ∈ s} : ℝ) ≤ R :=
      (add_le_add_right hfew _).trans marginR
    exact_mod_cast e
  have hall : b + #s ≤ y^4 := by
    have h := size_all hky h7 hky (mem_Icc.mp hi).2
    have hby := hb.trans hy
    calc
      _ ≤ y^3 + y^3 := Nat.add_le_add (hby.trans (Nat.le_self_pow (by decide) _)) h
      _ = y^3 * 2 := by ring
      _ ≤ y^3 * y := Nat.mul_le_mul_left _ (by omega)
      _ = y^4 := by ring
  refine ⟨⟨y,i,(mem_Icc.mp hi).1,hky,Nat.pow_le_pow_left hb _,?_⟩⟩
  intro x hx
  by_cases hxy : x < y
  · have emp : upTo s x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have hy' := (support_prime (mem_filter.mp hp).1).1
      exact (not_le_of_gt (hxy.trans hy')) (mem_filter.mp hp).2
    change (b + #(upTo s x))^k ≤ x
    simpa [emp] using hx
  by_cases hxl : x ≤ L
  · have hs : upTo s x ⊆ {p ∈ Icc 1 L | p ∈ s} := by
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(support_prime hm).2.pos,hp.trans hxl⟩,hm⟩
    exact (Nat.pow_le_pow_left
      ((Nat.add_le_add_left (card_le_card hs) b).trans hsmall) k).trans (not_lt.mp hxy)
  · have he : b + #(upTo s x) ≤ y^4 :=
      (Nat.add_le_add_left (card_le_card (filter_subset _ s)) b).trans hall
    refine le_trans (Nat.pow_le_pow_left he k) ?_
    rw [← pow_mul]
    exact (not_le.mp hxl).le

noncomputable def stage (k b : ℕ) : Stage (k+1) b :=
  Classical.choice (stage_exists (k+1) b (Nat.succ_pos k))

end Erdos675
