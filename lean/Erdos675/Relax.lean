import Erdos675.Transfer

/-!
# Relaxing the sums-of-two-squares condition on a sparse tail

The set of exceptions is confined to primes exceeding any prescribed
threshold B. All shifts obtained by the construction are for the relaxed
set. The shifts need not remain bounded as B grows.
-/

open Filter
open scoped Classical
noncomputable section
namespace Erdos675

def exceptions (B : ℕ) : Set ℕ := {p | B < p ∧ p ∈ U ∧ p % 4 = 3}

def relaxed (B : ℕ) : Set ℕ := {m | ∀ q : ℕ, q.Prime → q % 4 = 3 →
  q ∉ exceptions B → Even (padicValNat q m)}

theorem exception_sparse (B r : ℕ) :
    ∀ᶠ x in atTop, (portion (exceptions B) x).card ^ r ≤ x := by
  filter_upwards [U_sparse r] with x hx
  refine le_trans (Nat.pow_le_pow_left (Finset.card_le_card ?_) r) hx
  intro p hp
  obtain ⟨hl,_,hU,_⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hl,hU⟩

theorem E_subset_relaxed (B : ℕ) : E ⊆ relaxed B := by
  intro m hm q hq h3 _
  by_cases hd : q ∣ m
  · rcases Nat.eq_zero_or_pos m with rfl|h
    · simp
    exact Nat.eq_sq_add_sq_iff.mp hm q (Nat.mem_primeFactors.mpr ⟨hq,hd,h.ne'⟩) h3
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    exact ⟨0,rfl⟩

theorem agree_initial {m B : ℕ} (hm : m ≤ B) :
    m ∈ relaxed B ↔ m ∈ E := by
  refine ⟨fun h ↦ Nat.eq_sq_add_sq_iff.mpr ?_,fun h ↦ E_subset_relaxed B h⟩
  intro q hq h3
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hq
  exact h q hp h3 (fun he ↦ he.1.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hm))

theorem relaxed_returns (B : ℕ) : HasTranslationProperty (relaxed B) := by
  intro n
  let j := n+B
  let s := entry j
  refine ⟨shift s.y s.i, ?_, ?_⟩
  · have := s.i_pos
    have := Nat.factorial_pos s.y
    show 0 < s.y.factorial * s.y.factorial * s.i
    positivity
  intro a ha han
  have hj : a ≤ j+1 := by unfold j; omega
  have hb : B ≤ s.y := le_trans (by unfold j; omega : B ≤ j+1) s.k_le
  have hv (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (hne : p ∉ exceptions B) :
      padicValNat p (a + shift s.y s.i) = padicValNat p a := by
    let : Fact p.Prime := ⟨hp⟩
    have hm : cofactor s.y s.i a ≠ 0 := by unfold cofactor; omega
    have hnd : ¬ p ∣ cofactor s.y s.i a := by
      intro hd
      have h := Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩
      exact hne ⟨hb.trans_lt (large_prime h),⟨j,mem_support.mpr ⟨a,Finset.mem_Icc.mpr
        ⟨ha,hj⟩,h⟩⟩,h3⟩
    rw [shift_identity ha (hj.trans s.k_le),padicValNat.mul (by omega : a ≠ 0) hm,
      padicValNat.eq_zero_of_not_dvd hnd,add_zero]
  constructor
  · intro h p hp h3 hn
    rw [hv p hp h3 hn]
    exact h p hp h3 hn
  · intro h p hp h3 hn
    rw [← hv p hp h3 hn]
    exact h p hp h3 hn

end Erdos675
