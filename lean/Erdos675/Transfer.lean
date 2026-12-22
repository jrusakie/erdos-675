import Erdos675.Rows

/-!
# Transfer of all unprotected valuations

There are two disjoint sparse sets of primes. For either one, every set
defined on positive integers by the prime valuations outside that set
has the translation property. We can also partition the primes by
modifying a given colouring only on the union of the two sparse sets.
-/

open Filter Finset
open scoped Classical
noncomputable section
namespace Erdos675

def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}

def side (c : ℕ) : Set ℕ := {p | ∃ n : ℕ, p ∈ row (2*n+c)}

lemma side_subset (c : ℕ) : side c ⊆ U := by
  rintro p ⟨n,h⟩
  exact ⟨_,h⟩

lemma separate : Disjoint (side 0) (side 1) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨n,hn⟩ ⟨m,hm⟩
  have := row_unique hn hm
  omega

/-- All indices in a block are multiplied by integers supported on the
chosen side. There is a common additive shift, with no change of scale. -/
theorem multiplicative_return (c n : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n →
      ∃ m ∈ composedOf (side c), a + t = a * m := by
  let j := 2*n+c
  let s := entry j
  refine ⟨shift s.y s.i, ?_, ?_⟩
  · have hi := s.i_pos
    have := Nat.factorial_pos s.y
    show 0 < s.y.factorial * s.y.factorial * s.i
    positivity
  intro a ha han
  have hj : a ≤ j+1 := by unfold j; omega
  have hy : a ≤ s.y := hj.trans s.k_le
  refine ⟨cofactor s.y s.i a, ⟨by unfold cofactor; omega, ?_⟩,
    shift_identity ha hy _⟩
  intro p hp hd
  refine ⟨n, mem_support.mpr ⟨a,mem_Icc.mpr ⟨ha,hj⟩,?_⟩⟩
  exact Nat.mem_primeFactors.mpr ⟨hp,hd,by unfold cofactor; omega⟩

theorem valuation_return (c n : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n →
      ∀ p : ℕ, p.Prime → p ∉ side c →
        padicValNat p (a+t) = padicValNat p a := by
  obtain ⟨t,ht,h⟩ := multiplicative_return c n
  refine ⟨t,ht,?_⟩
  intro a ha han p hp hpc
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm,he⟩ := h a ha han
  have hnd : ¬ p ∣ m := fun hd ↦ hpc (hm.2 p hp hd)
  rw [he,padicValNat.mul (by omega : a ≠ 0) hm.1.ne',
    padicValNat.eq_zero_of_not_dvd hnd,add_zero]

theorem valuation_transfer (A : Set ℕ) (c : ℕ)
    (h : ∀ a b : ℕ, 0 < a → 0 < b →
      (∀ p : ℕ, p.Prime → p ∉ side c → padicValNat p b = padicValNat p a) →
      (a ∈ A ↔ b ∈ A)) : HasTranslationProperty A := by
  intro n
  obtain ⟨t,ht,he⟩ := valuation_return c n
  exact ⟨t,ht,fun a ha han ↦ h a (a+t) ha (by omega) (he a ha han)⟩

theorem semigroup_return {c : ℕ} {P : Set ℕ} (hP : side c ⊆ P) :
    HasTranslationProperty (composedOf P) := by
  intro n
  obtain ⟨t,ht,h⟩ := multiplicative_return c n
  refine ⟨t,ht,?_⟩
  intro a ha han
  obtain ⟨m,hm,he⟩ := h a ha han
  rw [he]
  refine ⟨fun h₁ ↦ ⟨Nat.mul_pos ha hm.1,?_⟩,fun h₂ ↦ ⟨ha,?_⟩⟩
  · intro p hp hd
    exact (hp.dvd_mul.mp hd).elim (h₁.2 p hp) (fun h' ↦ hP (hm.2 p hp h'))
  · exact fun p hp hd ↦ h₂.2 p hp (dvd_mul_of_dvd_left hd _)

def other (P : Set ℕ) : Set ℕ := {p : ℕ | p.Prime} \ P
def recolour (P : Set ℕ) : Set ℕ := (P \ U) ∪ side 0

lemma recolour_primes {P : Set ℕ} (hP : P ⊆ {p : ℕ | p.Prime}) :
    recolour P ⊆ {p : ℕ | p.Prime} := by
  rintro p (⟨h,-⟩|h)
  · exact hP h
  · exact U_primes (side_subset _ h)

theorem both_colours (P : Set ℕ) :
    HasTranslationProperty (composedOf (recolour P)) ∧
    HasTranslationProperty (composedOf (other (recolour P))) := by
  refine ⟨semigroup_return (c := 0) (fun _ hp ↦ Or.inr hp),semigroup_return (c := 1) ?_⟩
  intro p hp
  have hU := side_subset _ hp
  refine ⟨U_primes hU,?_⟩
  rintro (⟨-,h⟩|h)
  · exact h hU
  · exact Set.disjoint_left.mp separate h hp

theorem sparse_recolouring (P : Set ℕ) {p : ℕ} (hp : p ∉ U) :
    (p ∈ recolour P ↔ p ∈ P) ∧ (p ∈ other (recolour P) ↔ p ∈ other P) := by
  have hs : p ∉ side 0 := fun h ↦ hp (side_subset _ h)
  simp [other,recolour,hp,hs]

end Erdos675
