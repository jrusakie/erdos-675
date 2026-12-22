import Erdos675.Defs
import Mathlib.FieldTheory.Finite.Basic

/-!
# An elementary obstruction including prime powers

The two representatives argument is due to Liu, with the prime
square scale obtained by Gupta. We take centred representatives and
reflect the larger coordinate. The proof then works on every slice
consisting of a fixed even power of the inert prime times the variable.
-/

namespace Erdos675

/-- Two different members of a nonzero residue class below p² rule
out a shift whose negative has that residue. -/
theorem witnesses {p t a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ p^2)
    (ea : a ∈ E) (eb : b ∈ E) (da : p ∣ a+t) (db : p ∣ b+t)
    (force : ∀ m : ℕ, 0 < m → m ≤ p^2 → m ∈ E → p ∣ m+t → p^2 ∣ m+t) :
    False := by
  have hd := Nat.dvd_sub (force b (ha.trans hab) hb eb db) (force a ha (hab.le.trans hb) ea da)
  rw [Nat.add_sub_add_right] at hd
  have := Nat.le_of_dvd (by omega : 0 < b-a) hd
  omega

private lemma reflect {p t x y : ℕ} (h3 : p % 4 = 3)
    (hx : x ≤ p / 2) (hy : y ≤ x) (hdiv : p ∣ x ^ 2 + y ^ 2 + t)
    (force : ∀ m : ℕ, 0 < m → m ≤ p^2 → m ∈ E → p ∣ m+t → p^2 ∣ m+t) :
    p ∣ t := by
  rcases Nat.eq_zero_or_pos x with he|he
  · have hy' : y = 0 := by omega
    simpa [he,hy'] using hdiv
  have hp : x < p-x := by omega
  have hp' : p-x+x=p := by omega
  have hlt : x^2 + y^2 < (p-x)^2 + y^2 := by gcongr
  have hb : (p-x)^2 + y^2 ≤ p^2 := by
    calc
      _ ≤ (p-x)^2 + x^2 := by gcongr
      _ ≤ (p-x+x)^2 := by nlinarith
      _ = p^2 := by rw [hp']
  have hdiv' : p ∣ (p-x)^2 + y^2 + t := by
    apply (Nat.dvd_add_left (show p ∣ 2*p*x from
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mp
    rw [show (p-x)^2 + y^2 + t + 2*p*x = x^2 + y^2 + t + p^2 by
      have hh := congrArg (fun z : ℕ ↦ z^2) hp'
      nlinarith [congrArg (fun z : ℕ ↦ z*x) hp']]
    exact dvd_add hdiv (dvd_pow (dvd_refl _) (by decide : 2 ≠ 0))
  exact (witnesses (by positivity) hlt hb ⟨x,y,rfl⟩ ⟨p-x,y,rfl⟩ hdiv hdiv' force).elim

private theorem local_force {p t : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (force : ∀ m : ℕ, 0 < m → m ≤ p^2 → m ∈ E → p ∣ m+t → p^2 ∣ m+t) :
    p^2 ∣ t := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : p ∣ p - t % p + t := by
    have := Nat.mod_lt t hp.pos
    have ht := Nat.mod_add_div t p
    exact ⟨1+t/p, by rw [mul_add,mul_one]; omega⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := Nat.sq_add_sq_modEq p (p - t % p)
  have he := ((hxy.add_right t).dvd_iff (dvd_refl _)).mpr hr
  have hd : p ∣ t := by
    rcases le_total y x with h|h
    · exact reflect h3 hx h he force
    · rw [add_comm (x^2)] at he
      exact reflect h3 hy h he force
  have hp' := hp.pos
  exact (Nat.dvd_add_right (dvd_refl (p^2))).mp
    (force _ (by positivity) le_rfl ⟨p,0,by simp⟩
      (dvd_add (dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)) hd))

/-- If p = 3 mod 4, every even power of p up to n divides the shift.
Only preservation of the positive positions is used. -/
theorem even_powers {n t p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (ht : ∀ a : ℕ, 1 ≤ a → a ≤ n → a ∈ E → a + t ∈ E)
    (r : ℕ) (hr : p^(2*r) ≤ n) : p^(2*r) ∣ t := by
  let : Fact p.Prime := ⟨hp⟩
  have hp' := hp.pos
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, pow_add] at hr ⊢
    obtain ⟨s,rfl⟩ := ih ((Nat.le_mul_of_pos_right _ (by positivity : 0 < p^2)).trans hr)
    refine Nat.mul_dvd_mul_left _ (local_force hp h3 ?_)
    intro m hm hm' he hd
    have hmul : p^(2*r)*m ∈ E := by
      obtain ⟨u,v,h⟩ := he
      exact Nat.sq_add_sq_mul
        (show p^(2*r) = (p^r)^2 + 0^2 by rw [mul_comm 2 r,pow_mul]; simp) h
    have hv := ht _ (by positivity : 0 < p^(2*r)*m) ((Nat.mul_le_mul_left _ hm').trans hr) hmul
    rw [← mul_add] at hv
    have hNZ : 0 < m+s := by omega
    have heven := Nat.eq_sq_add_sq_iff.mp hv p (Nat.mem_primeFactors.mpr
      ⟨hp,dvd_mul_of_dvd_right hd _,by positivity⟩) h3
    rw [padicValNat.mul (by positivity) hNZ.ne',padicValNat.prime_pow] at heven
    obtain ⟨k,hk⟩ := heven
    have hne := (dvd_iff_padicValNat_ne_zero hNZ.ne').mp hd
    exact (pow_dvd_pow p (by omega : 2 ≤ padicValNat p (m+s))).trans pow_padicValNat_dvd

end Erdos675
