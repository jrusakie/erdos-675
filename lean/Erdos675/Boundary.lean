import Erdos675.Orthogonal

/-!
# An exact boundary term for a truncated product

The family D can be any down-set. In the application, the members have
bounded sum of log moduli. Forcing the event at i cancels pairs S and
S ∪ {i} and leaves just the sets at the upper boundary in direction i.
-/

open Finset
noncomputable section
namespace Erdos675.Kernel

variable {J : Type*} [DecidableEq J]

def ClosedBelow (D : Finset (Finset J)) : Prop :=
  ∀ S ∈ D, ∀ T ⊆ S, T ∈ D

def boundary (D : Finset (Finset J)) (i : J) : Finset (Finset J) :=
  {S ∈ D | i ∉ S ∧ insert i S ∉ D}

theorem projection_at_hit (z : J → ℝ) (D : Finset (Finset J))
    (hD : ClosedBelow D) (i : J) (ω : J → Bool) (hh : ω i = true) :
    proj z D ω = proj z (boundary D i) ω := by
  let L := D.filter (fun S ↦ i ∉ S)
  let A := L.filter (fun S ↦ insert i S ∈ D)
  let B := D.filter (fun S ↦ i ∈ S)
  have he : (∑ S ∈ A, -mon z S ω) = ∑ T ∈ B, mon z T ω := by
    refine sum_bij' (fun S _ ↦ insert i S) (fun T _ ↦ T.erase i) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      exact mem_filter.mpr ⟨(mem_filter.mp hs).2, mem_insert_self _ _⟩
    · intro T ht
      obtain ⟨hd,hi⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hD T hd _ (erase_subset _ _),
        notMem_erase i T⟩, (insert_erase hi).symm ▸ hd⟩
    · exact fun S hs ↦ erase_insert ((mem_filter.mp (mem_filter.mp hs).1).2)
    · exact fun T ht ↦ insert_erase (mem_filter.mp ht).2
    · intro S hs
      have h := (mem_filter.mp (mem_filter.mp hs).1).2
      simp only [mon,prod_insert h,term,hh,ite_true,neg_mul,one_mul]
  have hpart : (∑ S ∈ B, mon z S ω) + ∑ S ∈ L, mon z S ω = proj z D ω :=
    sum_filter_add_sum_filter_not D (fun S ↦ i ∈ S) _
  have hrest : (∑ S ∈ A, mon z S ω) + proj z (boundary D i) ω =
      ∑ S ∈ L, mon z S ω := by
    have eq : boundary D i = L.filter (fun S ↦ insert i S ∉ D) := by
      ext S
      simp [boundary,L,and_assoc]
    rw [eq]
    exact sum_filter_add_sum_filter_not L (fun S ↦ insert i S ∈ D) _
  rw [← hpart, ← he, sum_neg_distrib, ← hrest]
  ring

variable [Fintype J]

theorem boundary_mass (ρ z : J → ℝ) (h : ∀ i, (1 - ρ i)*z i = ρ i)
    (D : Finset (Finset J)) (hD : ClosedBelow D) (i : J) :
    (∑ ω, mass ρ {i} ω * (proj z D ω)^2) = ρ i * total z (boundary D i) := by
  have hd : ∀ S ∈ boundary D i, Disjoint {i} S :=
    fun S hs ↦ disjoint_singleton_left.mpr ((mem_filter.mp hs).2.1)
  have hm := square_mass ρ z h {i} _ hd
  rw [prod_singleton] at hm
  rw [← hm]
  apply sum_congr rfl
  intro ω _
  cases he : ω i with
  | true => rw [projection_at_hit z D hD i ω he]
  | false =>
    have hz : mass ρ {i} ω = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [factor,he]
    rw [hz,zero_mul,zero_mul]

end Erdos675.Kernel
