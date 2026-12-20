import SquareDrift.Cover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SquareDrift
open Finset
variable {R L a c r : ℕ} {T B : Finset ℕ}

/-- Clean central points lose at most nineteen positions per bad position. -/
theorem clean (a L : ℕ) (B : Finset ℕ) (small : 32 * #B < L) :
    ∃ T : Finset ℕ, L ≤ #T ∧ T ⊆ Ico (a+7*L) (a+9*L) ∧
      Disjoint T B ∧ ∀ c ∈ Ico a (a+16*L), ∀ r ≤ L,
      2*r+1 ≤ 6 * #(B ∩ ball c r) → Disjoint T (ball c r) := by
  let S := (Ico a (a+16*L) ×ˢ range (L+1)).filter
    fun p => 2*p.2+1 ≤ 6 * #(B ∩ ball p.1 p.2)
  obtain ⟨U,hu,hU⟩ := cover B S (fun _ h => (mem_filter.mp h).2)
  let C := Ico (a+7*L) (a+9*L)
  refine ⟨C \ (U ∪ B), ?_, sdiff_subset,?_,?_⟩
  · have s := card_sdiff_add_card_inter C (U ∪ B)
    have k := (card_le_card (inter_subset_right (s₁ := C) (s₂ := U ∪ B))).trans
      (card_union_le U B)
    have e : #C = 2*L := by unfold C; rw [Nat.card_Ico]; omega
    omega
  · exact disjoint_left.mpr fun _ h b => (mem_sdiff.mp h).2 (mem_union_right _ b)
  · intro x hx d hd h
    have mem : (x,d) ∈ S := mem_filter.mpr ⟨mem_product.mpr
      ⟨hx,mem_range.mpr (by omega)⟩, h⟩
    exact disjoint_left.mpr fun _ h1 h2 =>
      (mem_sdiff.mp h1).2 (mem_union_left _ (hU (x,d) mem h2))

/-- A shortest symmetric jump has either small radius or no clean point
in its entire span. -/
theorem jump (hR : 0 < R) (large : 4*R ≤ L) (hc : L ≤ c) (small : 32 * #B < L) :
    ∃ r, R ≤ r ∧ r ≤ L ∧ c-r ∉ B ∧ c+r ∉ B ∧
      (r ≤ 2*R ∨ 2*r+1 ≤ 6 * #(B ∩ ball c r)) := by
  let J := (Icc R L).filter fun j => c-j ∉ B ∧ c+j ∉ B
  have ne : J.Nonempty := by
    by_contra h
    have blocked (k) (hk : R ≤ k) (ht : k < L) : c-k ∈ B ∨ c+k ∈ B := by
      by_contra! e
      exact h ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,ht.le⟩,e⟩⟩
    have le := (count_blocked blocked hc).trans (card_le_card inter_subset_left)
    omega
  let r := J.min' ne
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp (min'_mem J ne)
  rw [mem_Icc] at hr
  have b (k) (hk : R ≤ k) (ht : k < r) : c-k ∈ B ∨ c+k ∈ B := by
    by_contra! e
    exact (not_le.mpr ht) (min'_le J k (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,ht.le.trans hr.2⟩,e⟩))
  have le := count_blocked b (hr.2.trans hc)
  exact ⟨r,hr.1,hr.2,hl,hu,by omega⟩

def cost (T : Finset ℕ) (c : ℕ) : ℤ := ∑ x ∈ T, (gap c x : ℤ)

theorem cost_bend (T : Finset ℕ) (hr : r ≤ c) :
    cost T (c-r) + cost T (c+r) - 2 * cost T c ≤ (#(T ∩ ball c r) : ℤ) * (2*r) := by
  have lim (x : ℕ) :
      (gap (c-r) x : ℤ) + gap (c+r) x - 2 * gap c x ≤
        if x ∈ ball c r then 2*(r : ℤ) else 0 := by
    simp only [gap,mem_ball]
    split <;> omega
  unfold cost
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply (sum_le_sum (fun x _ => lim x)).trans
  rw [← sum_filter,show T.filter (· ∈ ball c r) = T ∩ ball c r by ext; simp,
    sum_const,nsmul_eq_mul]

theorem cost_bound (T : Finset ℕ) (hR : 0 < R) (hr : r ≤ c)
    (h : r ≤ 2*R ∨ Disjoint T (ball c r)) :
    cost T (c-r) + cost T (c+r) - 2 * cost T c ≤ 20 * (R:ℤ)^2 := by
  apply (cost_bend T hr).trans
  rcases h with h|h
  · have h1 : #(T ∩ ball c r) ≤ 5*R := by
      have h2 : #(T ∩ ball c r) ≤ #(ball c r) := card_le_card inter_subset_right
      unfold ball at h2 ⊢; rw [Nat.card_Icc] at h2
      omega
    have h2 : (↑(#(T ∩ ball c r)) : ℤ) ≤ 5*R := by omega
    have h3 : 2*(r:ℤ) ≤ 4*R := by omega
    nlinarith [mul_le_mul h2 h3 (by omega) (by omega)]
  · rw [disjoint_iff_inter_eq_empty.mp h,card_empty]
    simp
end SquareDrift
