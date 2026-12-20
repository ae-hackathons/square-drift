import SquareDrift.Bands

namespace SquareDrift
open Finset
noncomputable section
open scoped Classical

/-- (center, half-length). The two nonempty adjacent blocks have the
same length and exactly the same count of each Boolean letter. -/
def SquareAt (w : List Bool) (i r : ℕ) : Prop :=
  0 < r ∧ r ≤ i ∧ i + r ≤ w.length ∧
    ∀ b : Bool, ((w.drop (i-r)).take r).count b = ((w.drop i).take r).count b

def occurrences (w : List Bool) : Finset (ℕ × ℕ) :=
  (range w.length ×ˢ range (w.length+1)).filter fun p => SquareAt w p.1 p.2

@[simp] lemma mem_occ {w : List Bool} {i r : ℕ} :
    (i,r) ∈ occurrences w ↔ SquareAt w i r := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    have ⟨a,b,c,_⟩ := h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,h⟩

def pref (w : List Bool) (i : ℕ) : ℤ := (w.take i).count true

theorem binary_pref (w : List Bool) : Binary (pref w) := by
  intro i
  unfold pref
  rw [List.take_succ,List.count_append]
  cases w[i]? with
  | none => simp
  | some b => cases b <;> simp

lemma partition_bits (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [List.count_cons] <;> omega

theorem exact_test (w : List Bool) (i r : ℕ) :
    SquareAt w i r ↔ 0 < r ∧ r ≤ i ∧ i+r ≤ w.length ∧ bend (pref w) i r = 0 := by
  unfold SquareAt
  refine and_congr_right fun _ => and_congr_right fun hr => and_congr_right fun he => ?_
  have l : pref w i = pref w (i-r) + (((w.drop (i-r)).take r).count true : ℤ) := by
    have e := List.take_add (l := w) (i := i-r) (j := r)
    rw [Nat.sub_add_cancel hr] at e
    unfold pref
    rw [e,List.count_append,Nat.cast_add]
  have u : pref w (i+r) = pref w i + (((w.drop i).take r).count true : ℤ) := by
    unfold pref; rw [List.take_add,List.count_append,Nat.cast_add]
  have x := partition_bits ((w.drop (i-r)).take r)
  have y := partition_bits ((w.drop i).take r)
  rw [List.length_take,List.length_drop] at x y
  unfold bend
  constructor
  · intro h
    have := h true
    omega
  · intro h b
    cases b <;> omega

/-- Occurrences at half-lengths up to K. -/
def through (w : List Bool) (K : ℕ) :=
  (occurrences w).filter (fun p => p.2 ≤ K)

theorem add_band (w : List Bool) (m k : ℕ) :
    #(through w m) + #(centers (pref w) w.length (m+1) k) ≤ #(through w k)
      ∨ k < m := by
  by_cases hmk : k < m
  · exact Or.inr hmk
  left
  let T := through w k \ through w m
  have sub : through w m ⊆ through w k := by
    intro p hp
    obtain ⟨h,u⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,by omega⟩
  have le : centers (pref w) w.length (m+1) k ⊆ T.image Prod.fst := by
    intro i hi
    obtain ⟨_,b,c,r,lo,up,h⟩ := mem_filter.mp hi
    have e : (i,r) ∈ occurrences w :=
      mem_occ.mpr ((exact_test w i r).mpr ⟨by omega,by omega,by omega,h⟩)
    refine mem_image.mpr ⟨(i,r),mem_sdiff.mpr ⟨mem_filter.mpr ⟨e,up⟩,?_⟩,rfl⟩
    intro a
    have : r ≤ m := (mem_filter.mp a).2
    omega
  have lc : #(centers (pref w) w.length (m+1) k) ≤ #T := (card_le_card le).trans card_image_le
  have eq : #T + #(through w m) = #(through w k) := by
    have s := card_sdiff_add_card_inter (through w k) (through w m)
    rwa [inter_eq_right.mpr sub] at s
  omega

/-- Each new band contributes at least length/8192. The cutoff is
uniform in the word and in all lengths beyond the threshold. -/
theorem iterate (b : ℕ) :
    ∃ k, ∀ w : List Bool, 8*k ≤ w.length → b*w.length ≤ 8192 * #(through w k) := by
  induction b with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨m,prev⟩ := ih
    obtain ⟨k,hk,next⟩ := band (m+1) (by omega)
    refine ⟨k,?_⟩
    intro w hn
    have a := prev w (by omega)
    have d := next w.length hn _ (binary_pref w)
    have l := (add_band w m k).resolve_right (by omega)
    rw [Nat.succ_mul]
    omega
end
end SquareDrift
