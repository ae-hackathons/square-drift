import SquareDrift.Words

/-! The minimum number of abelian-square occurrences per letter tends
to positive infinity over all finite binary words. -/

namespace SquareDrift
open Finset Filter
noncomputable section
open scoped Classical

/-- A uniform superlinear lower bound, without limits or a choice of minimizer. -/
theorem superlinear (C : ℕ) :
    ∃ N : ℕ, ∀ w : List Bool, N ≤ w.length → C * w.length < #(occurrences w) := by
  obtain ⟨k,hk⟩ := iterate (8192*C+1)
  refine ⟨8*k+1,?_⟩
  intro w hw
  have le : #(through w k) ≤ #(occurrences w) := card_le_card (filter_subset _ _)
  have a := hk w (by omega)
  rw [add_mul,mul_assoc,one_mul] at a
  omega

/-- T(n) minimizes the count over *all* length-n binary words. -/
lemma possible (n : ℕ) : ∃ t : ℕ, ∃ w : List Bool, w.length = n ∧ #(occurrences w) = t :=
  ⟨_,List.replicate n false,by simp,rfl⟩

def minimum (n : ℕ) := Nat.find (possible n)

theorem minimum_le (w : List Bool) : minimum w.length ≤ #(occurrences w) :=
  Nat.find_min' (possible w.length) ⟨w,rfl,rfl⟩

theorem minimum_rate : Tendsto (fun n : ℕ => (minimum n : ℝ) / n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨C,hC⟩ := exists_nat_gt b
  obtain ⟨N,hN⟩ := superlinear C
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn'
  obtain ⟨w,hw,eq⟩ := Nat.find_spec (possible n)
  have d := hN w (by omega)
  rw [hw,eq] at d
  have dp : C * n < minimum n := d
  have pos : (0:ℝ) < n := by exact_mod_cast hn'
  apply hC.le.trans
  rw [le_div_iff₀ pos]
  exact_mod_cast dp.le

def prefixWord (u : ℕ → Bool) (n : ℕ) := List.ofFn fun i : Fin n => u i

/-- No infinite binary sequence can have even an eventual linear bound. -/
theorem no_linear (u : ℕ → Bool) (C : ℝ) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, (#(occurrences (prefixWord u n)) : ℝ) ≤ C * n := by
  rintro ⟨N,h⟩
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨M,hM⟩ := superlinear k
  let n := M+N
  have len : (prefixWord u n).length = n := List.length_ofFn
  have e := hM (prefixWord u n) (by omega)
  rw [len] at e
  have d : (k:ℝ) * n < (#(occurrences (prefixWord u n)):ℝ) := by exact_mod_cast e
  exact (not_le.mpr d) ((h n (by omega)).trans
    (mul_le_mul_of_nonneg_right hk.le (by positivity)))

#print axioms exact_test
#print axioms one_sign
#print axioms rare
#print axioms band
#print axioms superlinear
#print axioms minimum_le
#print axioms minimum_rate
#print axioms no_linear
end
end SquareDrift
