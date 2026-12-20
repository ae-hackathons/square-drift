import SquareDrift.OneSign
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! Bounded, nonzero second differences cannot persist on a dense set.
Color by the position and the prefix value modulo a fixed integer. -/
namespace SquareDrift
open Finset
variable {K R M : ℕ} {f : ℕ → ℤ}

def colors (M : ℕ) := range M ×ˢ range M
def dye (f : ℕ → ℤ) (M i : ℕ) := (i % M, (f i % (M:ℤ)).toNat)

theorem same_dye {x y z : ℕ} (hm : 0 < M)
    (e : x + z = y + y) (xy : dye f M x = dye f M y) (zy : dye f M z = dye f M y)
    (sep : x < y) :
    M ≤ y-x ∧ (M:ℤ) ∣ bend f y (y-x) := by
  have h : y ≡ x [MOD M] := congrArg Prod.fst xy.symm
  have col (i) (eq : dye f M i = dye f M y) : f i ≡ f y [ZMOD (M:ℤ)] := by
    have a : (f i % (M:ℤ)).toNat = (f y % (M:ℤ)).toNat := congrArg Prod.snd eq
    have u := Int.emod_nonneg (f i) (show (M:ℤ) ≠ 0 by omega)
    have v := Int.emod_nonneg (f y) (show (M:ℤ) ≠ 0 by omega)
    change f i % _ = f y % _
    omega
  constructor
  · by_contra! a
    exact (not_le.mpr sep) (h.le_of_lt_add (by omega))
  · rw [bend,show y-(y-x)=x by omega,show y+(y-x)=z by omega,two_mul]
    exact Int.modEq_iff_dvd.mp ((col x xy).add (col z zy)).symm

def Quiet (f : ℕ → ℤ) (R K M i : ℕ) : Prop :=
  ∀ r, R ≤ r → r ≤ K → bend f i r ≠ 0 ∧ |bend f i r| < (M:ℤ)

theorem rare {S : Finset ℕ} (hm : 0 < M) (hr : R ≤ M)
    (sub : S ⊆ Ico K (2*K)) (quiet : ∀ i ∈ S, Quiet f R K M i)
    (size : cornersTheoremBound ((1/(2048 * (M:ℝ) * M))/3) ≤ 2*K) :
    1024 * #S < K := by
  let C := colors M
  let A (p : ℕ × ℕ) := S.filter (fun i => dye f M i = p)
  have mem : Set.MapsTo (dye f M) (S : Set ℕ) (C : Set (ℕ × ℕ)) := by
    intro i _
    have t := Int.emod_lt_of_pos (f i) (show (0:ℤ) < M by omega)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr
      (show (f i % (M:ℤ)).toNat < M by omega)⟩
  obtain ⟨p,_,hi⟩ := exists_max_image C (fun p => #(A p)) (by
    exact ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hm,mem_range.mpr hm⟩⟩)
  have many : #S ≤ M*M*#(A p) := by
    have eq : #S = ∑ q ∈ C, #(A q) := card_eq_sum_card_fiberwise mem
    rw [eq]
    apply (sum_le_sum hi).trans
    simp [C,colors,card_product]
  have free : ThreeAPFree (A p : Set ℕ) := by
    intro x hx y hy z hz e
    obtain ⟨sx,dx⟩ := mem_filter.mp hx
    obtain ⟨sy,dy⟩ := mem_filter.mp hy
    obtain ⟨sz,dz⟩ := mem_filter.mp hz
    have impossible (i j) (si : i ∈ S) (di : dye f M i = p) (dj : dye f M j = p)
        (eq : i + j = y+y) (lt : i < y) : False := by
      have b := mem_Ico.mp (sub si)
      have c := mem_Ico.mp (sub sy)
      obtain ⟨lo,dvd⟩ := same_dye hm eq (di.trans dy.symm) (dj.trans dy.symm) lt
      obtain ⟨nz,small⟩ := quiet y sy _ (hr.trans lo) (by omega)
      exact nz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
        rw [abs_lt] at small
        omega))
    rcases lt_trichotomy x y with h|h|h
    · exact (impossible x z sx dx dz e h).elim
    · exact h
    · exact (impossible z x sz dz dx (by omega) (by omega)).elim
  refine lt_of_not_ge fun bad => ?_
  apply roth_3ap_theorem_nat (1/(2048*(M:ℝ)*M)) (by positivity) size (A p)
    (fun _ h => mem_range.mpr (mem_Ico.mp (sub (mem_filter.mp h).1)).2) _ free
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have b : K ≤ 1024*(M*M*#(A p)) := by omega
  have b' : (K:ℝ) ≤ 1024*((M:ℝ)*M*(#(A p):ℝ)) := by exact_mod_cast b
  push_cast
  linarith
end SquareDrift
