import SquareDrift.Barrier

namespace SquareDrift
open Finset

def Short (f : ℕ → ℤ) : Prop := ∀ i j : ℕ, i ≤ j →
  (i : ℤ) - j ≤ f j - f i ∧ f j - f i ≤ (j:ℤ) - i

def bend (f : ℕ → ℤ) (c r : ℕ) := f (c-r) + f (c+r) - 2 * f c

variable {R L a c : ℕ} {T B : Finset ℕ} {f : ℕ → ℤ}

lemma Short.neg (h : Short f) : Short (fun i => -f i) := by
  intro i j hij
  have := h i j hij
  dsimp
  omega

theorem far (sub : T ⊆ Ico (a+7*L) (a+9*L))
    (ht : L ≤ #T) {y : ℕ} (hy : y ∈ T)
    (hc : c < a+L ∨ a+15*L ≤ c) :
    4 * (L:ℤ) * L ≤ cost T c - cost T y := by
  have by' := mem_Ico.mp (sub hy)
  unfold cost
  rw [← sum_sub_distrib]
  have le (x) (hx : x ∈ T) : 4 * (L:ℤ) ≤ (gap c x : ℤ) - gap y x := by
    have := mem_Ico.mp (sub hx)
    unfold gap
    omega
  apply le_trans _ (sum_le_sum le)
  rw [sum_const,nsmul_eq_mul,mul_comm (T.card:ℤ)]
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

abbrev side (R : ℕ) := 1024 * R^2

/-- In an interval of 16 L centers it is impossible to have strictly
positive second differences at all radii from R to L at nearly every
center. The same statement for negative differences follows by negation. -/
theorem one_sign (hf : Short f) (hR : 0 < R) (defL : L = side R)
    (good : ∀ i ∈ Ico a (a+16*L), i ∉ B →
      ∀ r, R ≤ r → r ≤ L → 0 < bend f i r) :
    L ≤ 32 * #B := by
  by_contra! small
  have hl : 4*R ≤ L := by unfold side at defL; nlinarith
  obtain ⟨U,hu,sub,dis,cleanU⟩ := clean a L B small
  have une : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := une
  let G := Ico a (a+16*L) \ B
  have gy : y ∈ G := by
    have p := mem_Ico.mp (sub hy)
    exact mem_sdiff.mpr ⟨mem_Ico.mpr (by omega),disjoint_left.mp dis hy⟩
  let k : ℤ := 32 * (R:ℤ)^2
  have hk : k * 32 = L := by
    unfold k
    rw [defL]
    unfold side
    push_cast
    ring
  have kp : 0 < k := by omega
  let obj (x : ℕ) := k*f x - cost U x
  obtain ⟨z,hz,hmax⟩ := exists_max_image G obj ⟨y,gy⟩
  obtain ⟨zi,zb⟩ := mem_sdiff.mp hz
  have zlim := mem_Ico.mp zi
  have inside : a+L ≤ z ∧ z < a+15*L := by
    by_contra bad
    have fo := far sub hu hy (c := z) (by omega)
    have cmp := hmax y gy
    unfold obj at cmp
    have yp := mem_Ico.mp (sub hy)
    have d : f z - f y ≤ 16 * (L:ℤ) := by
      rcases le_total y z with h|h
      · have := hf y z h; omega
      · have := hf z y h; omega
    have h1 := mul_le_mul_of_nonneg_left d kp.le
    have h2 := congrArg (fun u : ℤ => u * L) hk
    dsimp at h2
    have lp : 0 < (L:ℤ) := by omega
    nlinarith [sq_pos_of_pos lp]
  obtain ⟨r,hr,rl,lo,hi,hs⟩ := jump hR hl (c := z) (by omega) small
  have left := hmax (z-r) (mem_sdiff.mpr ⟨mem_Ico.mpr (by omega),lo⟩)
  have right := hmax (z+r) (mem_sdiff.mpr ⟨mem_Ico.mpr (by omega),hi⟩)
  have low : 1 ≤ bend f z r := good z zi zb r hr rl
  have rise := mul_le_mul_of_nonneg_left low kp.le
  have cap := cost_bound U hR (c := z) (r := r) (by omega)
    (hs.imp_right (cleanU z zi r rl))
  unfold obj at left right
  unfold bend at rise
  have big : 20 * (R:ℤ)^2 < k := by
    unfold k
    have : 0 < (R : ℤ) := by omega
    nlinarith
  linarith
end SquareDrift
