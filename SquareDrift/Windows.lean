import SquareDrift.Sparse

namespace SquareDrift
open Finset

/-- The prefix path of a binary word moves by either zero or one. -/
def Binary (f : ℕ → ℤ) : Prop := ∀ i, f (i+1) = f i ∨ f (i+1) = f i + 1
def Slow (f : ℕ → ℤ) : Prop :=
  ∀ i r : ℕ, r < i → bend f i r - 1 ≤ bend f i (r+1) ∧ bend f i (r+1) ≤ bend f i r + 1

variable {R L M a c K : ℕ} {f : ℕ → ℤ}

lemma Binary.short (h : Binary f) : Short f := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ k _ ih => have := h k; omega

lemma Binary.slow (h : Binary f) : Slow f := by
  intro i r hi
  have left := h (i-(r+1))
  rw [show i-(r+1)+1=i-r by omega] at left
  have right := h (i+r)
  unfold bend
  rw [← Nat.add_assoc i r 1]
  omega

@[simp] lemma bend_neg (f : ℕ → ℤ) (i r : ℕ) :
    bend (fun x => -f x) i r = -bend f i r := by unfold bend; ring

lemma Slow.neg (h : Slow f) : Slow (fun i => -f i) := by
  intro i r hr
  have := h i r hr
  simp only [bend_neg]
  omega

lemma keep_sign (h : Slow f) (hi : K ≤ c)
    (nz : ∀ r, R ≤ r → r ≤ K → bend f c r ≠ 0)
    {t} (rt : R ≤ t) (tk : t ≤ K) (hp : 0 < bend f c t) :
    ∀ r, R ≤ r → r ≤ K → 0 < bend f c r := by
  have same (u v) (hu : R ≤ u) (huv : u ≤ v) (hv : v ≤ K) :
      0 < bend f c u ↔ 0 < bend f c v := by
    induction v, huv using Nat.le_induction with
    | base => rfl
    | succ v huv ih =>
      rw [ih (by omega)]
      have := h c v (by omega)
      have a := nz v (by omega) (by omega)
      have b := nz (v+1) (by omega) hv
      omega
  intro r hr hk
  rcases le_total t r with e|e
  · exact (same t r rt e hk).mp hp
  · exact (same r t hr e tk).mpr hp

/-- A large second difference at one radius fixes a common sign nearby.
At each nonzero center the sign then extends to every radius in the band. -/
lemma spread (hf : Short f) (hs : Slow f)
    (hR : 0 < R) (defL : L = side R)
    (win : K ≤ a) (hc : c ∈ Ico a (a+16*L))
    (lk : L ≤ K) {t : ℕ} (rt : R ≤ t) (tk : t ≤ K)
    (hp : 64 * (L:ℤ) < bend f c t) (B : Finset ℕ)
    (hnz : ∀ i ∈ Ico a (a+16*L), i ∉ B →
      ∀ r, R ≤ r → r ≤ K → bend f i r ≠ 0) : L ≤ 32 * #B := by
  apply one_sign hf hR defL (a := a)
  intro i hi out r hr rl
  have h0 := mem_Ico.mp hc
  have h1 := mem_Ico.mp hi
  have large : 0 < bend f i t := by
    unfold bend at hp ⊢
    rcases le_total c i with e|e
    · have x := hf (c-t) (i-t) (by omega)
      have y := hf c i e
      have z := hf (c+t) (i+t) (by omega)
      omega
    · have x := hf (i-t) (c-t) (by omega)
      have y := hf i c e
      have z := hf (i+t) (c+t) (by omega)
      omega
  exact keep_sign hs (by omega : K ≤ i) (hnz i hi out) rt tk large r hr (rl.trans lk)

/-- At least 1/512 of a short window consists of zeros or quiet centers. -/
theorem window (hf : Binary f) (hR : 0 < R) (defL : L = side R)
    (lk : L ≤ K) (win : K ≤ a) (B : Finset ℕ)
    (holes : ∀ i ∈ Ico a (a+16*L), i ∉ B → ¬ Quiet f R K (64*L+1) i)
    (hnz : ∀ i ∈ Ico a (a+16*L), i ∉ B →
      ∀ r, R ≤ r → r ≤ K → bend f i r ≠ 0) : L ≤ 32 * #B := by
  by_contra! small
  have ex : ∃ c ∈ Ico a (a+16*L), c ∉ B := by
    by_contra! all
    have e := card_le_card (show Ico a (a+16*L) ⊆ B from fun i hi => all i hi)
    rw [Nat.card_Ico] at e
    omega
  obtain ⟨i,hi,out⟩ := ex
  have q := holes i hi out
  unfold Quiet at q
  push_neg at q
  obtain ⟨t,rt,tk,big⟩ := q
  have z := hnz i hi out t rt tk
  have lg : ¬ |bend f i t| < (↑(64*L+1 : ℕ) : ℤ) := by
    intro l
    have e := big z
    omega
  rw [abs_lt] at lg
  rcases le_total 0 (bend f i t) with h|h
  · exact (not_le.mpr small) (spread hf.short hf.slow hR defL win hi lk rt tk
      (by omega) B hnz)
  · apply (not_le.mpr small)
    apply spread hf.short.neg hf.slow.neg hR defL win hi lk rt tk _ B
    · simpa only [bend_neg,neg_ne_zero] using hnz
    · rw [bend_neg]; omega
end SquareDrift
