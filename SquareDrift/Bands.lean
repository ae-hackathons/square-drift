import SquareDrift.Windows

namespace SquareDrift
open Finset
noncomputable section
open scoped Classical
variable {R L K n : ℕ} {f : ℕ → ℤ}

/-- Add a local estimate over adjacent disjoint intervals. -/
theorem tile (S : Finset ℕ) (a w q h b : ℕ)
    (each : ∀ x, a ≤ x → x+w ≤ a+q*w → h ≤ b * #(S ∩ Ico x (x+w))) :
    q*h ≤ b * #(S ∩ Ico a (a+q*w)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul] at *
    let x := a+q*w
    have lo : a ≤ x := by unfold x; omega
    have high : x+w = a+(q*w+w) := by unfold x; omega
    have l := ih (fun y hy e => each y hy (by omega))
    have r := each x lo high.le
    have ds : Disjoint (S ∩ Ico a x) (S ∩ Ico x (x+w)) :=
      (Ico_disjoint_Ico_consecutive a x (x+w)).mono inter_subset_right inter_subset_right
    rw [← high,← Ico_union_Ico_eq_Ico lo (Nat.le_add_right x w), inter_union_distrib_left,
      card_union_of_disjoint ds,mul_add]
    exact Nat.add_le_add l r

def Hit (f : ℕ → ℤ) (R K i : ℕ) : Prop :=
  ∃ r, R ≤ r ∧ r ≤ K ∧ bend f i r = 0

theorem many_window (hf : Binary f) (hR : 0 < R)
    (defL : L = side R) (lk : L ≤ K) (q : ℕ) (mul : q*(16*L) = K)
    (big : cornersTheoremBound ((1/(2048 * (↑(64*L+1 : ℕ):ℝ) * ↑(64*L+1 : ℕ)))/3) ≤ 2*K) :
    K ≤ 1024 * #((Ico K (2*K)).filter (Hit f R K)) := by
  let I := Ico K (2*K)
  let A := I.filter (Quiet f R K (64*L+1))
  let H := I.filter (Hit f R K)
  let S := A ∪ H
  have hr : R ≤ L := by unfold side at defL; nlinarith
  have sparse : 1024 * #A < K := rare (by omega : 0 < 64*L+1) (by omega : R ≤ 64*L+1)
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2) big
  have per (x) (hx : K ≤ x) (he : x+16*L ≤ K+q*(16*L)) :
      16*L ≤ 512 * #(S ∩ Ico x (x+16*L)) := by
    have sub : Ico x (x+16*L) ⊆ I := by
      intro i hi
      have := mem_Ico.mp hi
      exact mem_Ico.mpr (by omega)
    have e : L ≤ 32 * #(S ∩ Ico x (x+16*L)) := by
      apply window hf hR defL lk hx
      · intro i hi out h
        exact out (mem_inter.mpr ⟨mem_union_left H (mem_filter.mpr ⟨sub hi,h⟩),hi⟩)
      · intro i hi out r h1 h2 h
        exact out (mem_inter.mpr ⟨mem_union_right A (mem_filter.mpr
          ⟨sub hi,⟨r,h1,h2,h⟩⟩),hi⟩)
    omega
  have tot := tile S K (16*L) q (16*L) 512 per
  have le : #(S ∩ Ico K (K+q*(16*L))) ≤ #A+#H :=
    (card_le_card inter_subset_left).trans (card_union_le A H)
  change K ≤ 1024 * #H
  omega

/-- K is uniform in the binary path. It may be extraordinarily large. -/
theorem choose_band (R : ℕ) (hR : 0 < R) :
    ∃ K ≥ R, ∀ f, Binary f → K ≤ 1024 * #((Ico K (2*K)).filter (Hit f R K)) := by
  let L := side R
  let M := 64*L+1
  let q := cornersTheoremBound ((1/(2048 * (M:ℝ) * M))/3) + 1
  let K := q*(16*L)
  have hl : R ≤ L := by unfold L side; nlinarith
  have hq : 0 < q := Nat.succ_pos _
  have hk : 16*L ≤ K := Nat.le_mul_of_pos_left _ hq
  refine ⟨K,by omega,fun f hf => many_window hf hR (L := L) rfl (by omega) q rfl ?_⟩
  have e : q ≤ K := Nat.le_mul_of_pos_right _ (by omega)
  change cornersTheoremBound ((1/(2048 * (M:ℝ) * M))/3) ≤ 2*K
  unfold q at e
  omega

def centers (f : ℕ → ℤ) (n R K : ℕ) : Finset ℕ :=
  (range n).filter fun i => K ≤ i ∧ i+K ≤ n ∧ Hit f R K i

/-- One fixed finite band gives a positive density of centers in every
sufficiently long word. -/
theorem band (R : ℕ) (hR : 0 < R) :
    ∃ K ≥ R, ∀ n, 8*K ≤ n → ∀ f, Binary f → n ≤ 8192 * #(centers f n R K) := by
  obtain ⟨k,hk,dense⟩ := choose_band R hR
  refine ⟨k,hk,?_⟩
  intro n hn f hf
  let q := n/(4*k)
  have hq : q*(4*k) ≤ n := Nat.div_mul_le_self _ _
  have up : n < 4*k*(q+1) := Nat.lt_mul_div_succ n (by omega)
  let S := centers f n R k
  have each (x) (_ : 0 ≤ x) (hx : x+4*k ≤ 0+q*(4*k)) :
      k ≤ 1024 * #(S ∩ Ico x (x+4*k)) := by
    let g := fun i => f (x+i)
    have hg : Binary g := by
      intro i
      simp only [g,← Nat.add_assoc]
      exact hf (x+i)
    apply (dense g hg).trans
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun i => x+i)
    · intro i hi
      obtain ⟨mem,r,r1,r2,z⟩ := mem_filter.mp hi
      have e := mem_Ico.mp mem
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,
        r,r1,r2,?_⟩,mem_Ico.mpr (by omega)⟩
      unfold bend
      rw [show x+i-r=x+(i-r) by omega, Nat.add_assoc]
      exact z
    · intro i _ j _ h
      exact Nat.add_left_cancel h
  have total := tile S 0 (4*k) q k 1024 each
  have ub : #(S ∩ Ico 0 (0+q*(4*k))) ≤ #S := card_le_card inter_subset_left
  change n ≤ 8192 * #S
  nlinarith
end
end SquareDrift
