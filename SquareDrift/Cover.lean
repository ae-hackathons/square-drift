import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite interval covering argument. All distances are on the integer line. -/
namespace SquareDrift
open Finset

def ball (c r : ℕ) := Icc (c-r) (c+r)

@[simp] lemma mem_ball {c r x : ℕ} : x ∈ ball c r ↔ c ≤ x+r ∧ x ≤ c+r := by
  rw [ball, mem_Icc]; omega

/-- Remove the largest radius first. Any smaller ball meeting it lies
in its triple. The discarded balls are paid for by disjoint bad sets. -/
theorem cover (B : Finset ℕ) (S : Finset (ℕ × ℕ))
    (thick : ∀ p ∈ S, 2*p.2+1 ≤ 6 * #(B ∩ ball p.1 p.2)) :
    ∃ U : Finset ℕ, #U ≤ 18 * #B ∧ ∀ p ∈ S, ball p.1 p.2 ⊆ U := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · subst S; exact ⟨∅,by simp,by simp⟩
    obtain ⟨⟨c,r⟩,hp,hmax⟩ := exists_max_image S Prod.snd hne
    let T := S.filter fun p => Disjoint (ball p.1 p.2) (ball c r)
    have lt : T ⊂ S := by
      apply filter_ssubset.mpr
      refine ⟨(c,r),hp,?_⟩
      have hc : c ∈ ball c r := by simp
      exact fun h => disjoint_left.mp h hc hc
    have th (p) (h : p ∈ T) :
        2*p.2+1 ≤ 6 * #((B \ ball c r) ∩ ball p.1 p.2) := by
      obtain ⟨hs,hd⟩ := mem_filter.mp h
      have e : (B \ ball c r) ∩ ball p.1 p.2 = B ∩ ball p.1 p.2 := by
        ext i
        simp only [mem_inter,mem_sdiff]
        exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,disjoint_left.mp hd a.2⟩,a.2⟩⟩
      rw [e]
      exact thick p hs
    obtain ⟨U,hu,hU⟩ := ih T lt (B \ ball c r) th
    refine ⟨U ∪ ball c (3*r),?_,?_⟩
    · have h0 : 2*r+1 ≤ 6 * #(B ∩ ball c r) := thick _ hp
      have h1 := card_sdiff_add_card_inter B (ball c r)
      have h2 : #(ball c (3*r)) ≤ 3*(2*r+1) := by
        rw [ball,Nat.card_Icc]; omega
      exact (card_union_le _ _).trans (by omega)
    · rintro ⟨d,s⟩ hs i hi
      by_cases h : Disjoint (ball d s) (ball c r)
      · exact mem_union_left _ (hU (d,s) (mem_filter.mpr ⟨hs,h⟩) hi)
      obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
      have hm : s ≤ r := hmax _ hs
      apply mem_union_right
      change i ∈ ball d s at hi
      rw [mem_ball] at hx hy hi ⊢
      omega

def gap (c x : ℕ) := (c-x)+(x-c)

/-- Each unavailable radius needs at least one distinct bad point. -/
theorem count_blocked {B : Finset ℕ} {c R r : ℕ}
    (blocked : ∀ k, R ≤ k → k < r → c-k ∈ B ∨ c+k ∈ B) (hr : r ≤ c) :
    r-R ≤ #(B ∩ ball c r) := by
  have sub : Ico R r ⊆ (B ∩ ball c r).image (gap c) := by
    intro k hk
    rw [mem_Ico] at hk
    rcases blocked k hk.1 hk.2 with h|h
    · exact mem_image.mpr ⟨c-k,mem_inter.mpr ⟨h,mem_ball.mpr (by omega)⟩,by unfold gap; omega⟩
    · exact mem_image.mpr ⟨c+k,mem_inter.mpr ⟨h,mem_ball.mpr (by omega)⟩,by unfold gap; omega⟩
  rw [← Nat.card_Ico R r]
  exact (card_le_card sub).trans card_image_le
end SquareDrift
