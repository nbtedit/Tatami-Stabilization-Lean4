module

public import Tatami.Tracks

/-!
# The turn cannot be too near a corner

If the turn were before or after the central tracks, two disjoint bands
of odd-length tracks would each need a monomer on every selected track.
The argument needs no assumption on the turn's transverse coordinate.
-/

@[expose] public section

namespace Tatami.Tracks
open Tatami.Diagonal Tatami.Bridge Finset
open Tatami.Separation (band mem_band band_lower birth death)

variable {w n : ℕ} {B : Board w n} {u v r : ℤ}

/-- The two bands [−n,a) and [b,w) avoid all central tracks. If their
selected tracks all lie entirely on one phase, charge their endpoints. -/
private theorem charge_outer {a b s : ℤ}
    (hw : n ≤ w) (hn : 0 < n) (ha : a ≤ 0) (hb : (w:ℤ)-n ≤ b)
    (run : ∀ t : ℤ, -(n:ℤ) ≤ t → t < (w:ℤ) → t < a ∨ b ≤ t →
      ∀ p : ℤ, birth t - 1 ≤ p → p ≤ death n w t → Active B p s) :
    a + n + ((w:ℤ)-b) - 2 ≤ 2*((singles B).card:ℤ) := by
  let firstBand := band (-(n:ℤ)) a s
  let lastBand := band b w s
  have apart : Disjoint firstBand lastBand := by
    rw [disjoint_left]
    intro t q e
    have := (mem_band.mp q).2.1
    have := (mem_band.mp e).1
    omega
  have sub : firstBand ∪ lastBand ⊆ paid B (fun _ => s) := by
    intro t h
    simp only [firstBand,lastBand,mem_union,mem_band] at h
    have ht : -(n:ℤ) ≤ t := by omega
    have tw : t < (w:ℤ) := by omega
    have par : t%2=s%2 := by omega
    by_contra un
    have rule := whole B ht tw hn (by omega)
      (fun p l u => switch_parity B par (run t ht tw (by omega) p l u))
      (clear_of_unpaid B un par) (clear_of_unpaid B un par)
    rcases h with left | right
    · have := rule.mpr (by omega)
      omega
    · have := rule.mp (by omega)
      omega
  have count := card_le_card sub
  rw [card_union_of_disjoint apart] at count
  have cmp : (paid B (fun _ => s)).card ≤ (singles B).card := card_image_le
  unfold firstBand lastBand at count
  have := band_lower (-(n:ℤ)) a s
  have := band_lower b w s
  omega

/-- For either extreme position, the bands have combined length
2n−d where d = w−n. This gives a contradiction already at n ≥ m+d+2. -/
theorem Normal.middle (h : Normal B u v r) (hw : n ≤ w)
    (large : ((singles B).card:ℤ) + ((w:ℤ)-n) + 2 ≤ n) :
    (w:ℤ)-n < u ∧ u < 2*(n:ℤ) := by
  let d : ℤ := (w:ℤ)-n
  constructor
  · by_contra! small
    have := charge_outer (B:=B) (a:=-d) (b:=d) (s:=1-r)
      hw (by omega) (by unfold d; omega) le_rfl (by
        intro t _ _ out p lo _
        exact h.2.2 p (by unfold birth at lo; unfold d at out; omega))
    unfold d at this
    omega
  · by_contra! big
    have := charge_outer (B:=B) (a:=0) (b:=2*d) (s:=r)
      hw (by omega) le_rfl (by unfold d; omega) (by
        intro t _ _ out p _ hi
        exact h.2.1 p (by unfold death at hi; unfold d at out; omega))
    unfold d at this
    omega

end Tatami.Tracks

