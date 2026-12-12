module

public import Tatami.Bridge

/-!
# A normalized board with one turn

The phase changes once, so each track index is eligible on just one
side of the turn. A single Boolean choice per eligible *whole* track
suffices, and singleton tracks have no choice.
-/

@[expose] public section

namespace Tatami.Tracks

open Tatami.Diagonal Tatami.Diagonal.Arrow
open Tatami.Separation (birth death Interior)
open Tatami.Bridge (switch_parity)

variable {w n x y : ℕ} {u v r p t : ℤ}

/-- The incoming parity is r, the outgoing parity is 1-r. -/
def Normal (B : Board w n) (u v r : ℤ) : Prop :=
  Turn B u v ∧ (∀ p, p < u → Active B p r) ∧ (∀ p, u ≤ p → Active B p (1-r))

def phase (u r p : ℤ) := if p < u then r else 1-r

def Selected (u r p t : ℤ) : Prop := t%2 = phase u r p % 2

/-- A whole, nonsingleton track on its selected side. -/
def Free (n w u r t : ℤ) : Prop :=
  birth t < death n w t ∧ ((death n w t < u ∧ t%2 = r%2) ∨
    (u < birth t ∧ t%2 = (1-r)%2))

def bit (B : Board w n) (t : ℤ) : Prop := TrackBit B (birth t) t

/-- On the incoming tracks the step function jumps up at v.
On the outgoing tracks it jumps down there. -/
def fixed (v r t : ℤ) : Prop :=
  if t%2 = r%2 then v ≤ t else t < v

def value (n w u v r : ℤ) (f : ℤ → Prop) (t : ℤ) : Prop :=
  (Free n w u r t ∧ f t) ∨ (¬ Free n w u r t ∧ fixed v r t)

variable {B C : Board w n}

theorem Normal.active (h : Normal B u v r) (sel : Selected u r p t) :
    Active B p t := by
  unfold Selected phase at sel
  split at sel
  · exact switch_parity B sel (h.2.1 _ ‹_›)
  · exact switch_parity B sel (h.2.2 _ (by omega))

theorem Normal.actualBit (h : Normal B u v r) (sel : Selected u r p t)
    (lo : birth t ≤ p) (hi : p < death n w t) :
    TrackBit B p t ↔ value n w u v r (bit B) t := by
  unfold Selected phase at sel
  by_cases free : Free n w u r t
  · simp only [value, free, true_and, not_true_eq_false, false_and, or_false, bit]
    apply Iff.symm
    apply conserved B lo
    · intro k hk hk'
      apply h.active
      unfold Selected phase
      unfold Free at free
      split_ifs at * <;> omega
    · unfold birth death at *
      omega
    · unfold birth death at *
      omega
  · simp only [value, free, false_and, not_false_eq_true, true_and, false_or]
    unfold Free at free
    by_cases hu : p < u
    · rw [ite_eq_left hu] at sel
      rw [fixed, ite_eq_left sel]
      have z : u ≤ death n w t := by omega
      have pass : TrackBit B p t ↔ TrackBit B (u-1) t := by
        apply conserved B (by omega) (fun k _ _ => switch_parity B sel (h.2.1 k (by omega))) <;>
          unfold birth death at * <;> omega
      apply pass.trans
      apply before_turn B (by simpa using h.1)
        (switch_parity B (by omega) (h.2.2 _ (by omega))) <;>
        unfold birth death at * <;> omega
    · rw [ite_eq_right hu] at sel
      rw [fixed, ite_eq_right (by omega)]
      have a : birth t ≤ u := by omega
      have pass : TrackBit B u t ↔ TrackBit B p t := by
        apply conserved B (by omega) (fun k hk _ => switch_parity B sel (h.2.2 k hk)) <;>
          unfold birth death at * <;> omega
      apply pass.symm.trans
      apply after_turn B h.1 (switch_parity B (by omega) (h.2.1 _ (by omega))) <;>
        unfold birth death at * <;> omega

/-- Detect a rightward arrow by reading the selected track. -/
theorem Normal.east_iff (h : Normal B u v r) (hc : Inside w n x y) :
    B.arr x y = east ↔ x < w ∧ Selected u r ((x:ℤ)+y-1) ((x:ℤ)-y) ∧
      value n w u v r (bit B) ((x:ℤ)-y) := by
  let p := (x:ℤ)+y-1
  let t := (x:ℤ)-y
  have odd : (p+t)%2 = 1 := by unfold p t; omega
  have bitEast : TrackBit B p t ↔ B.arr x y = east := by
    unfold TrackBit
    simp only [odd, ite_true, show ((p+t+2)/2).toNat = x by unfold p t; omega,
        show ((p-t+1)/2).toNat = y by unfold p t; omega]
  have matchBit (hx : x < w) (eq : Selected u r p t) :
      B.arr x y = east ↔ value n w u v r (bit B) t :=
    bitEast.symm.trans (h.actualBit eq
      (by unfold birth p t; unfold Inside at hc; omega)
      (by unfold death p t; unfold Inside at hc; omega))
  constructor
  · intro he
    have hx := (B.right x y hc he).1
    have eq : Selected u r p t := by
      by_contra hn
      have k : Active B p (t+1) := h.active (by unfold Selected at *; omega)
      rw [Active, ite_eq_right (by omega)] at k
      exact k x y hc (by unfold p; omega) he
    exact ⟨hx,eq,(matchBit hx eq).mp he⟩
  · rintro ⟨hx,eq,b⟩
    exact (matchBit hx eq).mpr b

theorem Normal.north_iff (h : Normal B u v r) (hc : Inside w n x y) :
    B.arr x y = north ↔ y < n ∧ Selected u r ((x:ℤ)+y-1) ((x:ℤ)-y-1) ∧
      ¬value n w u v r (bit B) ((x:ℤ)-y-1) := by
  let p := (x:ℤ)+y-1
  let t := (x:ℤ)-y-1
  have even : (p+t)%2 ≠ 1 := by unfold p t; omega
  have bitNorth : TrackBit B p t ↔ B.arr x y ≠ north := by
    unfold TrackBit
    simp only [even, ite_false, show ((p+t+2)/2).toNat = x by unfold p t; omega,
        show ((p-t+1)/2).toNat = y by unfold p t; omega]
  have matchBit (hy : y < n) (eq : Selected u r p t) :
      B.arr x y = north ↔ ¬value n w u v r (bit B) t := by
    rw [← h.actualBit eq (by unfold birth p t; unfold Inside at hc; omega)
      (by unfold death p t; unfold Inside at hc; omega), bitNorth]
    simp
  constructor
  · intro hn
    have hy := (B.up x y hc hn).1
    have eq : Selected u r p t := by
      by_contra he
      have k : Active B p (t+1) := h.active (by unfold Selected at *; omega)
      rw [Active, ite_eq_left (by omega)] at k
      exact k x y hc (by unfold p; omega) hn
    exact ⟨hy,eq,(matchBit hy eq).mp hn⟩
  · rintro ⟨hy,eq,b⟩
    exact (matchBit hy eq).mpr b

theorem west_iff (B : Board w n) (hc : Inside w n x y) :
    B.arr x y = west ↔ 1 < x ∧ B.arr (x-1) y = east := by
  constructor
  · exact B.left x y hc
  · rintro ⟨hx,h⟩
    have hs := (B.right _ _ (by unfold Inside at *; omega) h).2
    simpa [show x-1+1=x by omega] using hs

theorem south_iff (B : Board w n) (hc : Inside w n x y) :
    B.arr x y = south ↔ 1 < y ∧ B.arr x (y-1) = north := by
  constructor
  · exact B.down x y hc
  · rintro ⟨hy,h⟩
    have hs := (B.up _ _ (by unfold Inside at *; omega) h).2
    simpa [show y-1+1=y by omega] using hs

/-- Outgoing edges determine all arrows, including the half-mats. -/
theorem ext_edges
    (e : ∀ x y, Inside w n x y → (B.arr x y = east ↔ C.arr x y = east))
    (a : ∀ x y, Inside w n x y → (B.arr x y = north ↔ C.arr x y = north))
    (x y : ℕ) (hc : Inside w n x y) : B.arr x y = C.arr x y := by
  have hw : B.arr x y = west ↔ C.arr x y = west := by
    rw [west_iff B hc, west_iff C hc]
    exact and_congr_right fun _ => e _ _ (by unfold Inside at *; omega)
  have hs : B.arr x y = south ↔ C.arr x y = south := by
    rw [south_iff B hc, south_iff C hc]
    exact and_congr_right fun _ => a _ _ (by unfold Inside at *; omega)
  have he := e _ _ hc
  have hn := a _ _ hc
  cases hb : B.arr x y <;> cases hd : C.arr x y <;>
    simp [hb,hd] at he hn hw hs ⊢

theorem unique (h : Normal B u v r) (g : Normal C u v r)
    (agree : ∀ t, Free n w u r t → (bit B t ↔ bit C t)) :
    ∀ x y, Inside w n x y → B.arr x y = C.arr x y := by
  have same (t : ℤ) : value n w u v r (bit B) t ↔ value n w u v r (bit C) t := by
    by_cases ht : Free n w u r t
    · simp [value, ht, agree t ht]
    · simp [value, ht]
  apply ext_edges
  · intro x y hc
    rw [h.east_iff hc, g.east_iff hc, same]
  · intro x y hc
    rw [h.north_iff hc, g.north_iff hc, same]

end Tatami.Tracks

