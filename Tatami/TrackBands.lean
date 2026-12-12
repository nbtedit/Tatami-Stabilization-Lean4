module

public import Tatami.Tracks
public import Tatami.Stable

/-!
# Track counts in the one-turn model

Two bands index the paths cut off by the turn. The two remaining
bands index whole paths, including the one-cell paths when z = 0 and
excluding them when z = 1.
-/

@[expose] public section

namespace Tatami.Tracks

open Finset
open Tatami.Separation (band mem_band birth death Interior)
open Tatami.Stable (M F k pair)

variable {w n u v r t z : ℤ}

theorem band_count (a b r : ℤ) :
    ((band a b r).card : ℤ) = max 0 ((b-a+1-(r-a)%2)/2) := by
  let f : ℤ → ℤ := fun i => a + (r-a)%2 + i*2
  have inj : Function.Injective f := by
    intro i j he
    unfold f at he
    omega
  have same : band a b r = (Ico 0 ((b-a+1-(r-a)%2)/2)).image f := by
    ext t
    rw [mem_band, mem_image]
    constructor
    · intro h
      refine ⟨(t-a)/2, ?_, ?_⟩
      · rw [mem_Ico]
        omega
      · unfold f
        omega
    · rintro ⟨i,hi,rfl⟩
      rw [mem_Ico] at hi
      unfold f
      omega
  rw [same, card_image_of_injective _ inj, Int.card_Ico]
  omega

def front (v r : ℤ) := band (min 0 v) (max 0 v) r
def rear (d v r : ℤ) := band (min d v) (max d v) (1-r)
def cross (d v r : ℤ) := front v r ∪ rear d v r

def left (n u r z : ℤ) :=
  band (-n+z) (max (-u) (u-2*n)) (if u ≤ n then 1-r else r)
def right (w u r z : ℤ) :=
  band (min u (2*w-u)) (w-z) (if u ≤ w then 1-r else r)
def sides (n w u r z : ℤ) := left n u r z ∪ right w u r z

def axis (u r : ℤ) := (u+r+1)%2
def sign (v r : ℤ) := (v+r+1)%2

theorem card_front (v r : ℤ) :
    ((front v r).card : ℤ) = M v (sign v r) := by
  rw [front, band_count, M, k, sign]
  omega

theorem card_rear (d v r : ℤ) :
    ((rear d v r).card : ℤ) = M (d-v) (sign v r) := by
  rw [rear, band_count, M, k, sign]
  omega

theorem card_cross (d v r : ℤ) :
    ((cross d v r).card : ℤ) = pair M d v (sign v r) := by
  have hd : Disjoint (front v r) (rear d v r) := by
    rw [front,rear,disjoint_left]
    intro t ht ht'
    rw [mem_band] at ht ht'
    omega
  rw [cross,card_union_of_disjoint hd,Nat.cast_add,card_front,card_rear,pair]

theorem card_left (n u r : ℤ) :
    ((left n u r 0).card : ℤ) = M (u-n) (axis u r) ∧
    ((left n u r 1).card : ℤ) = F (u-n) (axis u r) := by
  simp only [left,band_count,M,F,k,axis]
  split <;> omega

theorem card_right (w u r : ℤ) :
    ((right w u r 0).card : ℤ) = M (w-u) (axis u r) ∧
    ((right w u r 1).card : ℤ) = F (w-u) (axis u r) := by
  simp only [right,band_count,M,F,k,axis]
  split <;> omega

theorem sides_disjoint (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n) :
    Disjoint (left n u r z) (right w u r z) := by
  rw [left,right,disjoint_left]
  intro t h k
  rw [mem_band] at h k
  omega

theorem card_sides (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n) (r : ℤ) :
    ((sides n w u r 0).card : ℤ) = pair M (w-n) (w-u) (axis u r) ∧
    ((sides n w u r 1).card : ℤ) = pair F (w-n) (w-u) (axis u r) := by
  simp only [sides, card_union_of_disjoint (sides_disjoint hw mid), Nat.cast_add,
    (card_left n u r).1, (card_left n u r).2, (card_right w u r).1,
    (card_right w u r).2, pair]
  rw [show w-n-(w-u) = u-n by omega]
  omega

def Whole (n w u r t : ℤ) : Prop :=
  (death n w t < u ∧ t%2 = r%2) ∨ (u < birth t ∧ t%2 = (1-r)%2)

theorem mem_sides (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n) (hz : 0 ≤ z) :
    t ∈ sides n w u r z ↔ -n+z ≤ t ∧ t < w-z ∧ Whole n w u r t := by
  simp only [sides, mem_union, left, right, mem_band, Whole, birth, death]
  split_ifs <;> omega

theorem span_iff (hw : n ≤ w) (hn : 0 < n) :
    birth t ≤ death n w t ↔ -n ≤ t ∧ t < w := by
  unfold birth death
  omega

theorem span_strict (hw : n ≤ w) (hn : 0 < n) :
    birth t < death n w t ↔ -n+1 ≤ t ∧ t < w-1 := by
  unfold birth death
  omega

instance (n w u r t : ℤ) : Decidable (Free n w u r t) := by
  unfold Free
  infer_instance

/-- The free tracks can be indexed without hypotheses on the turn.
For centres in the stable range they form the two outer bands. -/
def freeSet (n w : ℕ) (u r : ℤ) : Finset ℤ :=
  (Ico (-(n:ℤ)) (w:ℤ)).filter (Free n w u r)

theorem mem_freeSet {n w : ℕ} : t ∈ freeSet n w u r ↔ Free n w u r t := by
  rw [freeSet, mem_filter, mem_Ico]
  exact and_iff_right_of_imp fun h => by
    have hh := h.1
    unfold birth death at hh
    omega

theorem freeSet_eq {n w : ℕ} (hw : n ≤ w)
    (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ)) :
    freeSet n w u r = sides n w u r 1 := by
  ext t
  have hw' : (n:ℤ) ≤ w := by omega
  rw [mem_freeSet, mem_sides hw' mid (by omega), Free, span_strict hw' (by omega)]
  exact and_assoc

theorem card_freeSet {n w : ℕ} (hw : n ≤ w)
    (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ)) (r : ℤ) :
    (freeSet n w u r).card =
      (pair F ((w:ℤ)-n) ((w:ℤ)-u) ((u+r+1)%2)).toNat := by
  rw [freeSet_eq hw mid, ← show axis u r = (u+r+1)%2 by rfl, ← (card_sides (by omega) mid r).2]
  simp

theorem front_inside (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n)
    (hi : Interior n w u v) (h : t ∈ front v r) :
    birth t < u ∧ u ≤ death n w t := by
  rw [front,mem_band] at h
  unfold Interior at hi
  unfold birth death
  omega

theorem rear_inside (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n)
    (hi : Interior n w u v) (h : t ∈ rear (w-n) v r) :
    birth t ≤ u ∧ u < death n w t := by
  rw [rear,mem_band] at h
  unfold Interior at hi
  unfold birth death
  omega

theorem cross_inside (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n)
    (hi : Interior n w u v) (h : t ∈ cross (w-n) v r) :
    birth t ≤ u ∧ u ≤ death n w t := by
  rw [cross,mem_union] at h
  rcases h with h|h
  · have := front_inside hw mid hi h
    omega
  · have := rear_inside hw mid hi h
    omega

def indices (n w u v r : ℤ) := cross (w-n) v r ∪ sides n w u r 0
def charges (n w u v r : ℤ) :=
  indices n w u v r ∪ Ico w (w+(u+v)%2)

theorem indices_range (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n)
    (hi : Interior n w u v) (h : t ∈ indices n w u v r) :
    -n ≤ t ∧ t < w := by
  rw [indices,mem_union,mem_sides hw mid (by omega)] at h
  rcases h with h|h
  · have := cross_inside hw mid hi h
    exact (span_iff hw (by omega)).mp (by omega)
  · omega

theorem card_indices (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n)
    (hi : Interior n w u v) (r : ℤ) :
    ((indices n w u v r).card : ℤ) =
      pair M (w-n) v (sign v r) + pair M (w-n) (w-u) (axis u r) := by
  have hd : Disjoint (cross (w-n) v r) (sides n w u r 0) := by
    rw [disjoint_left]
    intro t h k
    have := cross_inside hw mid hi h
    rw [mem_sides hw mid (by omega), Whole] at k
    omega
  rw [indices,card_union_of_disjoint hd,Nat.cast_add,
      card_cross,(card_sides hw mid r).1]

theorem card_charges (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n)
    (hi : Interior n w u v) (r : ℤ) :
    ((charges n w u v r).card : ℤ) =
      Stable.cost (w-n) v (w-u) ((u+r+1)%2) (Stable.center n (w-n) v (w-u)) := by
  have hd : Disjoint (indices n w u v r) (Ico w (w+(u+v)%2)) := by
    rw [disjoint_left]
    intro t h k
    have := indices_range hw mid hi h
    rw [mem_Ico] at k
    omega
  rw [charges,card_union_of_disjoint hd,Nat.cast_add,
      card_indices hw mid hi r,Int.card_Ico, Stable.cost]
  have e : Stable.center n (w-n) v (w-u) = (u+v)%2 := by unfold Stable.center; omega
  rw [e,show ((u+r+1)%2 + (u+v)%2)%2 = sign v r by unfold sign; omega]
  unfold axis
  omega

end Tatami.Tracks

