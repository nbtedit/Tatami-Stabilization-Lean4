module

public import Tatami.TrackCharge
public import Tatami.Normalize

/-!
# The independent two-layer strips at the two ends

A crossing cut is indexed by the layer immediately before it. At a cut p
on the growing side, potential track indices run from -p to p-1. For
small p these tracks all meet the turn. For larger p, two of them
straddling its boundary already certify that the cut is occupied.
This locates every empty cut without depending on any free track bit.
-/

@[expose] public section

namespace Tatami.Strips
open Diagonal Diagonal.Arrow Tracks
open Separation (band mem_band birth death)
open Finset

variable {n w : ℕ} {B : Board w n} {u v r p t : ℤ}

/-- The unused horizontal candidates have bit 0 and the unused vertical
candidates have bit 1. -/
def Quiet (n w u r p : ℤ) (f : ℤ → Prop) : Prop :=
  ∀ t, birth t ≤ p → p < death n w t → Selected u r p t →
    (f t ↔ (p+t)%2 = 0)

theorem quiet_iff (h : Normal B u v r) :
    Quiet n w u r p (value n w u v r (bit B)) ↔ Layers.Empty B p := by
  constructor
  · intro q
    constructor
    · intro x y hc he hn
      obtain ⟨hy, sel, ne⟩ := (h.north_iff hc).mp hn
      rw [show (x:ℤ)+y-1=p by omega] at sel
      unfold Inside at hc
      exact ne ((q _ (by unfold birth; omega) (by unfold death; omega) sel).mpr (by omega))
    · intro x y hc he ha
      obtain ⟨hx, sel, yes⟩ := (h.east_iff hc).mp ha
      rw [show (x:ℤ)+y-1=p by omega] at sel
      unfold Inside at hc
      have := (q _ (by unfold birth; omega) (by unfold death; omega) sel).mp yes
      omega
  · intro emp t a b sel
    rw [← h.actualBit sel a b]
    unfold birth at a
    unfold death at b
    let x := ((p+t+2)/2).toNat
    let y := ((p-t+1)/2).toNat
    have cell : Inside w n x y := by unfold Inside x y; omega
    have hs : (x:ℤ)+y=p+1 := by unfold x y; omega
    change (if (p+t)%2 = 1 then B.arr x y = east else B.arr x y ≠ north) ↔ _
    split
    · exact ⟨fun hx => (emp.2 _ _ cell hs hx).elim, fun _ => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => emp.1 _ _ cell hs⟩

section Arithmetic
variable {n w : ℤ} {f : ℤ → Prop}

/-- On the first n-1 cuts, the restriction from the far end is redundant. -/
lemma quiet_front (hw : n ≤ w) (hp : p < n) :
    Quiet n w u r p f ↔
    ∀ t, -p ≤ t → t < p → t%2 = phase u r p % 2 → (f t ↔ (p+t)%2 = 0) := by
  unfold Quiet Selected
  constructor
  · intro q t hl hr s
    exact q t (by unfold birth; omega) (by unfold death; omega) s
  · intro q t a _ s
    unfold birth at a
    exact q t (by omega) (by omega) s

lemma reflect_quiet :
    Quiet n w u r p f ↔
      Quiet n w (w+n-u) (w-n+r) (w+n-1-p) (fun t => f (w-n-1-t)) := by
  constructor
  · intro q t a b s
    have sel : Selected u r p (w-n-1-t) := by
      unfold Selected phase at *
      split_ifs at * <;> omega
    have e := q _ (by unfold birth; unfold death at b; omega)
      (by unfold death; unfold birth at a; omega) sel
    exact e.trans (by omega)
  · intro q t a b s
    have sel : Selected (w+n-u) (w-n+r) (w+n-1-p) (w-n-1-t) := by
      unfold Selected phase at *
      split_ifs at * <;> omega
    have e := q _ (by unfold birth; unfold death at b; omega)
      (by unfold death; unfold birth at a; omega) sel
    dsimp only at e
    rw [show w-n-1-(w-n-1-t)=t by omega] at e
    exact e.trans (by omega)

/-- Every track meeting the turn has its value fixed, independently of
the binary choices on whole tracks. -/
def Forced (n w u v r : ℤ) (f : ℤ → Prop) : Prop :=
  ∀ t, birth t ≤ u → u ≤ death n w t → (f t ↔ fixed v r t)

lemma forced_value : Forced n w u v r (value n w u v r f) := by
  intro t a b
  have free : ¬ Free n w u r t := by unfold Free; omega
  simp [value, free]

lemma reflect_forced (h : Forced n w u v r f) :
    Forced n w (w+n-u) (w-n-v) (w-n+r) (fun t => f (w-n-1-t)) := by
  intro t a b
  apply (h _ (by unfold birth; unfold death at b; omega)
    (by unfold death; unfold birth at a; omega)).trans
  unfold fixed
  split_ifs <;> omega

/-- The small probes around v reach the turn from every side. -/
def Room (n w u v : ℤ) : Prop :=
  2*(w-n)+2 ≤ u+v ∧ u+v ≤ 2*n-2 ∧ 2 ≤ u-v ∧ u-v ≤ 2*n-2

lemma reflect_room (hr : Room n w u v) : Room n w (w+n-u) (w-n-v) := by
  unfold Room at *
  omega

def Mark (v r p : ℤ) : Prop :=
  p = 0 ∨ ((p+r)%2 = 1 ∧ p ≤ v) ∨ ((p+r)%2 = 0 ∧ p ≤ -v)

/-- For p up to |v|+1, use the rightmost horizontal or leftmost vertical
candidate. For p at least |v|+2, probe immediately to either side of v.
The two fixed bits disagree, whereas emptiness forces them to agree. -/
theorem quiet_mark (hw : n ≤ w) (hr : Room n w u v)
    (h : Forced n w u v r f) (lo : 0 ≤ p) (hi : p < n) :
    Quiet n w u r p f ↔ Mark v r p := by
  rw [quiet_front hw hi]
  have probe (t : ℤ) (a : -(max v (-v))-2 ≤ t) (b : t ≤ max v (-v)+1) :
      f t ↔ fixed v r t :=
    h t (by unfold birth; unfold Room at hr; omega) (by unfold death; unfold Room at hr; omega)
  unfold Room at hr
  unfold Mark
  constructor
  · intro q
    by_cases h0 : p = 0
    · exact .inl h0
    by_cases small : p ≤ max v (-v)+1
    · have ph : phase u r p = r := by unfold phase; rw [ite_eq_left (by omega)]
      rw [ph] at q
      by_cases odd : (p+r)%2 = 1
      · have e := q (p-1) (by omega) (by omega) (by omega)
        rw [probe _ (by omega) (by omega), fixed, ite_eq_left (by omega)] at e
        omega
      · have e := q (-p) (by omega) (by omega) (by omega)
        rw [probe _ (by omega) (by omega), fixed, ite_eq_left (by omega)] at e
        omega
    · let s := phase u r p
      let a := v - 1 - (v-1-s)%2
      let b := v + (s-v)%2
      have ha : v-2 ≤ a ∧ a < v ∧ a%2 = s%2 := by unfold a; omega
      have hb : v ≤ b ∧ b ≤ v+1 ∧ b%2 = s%2 := by unfold b; omega
      have x := q a (by omega) (by omega) ha.2.2
      have y := q b (by omega) (by omega) hb.2.2
      rw [probe a (by omega) (by omega), fixed] at x
      rw [probe b (by omega) (by omega), fixed] at y
      split at x <;> split at y <;> omega
  · intro mark t a b ht
    have ph : phase u r p = r := by unfold phase; rw [ite_eq_left (by omega)]
    rw [ph] at ht
    rw [probe t (by omega) (by omega), fixed, ite_eq_left ht]
    omega

/-- The one-layer corner contributes no orientation, so start at 1. -/
def corner (v r : ℤ) : Finset ℤ :=
  if 0 ≤ v then band 1 v r else band 1 (-v) (1-r)

lemma mem_corner : p ∈ corner v r ↔
    1 ≤ p ∧ p < max v (-v) ∧ Mark v r (p+1) := by
  unfold corner Mark
  split <;> rw [mem_band] <;> omega

lemma corner_card (v r : ℤ) :
    ((corner v r).card : ℤ) = Stable.F v (sign v r) := by
  unfold corner
  split <;> rw [band_count, Stable.F, Stable.k, sign] <;> omega

lemma corner_range (hw : n ≤ w) (hr : Room n w u v) (h : p ∈ corner v r) :
    1 ≤ p ∧ p+1 < n := by
  rw [mem_corner] at h
  unfold Room at hr
  omega

lemma corner_marks (hp : 1 ≤ p) :
    p ∈ corner v r ↔ ¬ Mark v r p ∧ Mark v r (p-1) ∧ Mark v r (p+1) := by
  rw [mem_corner]
  unfold Mark
  omega

end Arithmetic

/-- Index by the occupied interface of each two-layer strip. -/
def stripSet (n w : ℕ) (_u v r : ℤ) : Finset ℤ :=
  corner v r ∪
    (corner ((w:ℤ)-n-v) ((w:ℤ)-n+r)).image (fun q => (w:ℤ)+n-1-q)

lemma mem_stripSet : p ∈ stripSet n w u v r ↔
    p ∈ corner v r ∨ (w:ℤ)+n-1-p ∈ corner ((w:ℤ)-n-v) ((w:ℤ)-n+r) := by
  rw [stripSet, mem_union, mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨q,mem,eq⟩
    rw [show (w:ℤ)+n-1-p=q by omega]
    exact mem
  · intro mem
    exact ⟨_,mem,by omega⟩

theorem early_iff (h : Normal B u v r) (hw : n ≤ w) (hr : Room n w u v)
    (lo : 0 ≤ p) (hi : p < n) :
    Layers.Empty B p ↔ Mark v r p :=
  (quiet_iff h).symm.trans (quiet_mark (by omega) hr forced_value lo hi)

theorem late_iff (h : Normal B u v r) (hw : n ≤ w) (hr : Room n w u v)
    (lo : 0 ≤ (w:ℤ)+n-1-p) (hi : (w:ℤ)+n-1-p < n) :
    Layers.Empty B p ↔ Mark ((w:ℤ)-n-v) ((w:ℤ)-n+r) ((w:ℤ)+n-1-p) :=
  (quiet_iff h).symm.trans (reflect_quiet.trans
    (quiet_mark (by omega) (reflect_room hr) (reflect_forced forced_value) lo hi))

theorem early_flip (h : Normal B u v r) (hw : n ≤ w) (hr : Room n w u v)
    (lo : 1 ≤ p) (hi : p+1 < n) :
    (¬ Layers.Empty B p ∧ Layers.Empty B (p-1) ∧ Layers.Empty B (p+1)) ↔
      p ∈ corner v r := by
  rw [early_iff h hw hr (by omega) (by omega), early_iff h hw hr (by omega) (by omega),
      early_iff h hw hr (by omega) (by omega), corner_marks lo]

theorem late_flip (h : Normal B u v r) (hw : n ≤ w) (hr : Room n w u v)
    (lo : 1 ≤ (w:ℤ)+n-1-p) (hi : (w:ℤ)+n-1-p+1 < n) :
    (¬ Layers.Empty B p ∧ Layers.Empty B (p-1) ∧ Layers.Empty B (p+1)) ↔
      (w:ℤ)+n-1-p ∈ corner ((w:ℤ)-n-v) ((w:ℤ)-n+r) := by
  rw [late_iff h hw hr (by omega) (by omega), late_iff h hw hr (by omega) (by omega),
      late_iff h hw hr (by omega) (by omega), corner_marks lo,
      show (w:ℤ)+n-1-(p-1)=(w:ℤ)+n-1-p+1 by omega,
      show (w:ℤ)+n-1-(p+1)=(w:ℤ)+n-1-p-1 by omega, and_comm (a:=Mark _ _ (_+1))]

/-- The exact criterion used when restoring the strips after normalization. -/
theorem flip_iff (h : Normal B u v r) (hw : n ≤ w) (hr : Room n w u v)
    (hm : (Bridge.singles B).card < n-1) :
    Normalize.Flip B p ↔ p ∈ stripSet n w u v r := by
  rw [mem_stripSet]
  constructor
  · intro f
    rcases Normalize.side B hw hm f with ⟨l,b⟩ | ⟨l,b⟩
    · exact .inl ((early_flip h hw hr l (by omega)).mp f)
    · exact .inr ((late_flip h hw hr (by omega) (by omega)).mp f)
  · rintro (k|k)
    · obtain ⟨l,b⟩ := corner_range (by omega) hr k
      exact (early_flip h hw hr l b).mpr k
    · obtain ⟨l,b⟩ := corner_range (by omega) (reflect_room hr) k
      exact (late_flip h hw hr l b).mpr k

/-- Count the two disjoint sets of isolated strips. The vertical and
horizontal phases at the two ends give the same sign after reflection. -/
theorem card_stripSet_int (hw : n ≤ w) (hr : Room n w u v) (r : ℤ) :
    ((stripSet n w u v r).card : ℤ) =
      Stable.pair Stable.F ((w:ℤ)-n) v (sign v r) := by
  let mirror := fun q : ℤ => (w:ℤ)+n-1-q
  have inj : Function.Injective mirror := by
    intro a b e
    unfold mirror at e
    omega
  have hd : Disjoint (corner v r)
      ((corner ((w:ℤ)-n-v) ((w:ℤ)-n+r)).image mirror) := by
    rw [disjoint_left]
    intro p f g
    obtain ⟨q,k,rfl⟩ := mem_image.mp g
    have l := corner_range (by omega) hr f
    have b := corner_range (by omega) (reflect_room hr) k
    unfold mirror at l
    omega
  rw [stripSet, card_union_of_disjoint hd, card_image_of_injective _ inj,
      Nat.cast_add, corner_card, corner_card,
      show sign ((w:ℤ)-n-v) ((w:ℤ)-n+r) = sign v r by unfold sign; omega]
  rfl

theorem card_stripSet (hw : n ≤ w) (hr : Room n w u v) (r : ℤ) :
    (stripSet n w u v r).card =
      (Stable.pair Stable.F ((w:ℤ)-n) v (((u+r+1)%2+(u+v)%2)%2)).toNat := by
  rw [show ((u+r+1)%2+(u+v)%2)%2 = sign v r by unfold sign; omega,
      ← card_stripSet_int hw hr r]
  simp

/-- The weaker centre margins used here already follow from the budget. -/
theorem room_of_cost {m a b h : ℤ} (hw : n ≤ w) (large : m+((w:ℤ)-n)+2 ≤ n)
    (pay : Stable.cost ((w:ℤ)-n) a b h (Stable.center n ((w:ℤ)-n) a b) = m) :
    Room n w ((w:ℤ)-b) a := by
  have fit := Stable.fit (by omega) large pay
  unfold Room
  dsimp [Stable.center] at fit
  omega


theorem room_of_normal (h : Normal B u v r) (hi : Separation.Interior n w u v)
    (hw : n ≤ w) (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ))
    (large : ((Bridge.singles B).card:ℤ)+((w:ℤ)-n)+2 ≤ n) : Room n w u v := by
  have room := room_of_cost hw large (h.count hi hw mid).symm
  rw [show (w:ℤ)-((w:ℤ)-u)=u by omega] at room
  exact room

theorem flip_iff_of_large (h : Normal B u v r) (hi : Separation.Interior n w u v)
    (hw : n ≤ w) (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ))
    (large : ((Bridge.singles B).card:ℤ)+((w:ℤ)-n)+2 ≤ n) :
    Normalize.Flip B p ↔ p ∈ stripSet n w u v r :=
  flip_iff h hw (room_of_normal h hi hw mid large) (by omega)

/-- The first and second pairs of opposite corners contribute, respectively,
isolated strips and free whole tracks. -/
theorem choices (hw : n ≤ w) (hr : Room n w u v)
    (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ)) (r : ℤ) :
    (stripSet n w u v r).card + (freeSet n w u r).card =
      (Stable.flips ((w:ℤ)-n) v ((w:ℤ)-u) ((u+r+1)%2)
        (Stable.center n ((w:ℤ)-n) v ((w:ℤ)-u))).toNat := by
  have a := card_stripSet_int hw hr r
  have b := (card_sides (n:=(n:ℤ)) (w:=(w:ℤ)) (by omega) mid r).2
  rw [freeSet_eq hw mid, Stable.flips]
  have hs : (((u+r+1)%2+Stable.center n ((w:ℤ)-n) v ((w:ℤ)-u))%2) = sign v r := by
    unfold sign Stable.center
    omega
  rw [hs, ← a, ← show axis u r = (u+r+1)%2 by rfl, ← b]
  omega

end Tatami.Strips
