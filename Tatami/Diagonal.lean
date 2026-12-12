module

public import Mathlib.Data.Nat.Find

/-!
Coordinates start at 1. Each cell of a domino points to its partner.
Along a layer x + y = const, read in increasing x and take the sign of the change in x − y.
-/
@[expose] public section

namespace Tatami.Diagonal

inductive Arrow where
  | east | north | west | south | single
  deriving DecidableEq

open Arrow

def Pos (a : Arrow) : Prop := a = east ∨ a = south
def Neg (a : Arrow) : Prop := a = west ∨ a = north

lemma not_pos_of_neg {a : Arrow} (ha : Neg a) : ¬ Pos a := by
  rcases ha with rfl | rfl <;> simp [Pos]

def Inside (w h x y : ℕ) : Prop := 1 ≤ x ∧ x ≤ w ∧ 1 ≤ y ∧ y ≤ h

/-- Arrows stay inside the board and occur in opposite pairs. The exterior values are immaterial. -/
structure Placement (w h : ℕ) where
  arr : ℕ → ℕ → Arrow
  right : ∀ x y, Inside w h x y → arr x y = east →
    x < w ∧ arr (x+1) y = west
  up : ∀ x y, Inside w h x y → arr x y = north →
    y < h ∧ arr x (y+1) = south
  left : ∀ x y, Inside w h x y → arr x y = west →
    1 < x ∧ arr (x-1) y = east
  down : ∀ x y, Inside w h x y → arr x y = south →
    1 < y ∧ arr x (y-1) = north
def Covered {w h : ℕ} (a : Placement w h) (x y : ℕ) : Prop :=
  a.arr x y = east ∨ a.arr x y = north ∨ a.arr x (y+1) = east ∨ a.arr (x+1) y = north

/-- Every 2 × 2 block contains a complete domino. -/
structure Board (w h : ℕ) extends Placement w h where
  tatami : ∀ x y, Inside w h x y → x < w → y < h → Covered toPlacement x y

variable {w h : ℕ} (B : Board w h) {x y i j : ℕ}

/-- The upper-left and lower-right cells detect all four possible edges in a 2 × 2 block. -/
theorem local_iff (a : Placement w h) (hxy : Inside w h x y) (hx : x < w) (hy : y < h) :
    Covered a x y ↔ Pos (a.arr x (y+1)) ∨ Neg (a.arr (x+1) y) := by
  constructor
  · rintro (e | n | e | n)
    · exact .inr (.inl (a.right x y hxy e).2)
    · exact .inl (.inr (a.up x y hxy n).2)
    · exact .inl (.inl e)
    · exact .inr (.inr n)
  · rintro ((e | s) | (l | n))
    · exact .inr (.inr (.inl e))
    · exact .inr (.inl (a.down x (y+1) (by unfold Inside at *; omega) s).2)
    · exact .inl (a.left (x+1) y (by unfold Inside at *; omega) l).2
    · exact .inr (.inr (.inr n))

theorem adjacent (hxy : Inside w h x y) (hx : x < w) (hy : y < h) :
    Pos (B.arr x (y+1)) ∨ Neg (B.arr (x+1) y) :=
  (local_iff _ hxy hx hy).mp (B.tatami x y hxy hx hy)

/-- Every sign following a nonpositive sign on a layer is negative. -/
theorem ordered {x y i j : ℕ} (hxy : Inside w h x y) (hij : Inside w h i j)
    (hs : x + y = i + j) (hlt : x < i) :
    Pos (B.arr x y) ∨ Neg (B.arr i j) := by
  have hh : Inside w h x (y-1) := by unfold Inside at *; omega
  have a := adjacent B hh (by unfold Inside at *; omega) (by unfold Inside at *; omega)
  rw [show y - 1 + 1 = y by unfold Inside at *; omega] at a
  rcases a with a | a
  · exact .inl a
  by_cases h1 : i = x + 1
  · rw [h1, show j = y - 1 by omega]
    exact .inr a
  have next : Inside w h (x+1) (y-1) := by unfold Inside at *; omega
  exact .inr ((ordered next hij (by omega) (by omega)).resolve_left (not_pos_of_neg a))
termination_by i - x
decreasing_by omega

/-- A layer consists of positive signs, at most one zero, and negative signs. Either run may be empty. -/
theorem shape (s : ℕ) :
    ∃ k : ℕ, ∀ x y, Inside w h x y → x + y = s →
      (x < k → Pos (B.arr x y)) ∧
      (x = k → B.arr x y = single ∨ Neg (B.arr x y)) ∧
      (k < x → Neg (B.arr x y)) := by
  classical
  let P := fun i => ∃ j, Inside w h i j ∧ i + j = s ∧ ¬ Pos (B.arr i j)
  by_cases ex : ∃ i, P i
  · refine ⟨Nat.find ex, ?_⟩
    obtain ⟨j, hj, hs, hn⟩ := Nat.find_spec ex
    intro x y hxy hsum
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
    · by_contra hneg
      exact Nat.find_min ex hx ⟨y, hxy, hsum, hneg⟩
    · rw [hx, show y = j by omega]
      cases a : B.arr (Nat.find ex) j <;> simp [a, Pos, Neg] at hn ⊢
    · exact (ordered B hj hxy (by omega) hx).resolve_left hn
  · refine ⟨w + 1, fun x y hxy hsum => ⟨fun _ => ?_, ?_, ?_⟩⟩
    · by_contra hneg
      exact ex ⟨x, y, hxy, hsum, hneg⟩
    · unfold Inside at *; omega
    · unfold Inside at *; omega

theorem unique_single (hxy : Inside w h x y) (hij : Inside w h i j)
    (hs : x + y = i + j) (hx : B.arr x y = single) (hi : B.arr i j = single) :
    x = i ∧ y = j := by
  rcases lt_trichotomy x i with lt | eq | gt
  · have := ordered B hxy hij hs lt
    simp [Pos, Neg, hx, hi] at this
  · omega
  · have := ordered B hij hxy hs.symm gt
    simp [Pos, Neg, hx, hi] at this

/-- An east arrow would have to precede a north arrow on the same layer.
    Their endpoints would then coincide or give a negative sign followed by a positive one. -/
theorem uniform (hxy : Inside w h x y) (hij : Inside w h i j)
    (hs : x + y = i + j) (he : B.arr x y = east) (hn : B.arr i j = north) :
    False := by
  have lt : x < i := by
    rcases lt_trichotomy x i with lt | eq | gt
    · exact lt
    · rw [eq, show y = j by omega, hn] at he
      contradiction
    · have := ordered B hij hxy hs.symm gt
      simp [Pos, Neg, he, hn] at this
  obtain ⟨hw, westward⟩ := B.right x y hxy he
  obtain ⟨hh, southward⟩ := B.up i j hij hn
  by_cases same : x + 1 = i
  · rw [same, show y = j + 1 by omega, southward] at westward
    contradiction
  have h1 : Inside w h (x+1) y := by unfold Inside at *; omega
  have h2 : Inside w h i (j+1) := by unfold Inside at *; omega
  have := ordered B h1 h2 (by omega) (by omega)
  simp [Pos, Neg, westward, southward] at this

theorem incoming_uniform (hxy : Inside w h x y) (hij : Inside w h i j)
    (hs : x + y = i + j) (hw : B.arr x y = west) (hd : B.arr i j = south) :
    False := by
  obtain ⟨hx, he⟩ := B.left x y hxy hw
  obtain ⟨hj, hn⟩ := B.down i j hij hd
  have h1 : Inside w h (x-1) y := by unfold Inside at *; omega
  have h2 : Inside w h i (j-1) := by unfold Inside at *; omega
  exact uniform B h1 h2 (by omega) he hn

/-- Arrows on opposite sides of a sign change have a common axis. -/
def Axis (a b : Arrow) : Prop := (a = east ∧ b = west) ∨ (a = south ∧ b = north)

lemma same_axis (hxy : Inside w h x y) (hij : Inside w h i j)
    (hs : x + y = i + j) (hp : Pos (B.arr x y)) (hn : Neg (B.arr i j)) :
    Axis (B.arr x y) (B.arr i j) := by
  rcases hp with e | s <;> rcases hn with l | n
  · exact .inl ⟨e, l⟩
  · exact (uniform B hxy hij hs e n).elim
  · exact (incoming_uniform B hij hxy hs.symm l s).elim
  · exact .inr ⟨s, n⟩

/-- On a layer with both signs, each run consists of identical arrows.
    The runs meet at a pair of parallel dominoes or enclose an interior monomer. -/
theorem pivot (hxy : Inside w h x y) (hij : Inside w h i j)
    (hs : x + y = i + j) (hp : Pos (B.arr x y)) (hn : Neg (B.arr i j)) :
    ∃ k l, k + l = x + y ∧ Inside w h k l ∧ Inside w h (k-1) (l+1) ∧
      (∀ r t, Inside w h r t → r + t = x + y → r < k → B.arr r t = B.arr x y) ∧
      (∀ r t, Inside w h r t → r + t = x + y → k < r → B.arr r t = B.arr i j) ∧
      (B.arr k l = B.arr i j ∨ (B.arr k l = single ∧ Inside w h (k+1) (l-1))) := by
  obtain ⟨k, hk⟩ := shape B (x+y)
  have hkx : x < k := by
    rcases lt_trichotomy x k with lt | eq | gt
    · exact lt
    · rcases (hk x y hxy rfl).2.1 eq with a | a
      · simp [Pos, a] at hp
      · exact (not_pos_of_neg a hp).elim
    · exact (not_pos_of_neg ((hk x y hxy rfl).2.2 gt) hp).elim
  have hki : k ≤ i := Nat.le_of_not_gt fun lt =>
    not_pos_of_neg hn ((hk i j hij hs.symm).1 lt)
  let l := x + y - k
  have sum : k + l = x + y := by unfold l; omega
  have inner : Inside w h k l := by unfold Inside at *; omega
  have prev : Inside w h (k-1) (l+1) := by unfold Inside at *; omega
  have ax := same_axis B hxy hij hs hp hn
  have right : ∀ r t, Inside w h r t → r + t = x + y → Neg (B.arr r t) →
      B.arr r t = B.arr i j := by
    intro r t hrt he hn'
    have ax' := same_axis B hxy hrt he.symm hp hn'
    rcases ax with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [Axis, a] at ax' <;> rw [ax', b]
  refine ⟨k, l, sum, inner, prev, ?_, ?_, ?_⟩
  · intro r t hrt he hlt
    have ax' := same_axis B hrt hij (he.trans hs) ((hk r t hrt he).1 hlt) hn
    rcases ax with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [Axis, b] at ax' <;> rw [ax', a]
  · intro r t hrt he hgt
    exact right r t hrt he ((hk r t hrt he).2.2 hgt)
  · rcases (hk k l inner sum).2.1 rfl with singleK | negK
    · have ne : k ≠ i := by
        intro eq
        rw [eq, show l = j by omega] at singleK
        simp [Neg, singleK] at hn
      exact .inr ⟨singleK, by unfold Inside at *; omega⟩
    · exact .inl (right k l inner sum negK)

/-! Gap p separates the layers x + y = p + 1 and x + y = p + 2. An empty gap admits either label. -/

def Horizontal (p : ℤ) : Prop :=
  ∀ x y, Inside w h x y → (x:ℤ) + y = p + 1 → B.arr x y ≠ north

def Vertical (p : ℤ) : Prop :=
  ∀ x y, Inside w h x y → (x:ℤ) + y = p + 1 → B.arr x y ≠ east

theorem orientation (p : ℤ) : Horizontal B p ∨ Vertical B p := by
  by_cases ex : ∃ x y, Inside w h x y ∧ (x:ℤ) + y = p + 1 ∧ B.arr x y = east
  · obtain ⟨x, y, hxy, hs, he⟩ := ex
    exact .inl fun i j hij _ hn => uniform B hxy hij (by omega) he hn
  · exact .inr fun i j hij hs he => ex ⟨i,j,hij,hs,he⟩

/-- The allowed horizontal and vertical edges meet at a cell. The tatami rule
    requires at least one of them, and the matching permits at most one. -/
theorem horiz_vert {p : ℤ} (a : Horizontal B p) (b : Vertical B (p+1))
    (hc : Inside w h x y) (hx : x < w) (hy : y < h) (hs : (x:ℤ) + y = p + 1) :
    B.arr x y = east ↔ B.arr (x+1) y ≠ north := by
  constructor
  · intro he
    rw [(B.right x y hc he).2]
    exact Arrow.noConfusion
  · intro hn
    have hc' : Inside w h x (y+1) := by unfold Inside at *; omega
    have c : B.arr x y = east ∨ B.arr x y = north ∨
        B.arr x (y+1) = east ∨ B.arr (x+1) y = north := B.tatami x y hc hx hy
    exact c.resolve_right fun k =>
      hn ((k.resolve_left (a x y hc hs)).resolve_left (b x (y+1) hc' (by omega)))

theorem vert_horiz {p : ℤ} (a : Vertical B p) (b : Horizontal B (p+1))
    (hc : Inside w h x y) (hx : x < w) (hy : y < h) (hs : (x:ℤ) + y = p + 1) :
    B.arr x y ≠ north ↔ B.arr x (y+1) = east := by
  constructor
  · intro hn
    have hc' : Inside w h (x+1) y := by unfold Inside at *; omega
    have c : B.arr x y = east ∨ B.arr x y = north ∨
        B.arr x (y+1) = east ∨ B.arr (x+1) y = north := B.tatami x y hc hx hy
    exact ((c.resolve_left (a x y hc hs)).resolve_left hn).resolve_right
      (b (x+1) y hc' (by omega))
  · intro he hn
    rw [(B.up x y hc hn).2] at he
    contradiction

/-- Track t consists of the two diagonals x − y = t and x − y = t + 1. -/
def Active (p t : ℤ) : Prop :=
  if (p+t) % 2 = 1 then Horizontal B p else Vertical B p

def TrackBit (p t : ℤ) : Prop :=
  let x := ((p+t+2)/2).toNat
  let y := ((p-t+1)/2).toNat
  if (p+t) % 2 = 1 then B.arr x y = east else B.arr x y ≠ north

theorem bit_step {p t : ℤ} (a : Active B p t) (b : Active B (p+1) t)
    (lo : -p ≤ t) (bottom : p + 2 - 2*h ≤ t)
    (hi : t ≤ p - 1) (top : t ≤ 2*(w:ℤ) - p - 3) :
    TrackBit B p t ↔ TrackBit B (p+1) t := by
  let x := ((p+t+2)/2).toNat
  let y := ((p-t+1)/2).toNat
  have hc : Inside w h x y := by unfold Inside x y; omega
  have hx : x < w := by unfold x; omega
  have hy : y < h := by unfold y; omega
  have hs : (x:ℤ) + y = p + 1 := by unfold x y; omega
  unfold Active at a b
  unfold TrackBit
  by_cases odd : (p+t)%2 = 1
  · have even : (p+1+t)%2 ≠ 1 := by omega
    have ex : ((p+1+t+2)/2).toNat = x+1 := by unfold x; omega
    have ey : ((p+1-t+1)/2).toNat = y := by unfold y; omega
    simp only [odd, even, ite_true, ite_false, ex, ey] at a b ⊢
    exact horiz_vert B a b hc hx hy hs
  · have odd' : (p+1+t)%2 = 1 := by omega
    have ex : ((p+1+t+2)/2).toNat = x := by unfold x; omega
    have ey : ((p+1-t+1)/2).toNat = y+1 := by unfold y; omega
    simp only [odd, odd', ite_true, ite_false, ex, ey] at a b ⊢
    exact vert_horiz B a b hc hx hy hs

/-- The matching bit is constant along a segment of an active track. -/
theorem conserved {p r t : ℤ} (pr : p ≤ r)
    (a : ∀ k, p ≤ k → k ≤ r → Active B k t)
    (lo : max (-p) (r + 1 - 2*h) ≤ t) (hi : t ≤ min (p - 1) (2*(w:ℤ) - r - 2)) :
    TrackBit B p t ↔ TrackBit B r t := by
  by_cases eq : p = r
  · rw [eq]
  have first := bit_step B (a p (by omega) pr) (a (p+1) (by omega) (by omega))
    (by omega) (by omega) (by omega) (by omega)
  exact first.trans (conserved (p := p+1) (r := r) (by omega)
    (fun k _ _ => a k (by omega) (by omega)) (by omega) (by omega))
termination_by (r-p).toNat
decreasing_by omega

/-- On layer p = u, the sign changes at the transverse coordinate v. -/
def Turn (u v : ℤ) : Prop :=
  ∀ x y, Inside w h x y → (x:ℤ) + y = u + 1 →
    (Pos (B.arr x y) ↔ (x:ℤ) - y < v) ∧ (Neg (B.arr x y) ↔ v < (x:ℤ) - y)

theorem turn_exists (hxy : Inside w h x y) (hij : Inside w h i j)
    (hs : x + y = i + j) (hp : Pos (B.arr x y)) (hn : Neg (B.arr i j)) :
    ∃ v : ℤ, let u := (x:ℤ)+y-1; Turn B u v ∧
      2 ≤ u+v ∧ u+v ≤ 2*w-2 ∧ 2 ≤ u-v ∧ u-v ≤ 2*h-2 := by
  obtain ⟨k,l,sum,c,pre,pl,mi,mid⟩ := pivot B hxy hij hs hp hn
  have hp' := not_pos_of_neg hn
  have hn' : ¬ Neg (B.arr x y) := fun neg => not_pos_of_neg neg hp
  rcases mid with minus | ⟨singleK,post⟩
  · refine ⟨(k:ℤ) - l - 1, ?_⟩
    dsimp only
    refine ⟨?_, by unfold Inside at *; omega⟩
    intro r t hrt eq
    by_cases lt : r < k
    · rw [pl r t hrt (by omega) lt]
      simp [hp, hn']
      omega
    · have arrow : B.arr r t = B.arr i j := by
        by_cases equal : r = k
        · rw [equal, show t = l by omega, minus]
        · exact mi r t hrt (by omega) (by omega)
      rw [arrow]
      simp [hn,hp']
      omega
  · refine ⟨(k:ℤ) - l, ?_⟩
    dsimp only
    refine ⟨?_, by unfold Inside at *; omega⟩
    intro r t hrt eq
    rcases lt_trichotomy r k with lt | equal | gt
    · rw [pl r t hrt (by omega) lt]
      simp [hp, hn']
      omega
    · rw [equal, show t = l by omega, singleK]
      simp [Pos,Neg]
    · rw [mi r t hrt (by omega) gt]
      simp [hn,hp']
      omega

/-- On the outgoing segment the bit is true precisely when t < v. -/
theorem after_turn {u v t : ℤ} (turn : Turn B u v)
    (prev : Active B (u-1) (t+1))
    (lo : max (-u) (u + 1 - 2*h) ≤ t) (hi : t ≤ min (u - 1) (2*(w:ℤ) - u - 2)) :
    TrackBit B u t ↔ t < v := by
  let x := ((u+t+2)/2).toNat
  let y := ((u-t+1)/2).toNat
  have hc : Inside w h x y := by unfold Inside x y; omega
  have hs : (x:ℤ) + y = u + 1 := by unfold x y; omega
  obtain ⟨pos,neg⟩ := turn x y hc hs
  unfold Active at prev
  rw [show u - 1 + (t+1) = u+t by omega] at prev
  unfold TrackBit
  by_cases odd : (u+t)%2 = 1
  · have hv : (x:ℤ) - y = t := by unfold x y; omega
    simp only [odd,ite_true] at prev ⊢
    have noS : B.arr x y ≠ south := by
      intro south'
      obtain ⟨iy, n⟩ := B.down x y hc south'
      exact prev x (y-1) (by unfold Inside at *; omega) (by omega) n
    simp only [Pos, noS, or_false, hv] at pos
    exact pos
  · have hv : (x:ℤ) - y = t+1 := by unfold x y; omega
    simp only [odd,ite_false] at prev ⊢
    have noW : B.arr x y ≠ west := by
      intro hw
      obtain ⟨ix, e⟩ := B.left x y hc hw
      exact prev (x-1) y (by unfold Inside at *; omega) (by omega) e
    simp only [Neg, noW, false_or, hv] at neg
    change B.arr x y ≠ north ↔ _
    rw [Ne, neg]
    omega

/-- On the incoming segment the bit is true precisely when t ≥ v. -/
theorem before_turn {p v t : ℤ} (turn : Turn B (p+1) v)
    (next : Active B (p+1) (t+1))
    (lo : max (-p) (p + 1 - 2*h) ≤ t) (hi : t ≤ min (p - 1) (2*(w:ℤ) - p - 2)) :
    TrackBit B p t ↔ v ≤ t := by
  let x := ((p+t+2)/2).toNat
  let y := ((p-t+1)/2).toNat
  have hc : Inside w h x y := by unfold Inside x y; omega
  have hs : (x:ℤ) + y = p + 1 := by unfold x y; omega
  unfold Active at next
  rw [show (p+1+(t+1))%2 = (p+t)%2 by omega] at next
  unfold TrackBit
  by_cases odd : (p+t)%2 = 1
  · have hv : (x:ℤ) - y = t := by unfold x y; omega
    have he : Inside w h (x+1) y := by unfold Inside x y; omega
    simp only [odd,ite_true] at next ⊢
    have non := next (x+1) y he (by omega)
    have neg := (turn (x+1) y he (by omega)).2
    simp only [Neg, non, or_false] at neg
    constructor
    · intro a
      have := neg.mp (B.right x y hc a).2
      omega
    · intro g
      exact (B.left (x+1) y he (neg.mpr (by omega))).2
  · have hv : (x:ℤ) - y = t+1 := by unfold x y; omega
    have hu : Inside w h x (y+1) := by unfold Inside x y; omega
    simp only [odd,ite_false] at next ⊢
    have noe := next x (y+1) hu (by omega)
    have pos := (turn x (y+1) hu (by omega)).1
    simp only [Pos, noe, false_or] at pos
    constructor
    · intro a
      by_contra g
      exact a (B.down x (y+1) hu (pos.mpr (by omega))).2
    · intro g a
      have := pos.mp (B.up x y hc a).2
      omega

/-- Both ends of a track spanning consecutive turns prescribe the same bit.
    This compatibility condition gives the horizontal separation bound. -/
theorem overlap {u₁ u₂ v₁ v₂ t : ℤ} (p1 : Turn B u₁ v₁) (p2 : Turn B u₂ v₂)
    (lt : u₁ < u₂) (a : ∀ k, u₁ ≤ k → k < u₂ → Active B k t)
    (prev : Active B (u₁-1) (t+1)) (next : Active B u₂ (t+1))
    (lo : max (-u₁) (u₂ - 2*h) ≤ t)
    (hi : t ≤ min (u₁ - 1) (2*(w:ℤ) - u₂ - 1)) :
    t < v₁ ↔ v₂ ≤ t := by
  have leftEnd := after_turn B p1 prev (by omega) (by omega)
  have ct := conserved B (p := u₁) (r := u₂-1) (t := t) (by omega)
    (fun k l _ => a k l (by omega)) (by omega) (by omega)
  have rightEnd : TrackBit B (u₂-1) t ↔ v₂ ≤ t :=
    before_turn B (by simpa using p2) (by simpa using next) (by omega) (by omega)
  exact leftEnd.symm.trans (ct.trans rightEnd)

end Tatami.Diagonal
