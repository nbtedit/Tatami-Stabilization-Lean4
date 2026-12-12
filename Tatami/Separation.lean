module

public import Mathlib.Data.Int.Interval

/-!
Two successive changes of phase in a diagonal scan.

`u = x + y` and `v = x - y` are integers even when the centre is a
half-integer point. Hence the doubled coordinates are `u + v` and `u - v`.
The input is the local bit identity on the overlap of the two scans.
No assumption that this overlap contains an integer of the chosen parity
is needed.
-/

@[expose] public section

namespace Tatami.Separation

def Interior (n w u v : ℤ) : Prop :=
  2 ≤ u + v ∧ u + v ≤ 2*w - 2 ∧ 2 ≤ u - v ∧ u - v ≤ 2*n - 2

def Conserves (n w u₁ v₁ u₂ v₂ r : ℤ) : Prop :=
  ∀ t : ℤ, t % 2 = r % 2 →
    max (-u₁) (u₂ - 2*n) ≤ t → t ≤ min (u₁ - 1) (2*w - u₂ - 1) →
    (t < v₁ ↔ v₂ ≤ t)

variable {n w u₁ v₁ u₂ v₂ u₃ v₃ r s : ℤ}

-- At least one of every two consecutive integers has the required parity.
private theorem consecutive (a r : ℤ) :
    ∃ t : ℤ, t % 2 = r % 2 ∧ a ≤ t ∧ t ≤ a + 1 := by
  by_cases h : a % 2 = r % 2
  · exact ⟨a, h, by omega⟩
  · exact ⟨a+1, by omega, by omega⟩

-- A common value below both jumps or above both jumps is impossible.
-- Probe just below the earlier threshold and just above the later one.
theorem overlap_limits (a : Interior n w u₁ v₁) (b : Interior n w u₂ v₂)
    (h : Conserves n w u₁ v₁ u₂ v₂ r) :
    min v₁ v₂ - 1 ≤ max (-u₁) (u₂ - 2*n) ∧
    min (u₁ - 1) (2*w - u₂ - 1) ≤ max v₁ v₂ := by
  unfold Interior at a b
  constructor
  · apply Classical.byContradiction
    intro hl
    obtain ⟨t, ht, _, _⟩ := consecutive (min v₁ v₂ - 2) r
    have rel := h t ht (by omega) (by omega)
    omega
  · apply Classical.byContradiction
    intro hr
    obtain ⟨t, ht, _, _⟩ := consecutive (max v₁ v₂) r
    have rel := h t ht (by omega) (by omega)
    omega

/-- On a rectangle at least as wide as it is tall, the second change
lies to the right. The two inequalities retain the unit lattice slack. -/
theorem separated (hw : n ≤ w) (a : Interior n w u₁ v₁)
    (b : Interior n w u₂ v₂) (h : Conserves n w u₁ v₁ u₂ v₂ r) :
    2*n + v₁ - 1 ≤ u₂ ∧ u₁ - 1 ≤ v₂ ∧
    2*(n-1) ≤ (u₂ + v₂) - (u₁ + v₁) := by
  obtain ⟨lo, hi⟩ := overlap_limits a b h
  unfold Interior at a b
  omega

/-- In a nearly square rectangle the two centres can only lie close to
the left and right boundaries, respectively. Distances are doubled. -/
theorem boundary_budget (hw : n ≤ w) (a : Interior n w u₁ v₁)
    (b : Interior n w u₂ v₂) (h : Conserves n w u₁ v₁ u₂ v₂ r) :
    (u₁ + v₁) + (2*w - (u₂ + v₂)) ≤ 2*(w-n+1) ∧
    2*n + 1 ≤ u₁ + u₂ ∧ u₁ + u₂ ≤ 2*w - 1 := by
  obtain ⟨_, _, _⟩ := separated hw a b h
  unfold Interior at a b
  omega

/-- Three changes need a rectangle at least twice as wide as it is tall. -/
theorem three_require_double_width (hw : n ≤ w)
    (a : Interior n w u₁ v₁) (b : Interior n w u₂ v₂) (c : Interior n w u₃ v₃)
    (h : Conserves n w u₁ v₁ u₂ v₂ r) (k : Conserves n w u₂ v₂ u₃ v₃ s) :
    2*n ≤ w := by
  have l := (separated hw a b h).2.2
  have m := (separated hw b c k).2.2
  unfold Interior at a c
  omega

open Finset

/-- Positions of one parity in a half-open interval. Reversed endpoints
are allowed, giving the empty set. -/
def band (a b r : ℤ) : Finset ℤ :=
  (Ico a b).filter (fun t => t % 2 = r % 2)

theorem mem_band {a b t : ℤ} : t ∈ band a b r ↔
    a ≤ t ∧ t < b ∧ t % 2 = r % 2 := by
  simp only [band, mem_filter, mem_Ico, and_assoc]

/-- Each full pair of consecutive integers contributes one position. -/
theorem band_lower (a b r : ℤ) :
    b - a - 1 ≤ 2 * ((band a b r).card : ℤ) := by
  let f : ℤ → ℤ := fun i => a + 2*i + (r-a)%2
  have inj : Function.Injective f := by
    intro i j hij
    unfold f at hij
    omega
  have sub : (Ico 0 ((b-a)/2)).image f ⊆ band a b r := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    rw [mem_Ico] at hi
    rw [mem_band]
    unfold f
    omega
  have hc := card_le_card sub
  rw [card_image_of_injective _ inj, Int.card_Ico] at hc
  omega

private theorem apart {a b c d : ℤ} (h : b ≤ c) :
    Disjoint (band a b r) (band c d s) := by
  rw [disjoint_left]
  intro t ht kt
  exact (not_lt_of_ge (h.trans (mem_band.mp kt).1)) (mem_band.mp ht).2.1

/-- The two end intervals have the middle parity. The two intervals
next to the centre have the opposite parity. -/
def charged (n w u₁ v₁ u₂ v₂ r : ℤ) : Finset ℤ :=
  (band (-n) (-u₁) r ∪ band v₁ 0 (1-r)) ∪
  (band (w-n) v₂ (1-r) ∪ band (2*w-u₂) w r)

theorem charged_lower (hw : n ≤ w) (a : Interior n w u₁ v₁)
    (b : Interior n w u₂ v₂) (h : Conserves n w u₁ v₁ u₂ v₂ r) :
    2*n - w - 3 ≤ (charged n w u₁ v₁ u₂ v₂ r).card := by
  have gap := (separated hw a b h).2.2
  unfold Interior at a b
  have ac : Disjoint (band (-n) (-u₁) r) (band v₁ 0 (1-r)) := apart (by omega)
  have bd : Disjoint (band (w-n) v₂ (1-r)) (band (2*w-u₂) w r) := apart (by omega)
  have cross : Disjoint (band (-n) (-u₁) r ∪ band v₁ 0 (1-r))
      (band (w-n) v₂ (1-r) ∪ band (2*w-u₂) w r) := by
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨apart (by omega), apart (by omega)⟩, ⟨apart (by omega), apart (by omega)⟩⟩
  rw [charged, card_union_of_disjoint cross, card_union_of_disjoint ac,
    card_union_of_disjoint bd]
  have h₁ := band_lower (-n) (-u₁) r
  have h₂ := band_lower v₁ 0 (1-r)
  have h₃ := band_lower (w-n) v₂ (1-r)
  have h₄ := band_lower (2*w-u₂) w r
  omega

/-- Once each of these distinct positions has been charged to a monomer,
the threshold rules out two changes of phase. -/
theorem exclude_two {m : ℕ} (hw : n ≤ w)
    (a : Interior n w u₁ v₁) (b : Interior n w u₂ v₂)
    (h : Conserves n w u₁ v₁ u₂ v₂ r)
    (cost : (charged n w u₁ v₁ u₂ v₂ r).card ≤ m)
    (large : (m : ℤ) + (w-n) + 4 ≤ n) : False := by
  have := charged_lower hw a b h
  omega

/-!
For an integer index t, cuts with a surviving bit form the half-open
interval [birth t, death n w t). In the degenerate intervals t = -n
and t = w-1 the two boundary conditions still apply at a single corner.
The following predicates package the local rules independently of any
chosen representation of tiles.
-/

def birth (t : ℤ) := max (-t) (t+1)
def death (n w t : ℤ) := min (2*n+t) (2*w-t-1)

/-- No payment in a constant-parity stretch between events l and h.
Only endpoints strictly between the events have a boundary rule. -/
def Free (n w l h t : ℤ) (bit : Prop) : Prop :=
  (l < birth t → birth t < h → (bit ↔ 0 ≤ t)) ∧
  (l < death n w t → death n w t < h → (bit ↔ t < w-n))

/-- A bit assigned to each stretch, with no payment at t. At the first
and last events the incoming and outgoing bits are prescribed respectively. -/
def Unpaid (n w u₁ v₁ u₂ v₂ r t : ℤ) : Prop :=
  ∃ before middle after : Prop,
    (t % 2 = r % 2 → Free n w u₁ u₂ t middle) ∧
    (t % 2 = (1-r) % 2 →
      Free n w 0 u₁ t before ∧ Free n w u₂ (n+w) t after ∧
      (birth t < u₁ → u₁ ≤ death n w t → (before ↔ v₁ ≤ t)) ∧
      (birth t ≤ u₂ → u₂ < death n w t → (after ↔ t < v₂)))

/-- In the two outer intervals the entire life lies between the changes.
In each of the remaining intervals one endpoint value is incompatible
with the bit prescribed by the nearest change. -/
theorem must_pay {t : ℤ} (hw : n ≤ w) (a : Interior n w u₁ v₁)
    (b : Interior n w u₂ v₂) (h : Conserves n w u₁ v₁ u₂ v₂ r)
    (ht : t ∈ charged n w u₁ v₁ u₂ v₂ r) :
    t ∈ Ico (-n) w ∧ ¬ Unpaid n w u₁ v₁ u₂ v₂ r t := by
  have range := (boundary_budget hw a b h).2
  unfold Interior at a b
  simp only [charged, mem_union, mem_band] at ht
  constructor
  · rw [mem_Ico]; omega
  rintro ⟨before, middle, after, mid, outer⟩
  unfold Free birth death at mid outer
  rcases ht with ((h₁ | h₂) | (h₃ | h₄))
  · have hm := mid h₁.2.2
    have hb : middle := (hm.2 (by omega) (by omega)).mpr (by omega)
    have ht' := (hm.1 (by omega) (by omega)).mp hb
    omega
  · have hp := outer h₂.2.2
    have hb : before := (hp.2.2.1 (by omega) (by omega)).mpr (by omega)
    have ht' := (hp.1.1 (by omega) (by omega)).mp hb
    omega
  · have hp := outer h₃.2.2
    have hb : after := (hp.2.2.2 (by omega) (by omega)).mpr (by omega)
    have ht' := (hp.2.1.2 (by omega) (by omega)).mp hb
    omega
  · have hm := mid h₄.2.2
    have hb : middle := (hm.1 (by omega) (by omega)).mpr (by omega)
    have ht' := (hm.2 (by omega) (by omega)).mp hb
    omega

/-- A finite set of paid indices accounts for all distinct charges.
This form only needs a local consistency witness at each unpaid index. -/
theorem two_cost (hw : n ≤ w) (a : Interior n w u₁ v₁)
    (b : Interior n w u₂ v₂) (h : Conserves n w u₁ v₁ u₂ v₂ r)
    (paid : Finset ℤ)
    (ok : ∀ t ∈ Ico (-n) w, t ∉ paid → Unpaid n w u₁ v₁ u₂ v₂ r t) :
    2*n - w - 3 ≤ (paid.card : ℤ) := by
  have sub : charged n w u₁ v₁ u₂ v₂ r ⊆ paid := by
    intro t ht
    have need := must_pay hw a b h ht
    exact Classical.byContradiction fun hn => need.2 (ok t need.1 hn)
  have := card_le_card sub
  have := charged_lower hw a b h
  omega

/-- With no change of phase, opposite boundary prescriptions on the two
outside intervals already force at least n-1 payments. -/
theorem zero_cost (n w r : ℤ) (hn : 0 < n) (hw : n ≤ w) (paid : Finset ℤ)
    (ok : ∀ t ∈ Ico (-n) w, t % 2 = r % 2 → t ∉ paid →
      ∃ bit : Prop, Free n w 0 (n+w) t bit) :
    n - 1 ≤ (paid.card : ℤ) := by
  have sub : band (-n) 0 r ∪ band (w-n) w r ⊆ paid := by
    intro t ht
    simp only [mem_union, mem_band] at ht
    apply Classical.byContradiction
    intro he
    obtain ⟨bit, rule⟩ := ok t (by rw [mem_Ico]; omega) (by omega) he
    unfold Free birth death at rule
    have clash := (rule.1 (by omega) (by omega)).symm.trans (rule.2 (by omega) (by omega))
    omega
  have hcard := card_le_card sub
  rw [card_union_of_disjoint (apart (by omega))] at hcard
  have h₁ := band_lower (-n) 0 r
  have h₂ := band_lower (w-n) w r
  omega

/-! Extremal parameters. Take two vertical bidimers at (a, y) and
(a+n-1, n-y), with y = a+1 and a = (d+1)/2 rounded down.
The following result verifies their coordinates, agreement in the common
interval, and the sum of four integer parts. It does not construct tiles. -/

def sideCost (n x y : ℤ) : ℤ := (n-x-y)/2 + (y-x)/2

theorem extremal_parameters (m d : ℤ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hn : n = m + d + 2 + d%2)
    (compat : d%2 = 1 → m%2 = 0) :
    let a := (d+1)/2
    let b := d+1-a
    let y := a+1
    let w := n+d
    let p := a+y
    let q := a-y
    let s := 2*n+q-1
    let t := p-1
    max a b ≤ y ∧ y ≤ n-max a b ∧
    Interior n w p q ∧ Interior n w s t ∧ p < s ∧
    Conserves n w p q s t p ∧ sideCost n a y + sideCost n b y = m := by
  dsimp only
  unfold Interior Conserves sideCost
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega⟩
  intro i hi hlo hhi
  omega

end Tatami.Separation
