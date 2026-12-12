module

public import Challenge
public import Tatami.Bridge

/-!
# From pairings to arrows and back

Read the rows of the finite grid from bottom to top. Cell (i,j) has coordinates
(j+1,i+1) in the arrow model. A fixed point is a single square. The arrows
outside the rectangle are fixed to single for uniqueness and never counted.
-/

@[expose] public section

namespace Tatami.Matching

open Diagonal Diagonal.Arrow

variable {w n m x y : ℕ}

/-- Fix the irrelevant part of the infinite coordinate function. -/
def Canonical (B : Board w n) : Prop :=
  ∀ x y, ¬ Inside w n x y → B.arr x y = single

def Boards (w n m : ℕ) :=
  { B : Board w n // Canonical B ∧ (Bridge.singles B).card = m }

abbrev Matchings (w n m : ℕ) :=
  { f : Cell n w → Cell n w // IsTiling m f }

def xy (p : Cell n w) : ℕ × ℕ := (p.2.val + 1, p.1.val + 1)

theorem inside_xy (p : Cell n w) :
    Inside w n (xy p).1 (xy p).2 := by
  unfold Inside xy
  simp only
  omega

theorem xy_injective : Function.Injective (xy : Cell n w → ℕ × ℕ) := by
  intro p q h
  simp only [xy, Prod.ext_iff, Fin.ext_iff] at *
  omega

def cell (h : Inside w n x y) : Cell n w :=
  (⟨y-1, by unfold Inside at h; omega⟩, ⟨x-1, by unfold Inside at h; omega⟩)

theorem xy_cell (h : Inside w n x y) : xy (cell h) = (x,y) := by
  simp only [xy, cell, Prod.ext_iff]
  unfold Inside at h
  omega

theorem cell_xy (p : Cell n w) : cell (inside_xy p) = p :=
  xy_injective (xy_cell (inside_xy p))

def step (x y : ℕ) : Arrow → ℕ × ℕ
  | east => (x+1, y)
  | north => (x, y+1)
  | west => (x-1, y)
  | south => (x, y-1)
  | single => (x,y)

def opposite : Arrow → Arrow
  | east => west
  | north => south
  | west => east
  | south => north
  | single => single

theorem step_injective (hi : Inside w n x y) :
    Function.Injective (step x y) := by
  intro a b h
  unfold Inside at hi
  cases a <;> cases b <;> simp only [step, Prod.ext_iff] at h <;> first | rfl | omega

theorem step_back (hi : Inside w n x y) (a : Arrow) :
    step (step x y a).1 (step x y a).2 (opposite a) = (x,y) := by
  unfold Inside at hi
  cases a <;> simp [step, opposite] <;> omega

/-- An arrow at p reaches precisely the cell paired with p. -/
def Tracks (A : ℕ → ℕ → Arrow) (f : Cell n w → Cell n w) : Prop :=
  ∀ p, xy (f p) = step (xy p).1 (xy p).2 (A (xy p).1 (xy p).2)

variable {A : ℕ → ℕ → Arrow} {f : Cell n w → Cell n w}

lemma Tracks.edge (h : Tracks A f) (p q : Cell n w) (a : Arrow)
    (move : xy q = step (xy p).1 (xy p).2 a) :
    f p = q ↔ A (xy p).1 (xy p).2 = a := by
  rw [← xy_injective.eq_iff, h p, move]
  exact (step_injective (inside_xy p)).eq_iff

lemma Tracks.fixed (h : Tracks A f) (p : Cell n w) :
    f p = p ↔ A (xy p).1 (xy p).2 = single :=
  h.edge p p single rfl

/-- The same four internal dominoes in the two coordinate systems. -/
lemma Tracks.block (h : Tracks A f) (i i' : Fin n) (j j' : Fin w)
    (hi : i.val+1 = i'.val) (hj : j.val+1 = j'.val) :
    (f (i, j) = (i, j') ∨ f (i', j) = (i', j') ∨
     f (i, j) = (i', j) ∨ f (i, j') = (i', j')) ↔
    (A (j.val+1) (i.val+1) = east ∨ A (j.val+1) (i.val+1) = north ∨
     A (j.val+1) (i.val+2) = east ∨ A (j.val+2) (i.val+1) = north) := by
  rw [h.edge (i,j) (i,j') east (by simp [xy, step, hj]),
      h.edge (i',j) (i',j') east (by simp [xy, step, hj]),
      h.edge (i,j) (i',j) north (by simp [xy, step, hi]),
      h.edge (i,j') (i',j') north (by simp [xy, step, hi])]
  simp only [xy, ← hi, ← hj]
  exact or_congr_right or_left_comm

/-- The cardinality is taken over the rectangle on each side. -/
theorem count_singles (B : Board w n) (h : Tracks B.arr f) :
    (Finset.univ.filter (fun p => f p = p)).card = (Bridge.singles B).card := by
  refine Finset.card_bij (fun p _ => xy p) ?_ (fun _ _ _ _ hxy => xy_injective hxy) ?_
  · intro p hp
    have eq := (h.fixed p).mp (Finset.mem_filter.mp hp).2
    simpa [Bridge.singles, eq, Inside, and_assoc] using inside_xy p
  · rintro ⟨x,y⟩ hz
    simp only [Bridge.singles, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hz
    have hi : Inside w n x y := by unfold Inside; tauto
    refine ⟨cell hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.fixed _).mpr ?_⟩, xy_cell hi⟩
    rw [xy_cell]
    exact hz.2

/-! ## Reading the arrow board as a matching -/

variable (B : Board w n)

theorem valid_step (hi : Inside w n x y) :
    Inside w n (step x y (B.arr x y)).1 (step x y (B.arr x y)).2 ∧
    B.arr (step x y (B.arr x y)).1 (step x y (B.arr x y)).2 = opposite (B.arr x y) := by
  cases d : B.arr x y with
  | east =>
    obtain ⟨hb, ha⟩ := B.right x y hi d
    exact ⟨show Inside w n (x+1) y by unfold Inside at *; omega, ha⟩
  | north =>
    obtain ⟨hb, ha⟩ := B.up x y hi d
    exact ⟨show Inside w n x (y+1) by unfold Inside at *; omega, ha⟩
  | west =>
    obtain ⟨hb, ha⟩ := B.left x y hi d
    exact ⟨show Inside w n (x-1) y by unfold Inside at *; omega, ha⟩
  | south =>
    obtain ⟨hb, ha⟩ := B.down x y hi d
    exact ⟨show Inside w n x (y-1) by unfold Inside at *; omega, ha⟩
  | single => exact ⟨hi, d⟩

def mate (p : Cell n w) : Cell n w :=
  cell (valid_step B (inside_xy p)).1

theorem tracks_mate : Tracks B.arr (mate B) := by
  intro p
  exact xy_cell _

theorem mate_involutive (p : Cell n w) : mate B (mate B p) = p := by
  apply xy_injective
  rw [tracks_mate B, tracks_mate B p, (valid_step B (inside_xy p)).2]
  exact step_back (inside_xy p) _

theorem mate_adjacent (p : Cell n w) : mate B p = p ∨ Adjacent p (mate B p) := by
  have eq := tracks_mate B p
  cases d : B.arr (xy p).1 (xy p).2
  all_goals
    rw [d] at eq
    simp only [Prod.ext_iff, Adjacent, Fin.ext_iff, step, xy] at eq ⊢
    omega

theorem mate_isTiling (hm : (Bridge.singles B).card = m) : IsTiling m (mate B) := by
  refine ⟨mate_involutive B, mate_adjacent B, (count_singles B (tracks_mate B)).trans hm, ?_⟩
  intro i i' j j' hi hj
  apply ((tracks_mate B).block i i' j j' hi hj).mpr
  exact B.tatami _ _ (inside_xy (i,j)) (by omega) (by omega)

/-! ## Reading a matching as an arrow board -/

def direction (p q : Cell n w) : Arrow :=
  if p.2 < q.2 then east else if p.2 > q.2 then west else
  if p.1 < q.1 then north else if p.1 > q.1 then south else single

theorem step_direction {p q : Cell n w} (h : q = p ∨ Adjacent p q) :
    xy q = step (xy p).1 (xy p).2 (direction p q) := by
  simp only [Adjacent, Prod.ext_iff, Fin.ext_iff] at h
  unfold direction
  split_ifs <;> simp [xy, step] <;> omega

def arrows (f : Cell n w → Cell n w) (x y : ℕ) : Arrow :=
  if hi : 1 ≤ x ∧ x ≤ w ∧ 1 ≤ y ∧ y ≤ n then direction (cell hi) (f (cell hi))
  else single

theorem tracks_arrows (hf : IsTiling m f) : Tracks (arrows f) f := by
  intro p
  unfold arrows
  rw [dite_eq_left (show 1 ≤ (xy p).1 ∧ (xy p).1 ≤ w ∧ 1 ≤ (xy p).2 ∧ (xy p).2 ≤ n
    from inside_xy p), cell_xy p]
  exact step_direction (hf.2.1 p)

theorem Tracks.reverse (ht : Tracks A f) (inv : ∀ p, f (f p) = p)
    (hi : Inside w n x y) {a : Arrow} (ha : A x y = a) :
    Inside w n (step x y a).1 (step x y a).2 ∧
      A (step x y a).1 (step x y a).2 = opposite a := by
  have eq := ht (cell hi)
  rw [xy_cell] at eq
  change xy (f (cell hi)) = step x y (A x y) at eq
  rw [ha] at eq
  have inside := inside_xy (f (cell hi))
  rw [eq] at inside
  refine ⟨inside, step_injective inside ?_⟩
  have back := ht (f (cell hi))
  rw [inv, xy_cell, eq] at back
  exact back.symm.trans (step_back hi a).symm

def placement (hf : IsTiling m f) : Placement w n where
  arr := arrows f
  right x y hi ha := by
    obtain ⟨hb, he⟩ := (tracks_arrows hf).reverse hf.1 hi ha
    exact ⟨hb.2.1, he⟩
  up x y hi ha := by
    obtain ⟨hb, he⟩ := (tracks_arrows hf).reverse hf.1 hi ha
    exact ⟨hb.2.2.2, he⟩
  left x y hi ha := by
    obtain ⟨hb, he⟩ := (tracks_arrows hf).reverse hf.1 hi ha
    have h : 1 ≤ x - 1 := hb.1
    exact ⟨by omega, he⟩
  down x y hi ha := by
    obtain ⟨hb, he⟩ := (tracks_arrows hf).reverse hf.1 hi ha
    have h : 1 ≤ y - 1 := hb.2.2.1
    exact ⟨by omega, he⟩

def board (hf : IsTiling m f) : Board w n where
  toPlacement := placement hf
  tatami x y hi hx hy := by
    let i : Fin n := ⟨y-1, by omega⟩
    let j : Fin w := ⟨x-1, by omega⟩
    let i' : Fin n := ⟨y,hy⟩
    let j' : Fin w := ⟨x,hx⟩
    have hi' : i.val+1 = i'.val := Nat.sub_add_cancel hi.2.2.1
    have hj' : j.val+1 = j'.val := Nat.sub_add_cancel hi.1
    have block := ((tracks_arrows hf).block i i' j j' hi' hj').mp (hf.2.2.2 i i' j j' hi' hj')
    rw [show j.val+2 = x+1 from congrArg (·+1) hj',
        show i.val+2 = y+1 from congrArg (·+1) hi', hi', hj'] at block
    exact block

lemma canonical_board (hf : IsTiling m f) : Canonical (board hf) := by
  intro x y h
  change arrows f x y = single
  unfold arrows
  exact dite_eq_right h

lemma board_singles (hf : IsTiling m f) : (Bridge.singles (board hf)).card = m :=
  (count_singles (board hf) (tracks_arrows hf)).symm.trans hf.2.2.1

/-! ## Mutual inverses and the actual count -/

/-- On normalized exterior values, agreement on the rectangle suffices. -/
theorem canonical_ext {D : Board w n} (hB : Canonical B) (hD : Canonical D)
    (h : ∀ x y, Inside w n x y → B.arr x y = D.arr x y) : B = D := by
  have arr_eq : B.arr = D.arr := by
    funext x y
    by_cases hi : Inside w n x y
    · exact h x y hi
    · exact (hB x y hi).trans (hD x y hi).symm
  rcases B with ⟨⟨aa, _, _, _, _⟩, _⟩
  rcases D with ⟨⟨bb, _, _, _, _⟩, _⟩
  change aa = bb at arr_eq
  subst bb
  rfl

theorem board_eq {D : Board w n} (hB : Canonical B) (hD : Canonical D)
    (a : Tracks B.arr f) (b : Tracks D.arr f) : B = D := by
  apply canonical_ext B hB hD
  intro x y hi
  have eq := (a (cell hi)).symm.trans (b (cell hi))
  rw [xy_cell] at eq
  exact step_injective hi eq

theorem mate_board (hf : IsTiling m f) : mate (board hf) = f := by
  funext p
  exact xy_injective ((tracks_mate (board hf) p).trans (tracks_arrows hf p).symm)

theorem board_mate (hB : Canonical B) (hm : (Bridge.singles B).card = m) :
    board (mate_isTiling B hm) = B :=
  (board_eq B hB (canonical_board (mate_isTiling B hm)) (tracks_mate B)
    (tracks_arrows (mate_isTiling B hm))).symm

/-- No positivity or parity is needed, including for empty rectangles. -/
def equiv (w n m : ℕ) : Matchings w n m ≃ Boards w n m where
  toFun a := ⟨board a.2, canonical_board a.2, board_singles a.2⟩
  invFun b := ⟨mate b.1, mate_isTiling _ b.2.2⟩
  left_inv a := Subtype.ext (mate_board a.2)
  right_inv b := Subtype.ext (board_mate b.1 b.2.1 b.2.2)

instance (w n m : ℕ) : Fintype (Boards w n m) :=
  Fintype.ofEquiv _ (equiv w n m)

theorem count (w n m : ℕ) : T n w m = Fintype.card (Boards w n m) :=
  (Fintype.card_subtype (IsTiling (r := n) (c := w) m)).symm.trans
    (Fintype.card_congr (equiv w n m))

end Tatami.Matching
