module

public import Tatami.Tracks

/-!
# Constructing the normalized tiling

For a cell on diagonal p with difference q, its east and south edges
use track q, while its west and north edges use track q-1. On each
track a bit enables horizontal edges or vertical edges, never both.
We check all pairing and tatami constraints directly.
-/

@[expose] public section

namespace Tatami.Tracks

open Tatami.Diagonal Tatami.Diagonal.Arrow
open Tatami.Separation (birth death Interior)

variable {w n x y : ℕ} {u v r p t : ℤ} {b f : ℤ → Prop}

theorem value_fixed (lo : birth t ≤ u) (hi : u ≤ death n w t) :
    value n w u v r f t ↔ fixed v r t := by
  have notFree : ¬Free n w u r t := by unfold Free; omega
  simp [value, notFree]

/-- The four candidate arrows, including the bounds on their tips. -/
def E (w : ℕ) (u r : ℤ) (b : ℤ → Prop) (x y : ℕ) : Prop :=
  x < w ∧ Selected u r ((x:ℤ)+y-1) ((x:ℤ)-y) ∧ b ((x:ℤ)-y)

def N (n : ℕ) (u r : ℤ) (b : ℤ → Prop) (x y : ℕ) : Prop :=
  y < n ∧ Selected u r ((x:ℤ)+y-1) ((x:ℤ)-y-1) ∧ ¬b ((x:ℤ)-y-1)

def W (u r : ℤ) (b : ℤ → Prop) (x y : ℕ) : Prop :=
  1 < x ∧ Selected u r ((x:ℤ)+y-2) ((x:ℤ)-y-1) ∧ b ((x:ℤ)-y-1)

def S (u r : ℤ) (b : ℤ → Prop) (x y : ℕ) : Prop :=
  1 < y ∧ Selected u r ((x:ℤ)+y-2) ((x:ℤ)-y) ∧ ¬b ((x:ℤ)-y)

def Prescribed (n w : ℕ) (u v r : ℤ) (b : ℤ → Prop) : Prop :=
  ∀ t, birth t ≤ u → u ≤ death n w t → (b t ↔ fixed v r t)

theorem turnPos (h : Prescribed n w u v r b) (hi : Interior n w u v)
    (hc : Inside w n x y) (hp : (x:ℤ)+y = u+1) :
    E w u r b x y ∨ S u r b x y ↔ (x:ℤ)-y < v := by
  unfold E S
  have hf := h ((x:ℤ)-y) (by unfold birth; unfold Inside at hc; omega)
    (by unfold death; unfold Inside at hc; omega)
  rw [hf]
  unfold fixed Selected phase
  unfold Interior at hi
  split_ifs <;> omega

theorem turnNeg (h : Prescribed n w u v r b) (hi : Interior n w u v)
    (hc : Inside w n x y) (hp : (x:ℤ)+y = u+1) :
    W u r b x y ∨ N n u r b x y ↔ v < (x:ℤ)-y := by
  unfold W N
  have hf := h ((x:ℤ)-y-1) (by unfold birth; unfold Inside at hc; omega)
    (by unfold death; unfold Inside at hc; omega)
  rw [hf]
  unfold fixed Selected phase
  unfold Interior at hi
  split_ifs <;> omega

theorem disjoint_signs (h : Prescribed n w u v r b) (hi : Interior n w u v)
    (hc : Inside w n x y) (hp : E w u r b x y ∨ S u r b x y)
    (hn : W u r b x y ∨ N n u r b x y) : False := by
  by_cases eq : (x:ℤ)+y = u+1
  · have := (turnPos h hi hc eq).mp hp
    have := (turnNeg h hi hc eq).mp hn
    omega
  · unfold E S at hp
    unfold W N at hn
    unfold Selected phase at hp hn
    split_ifs at hp hn <;> omega

lemma targets (h : Prescribed n w u v r b) (hi : Interior n w u v)
    (hc : Inside w n x y) : ∃ a : Arrow,
    (a = east ↔ E w u r b x y) ∧ (a = north ↔ N n u r b x y) ∧
    (a = west ↔ W u r b x y) ∧ (a = south ↔ S u r b x y) := by
  have contra := disjoint_signs h hi hc
  by_cases e : E w u r b x y
  · have n' : ¬N n u r b x y := fun k => contra (.inl e) (.inr k)
    have w' : ¬W u r b x y := fun k => contra (.inl e) (.inl k)
    have s' : ¬S u r b x y := fun k => k.2.2 e.2.2
    exact ⟨east, by simp [e,n',w',s']⟩
  by_cases n' : N n u r b x y
  · have w' : ¬W u r b x y := fun k => n'.2.2 k.2.2
    have s' : ¬S u r b x y := fun k => contra (.inr k) (.inr n')
    exact ⟨north, by simp [e,n',w',s']⟩
  by_cases w' : W u r b x y
  · have s' : ¬S u r b x y := fun k => contra (.inr k) (.inl w')
    exact ⟨west, by simp [e,n',w',s']⟩
  by_cases s' : S u r b x y
  · exact ⟨south, by simp [e,n',w',s']⟩
  · exact ⟨single, by simp [e,n',w',s']⟩

/-- The 2×2 at (x,y) contains at least one domino.
Away from a turn, two opposite bit values on the same track cover
the alternatives. Across the turn, the threshold at v decides. -/
theorem covered (h : Prescribed n w u v r b)
    (hc : Inside w n x y) (hx : x < w) (hy : y < n) :
    E w u r b x y ∨ N n u r b x y ∨ E w u r b x (y+1) ∨ N n u r b (x+1) y := by
  have ey : (x:ℤ) - (↑(y+1 : ℕ) : ℤ) = (x:ℤ)-y-1 := by omega
  have nx : (↑(x+1 : ℕ) : ℤ)-y-1 = (x:ℤ)-y := by omega
  unfold E N
  rw [ey,nx]
  by_cases hp : (x:ℤ)+y = u
  · have h₁ := h ((x:ℤ)-y) (by unfold birth; unfold Inside at hc; omega)
      (by unfold death; unfold Inside at hc; omega)
    have h₂ := h ((x:ℤ)-y-1) (by unfold birth; unfold Inside at hc; omega)
      (by unfold death; unfold Inside at hc; omega)
    rw [h₁,h₂]
    unfold fixed Selected phase
    simp only [hp, show (x:ℤ) + ↑(y+1:ℕ) - 1 = u by omega,
      show (↑(x+1:ℕ):ℤ) + y - 1 = u by omega]
    split_ifs <;> omega
  · have same : phase u r ((x:ℤ)+y-1) = phase u r ((x:ℤ)+y) := by
      unfold phase; split_ifs <;> omega
    unfold Selected
    rw [show (x:ℤ) + ↑(y+1:ℕ) - 1 = (x:ℤ)+y by omega,
      show (↑(x+1:ℕ):ℤ) + y - 1 = (x:ℤ)+y by omega, same]
    by_cases a : b ((x:ℤ)-y) <;> by_cases b' : b ((x:ℤ)-y-1) <;>
      simp only [a,b',not_true_eq_false,not_false_eq_true, and_false, and_true,
        false_or,or_false] <;> omega

/-- A diagram of the four candidate predicates is realized at all interior
coordinates, with the unique default single arrow off the board. -/
def Draws (arr : ℕ → ℕ → Arrow) (n w : ℕ) (u r : ℤ) (b : ℤ → Prop) : Prop :=
  ∀ x y, Inside w n x y →
    (arr x y = east ↔ E w u r b x y) ∧ (arr x y = north ↔ N n u r b x y) ∧
    (arr x y = west ↔ W u r b x y) ∧ (arr x y = south ↔ S u r b x y)

variable {a : ℕ → ℕ → Arrow}

theorem Draws.right (d : Draws a n w u r b)
    (hc : Inside w n x y) (he : a x y = east) : x < w ∧ a (x+1) y = west := by
  obtain ⟨hx,sel,bit⟩ := (d x y hc).1.mp he
  refine ⟨hx,(d (x+1) y (by unfold Inside at *; omega)).2.2.1.mpr ?_⟩
  unfold W
  rw [show (↑(x+1:ℕ):ℤ)+y-2 = (x:ℤ)+y-1 by omega,
      show (↑(x+1:ℕ):ℤ)-y-1 = (x:ℤ)-y by omega]
  exact ⟨by unfold Inside at *; omega, sel,bit⟩

theorem Draws.up (d : Draws a n w u r b)
    (hc : Inside w n x y) (he : a x y = north) : y < n ∧ a x (y+1) = south := by
  obtain ⟨hy,sel,bit⟩ := (d x y hc).2.1.mp he
  refine ⟨hy,(d x (y+1) (by unfold Inside at *; omega)).2.2.2.mpr ?_⟩
  unfold S
  rw [show (x:ℤ)+ ↑(y+1:ℕ)-2 = (x:ℤ)+y-1 by omega,
      show (x:ℤ)- ↑(y+1:ℕ) = (x:ℤ)-y-1 by omega]
  exact ⟨by unfold Inside at *; omega, sel,bit⟩

theorem Draws.left (d : Draws a n w u r b)
    (hc : Inside w n x y) (he : a x y = west) : 1 < x ∧ a (x-1) y = east := by
  obtain ⟨hx,sel,bit⟩ := (d x y hc).2.2.1.mp he
  refine ⟨hx,(d (x-1) y (by unfold Inside at *; omega)).1.mpr ?_⟩
  unfold E
  rw [show (↑(x-1:ℕ):ℤ)+y-1 = (x:ℤ)+y-2 by omega,
      show (↑(x-1:ℕ):ℤ)-y = (x:ℤ)-y-1 by omega]
  exact ⟨by unfold Inside at *; omega, sel,bit⟩

theorem Draws.down (d : Draws a n w u r b)
    (hc : Inside w n x y) (he : a x y = south) : 1 < y ∧ a x (y-1) = north := by
  obtain ⟨hy,sel,bit⟩ := (d x y hc).2.2.2.mp he
  refine ⟨hy,(d x (y-1) (by unfold Inside at *; omega)).2.1.mpr ?_⟩
  unfold N
  rw [show (x:ℤ)+ ↑(y-1:ℕ)-1 = (x:ℤ)+y-2 by omega,
      show (x:ℤ)- ↑(y-1:ℕ)-1 = (x:ℤ)-y by omega]
  exact ⟨by unfold Inside at *; omega, sel,bit⟩

theorem build (h : Prescribed n w u v r b) (hi : Interior n w u v) :
    ∃ B : Board w n, Draws B.arr n w u r b ∧
      (∀ x y, ¬Inside w n x y → B.arr x y = single) := by
  classical
  let a (x y : ℕ) := if hc : Inside w n x y then
      Classical.choose (targets h hi hc) else single
  have d : Draws a n w u r b := by
    intro x y hc
    simpa [a,hc] using Classical.choose_spec (targets h hi hc)
  let P : Placement w n := {
    arr := a
    right := fun _ _ => d.right
    up := fun _ _ => d.up
    left := fun _ _ => d.left
    down := fun _ _ => d.down
  }
  have tat : ∀ x y, Inside w n x y → x < w → y < n → Covered P x y := by
    intro x y hc hx hy
    unfold Covered
    dsimp only [P]
    rw [(d x y hc).1, (d x y hc).2.1, (d x (y+1) (by unfold Inside at *; omega)).1,
      (d (x+1) y (by unfold Inside at *; omega)).2.1]
    exact covered h hc hx hy
  refine ⟨⟨P,tat⟩, d, ?_⟩
  intro x y hc
  change a x y = single
  simp [a,hc]

variable {B : Board w n}

theorem Draws.normal (d : Draws B.arr n w u r b)
    (h : Prescribed n w u v r b) (hi : Interior n w u v) : Normal B u v r := by
  have sel (p : ℤ) : Active B p (phase u r p) := by
    unfold Active
    split
    · intro x y hc hs hn
      have e := ((d x y hc).2.1.mp hn).2.1
      rw [show (x:ℤ)+y-1 = p by omega] at e
      unfold Selected at e
      omega
    · intro x y hc hs he
      have e := ((d x y hc).1.mp he).2.1
      rw [show (x:ℤ)+y-1 = p by omega] at e
      unfold Selected at e
      omega
  refine ⟨?_,fun p hp => ?_,fun p hp => ?_⟩
  · intro x y hc hp
    obtain ⟨e,n',w',s⟩ := d x y hc
    unfold Pos Diagonal.Neg
    rw [e,n',w',s]
    exact ⟨turnPos h hi hc hp,turnNeg h hi hc hp⟩
  · simpa [phase,hp] using sel p
  · simpa [phase,not_lt_of_ge hp] using sel p

theorem Draws.read (d : Draws B.arr n w u r b) (sel : Selected u r p t)
    (lo : birth t ≤ p) (hi : p < death n w t) :
    TrackBit B p t ↔ b t := by
  let x := ((p+t+2)/2).toNat
  let y := ((p-t+1)/2).toNat
  unfold birth at lo
  unfold death at hi
  have hc : Inside w n x y := by unfold Inside x y; omega
  have hs : (x:ℤ)+y-1 = p := by unfold x y; omega
  unfold TrackBit
  by_cases odd : (p+t)%2 = 1
  · have hq : (x:ℤ)-y = t := by unfold x y; omega
    have hx : x < w := by unfold x; omega
    simp only [odd,ite_true]
    rw [(d x y hc).1, E, hs, hq]
    simp [hx,sel]
  · have hq : (x:ℤ)-y-1 = t := by unfold x y; omega
    have hy : y < n := by unfold y; omega
    simp only [odd,ite_false]
    rw [Ne, (d x y hc).2.1,N,hs,hq]
    simp [hy,sel]

/-- Arbitrary choices on the whole tracks produce a legal normalized
board; all other track values are forced by the turn and by uniqueness. -/
theorem realize {n w : ℕ} {u v : ℤ} (hi : Interior n w u v)
    (r : ℤ) (f : ℤ → Prop) : ∃ B : Board w n,
    Normal B u v r ∧ (∀ t, Free n w u r t → (bit B t ↔ f t)) ∧
      (∀ x y, ¬Inside w n x y → B.arr x y = single) := by
  have h : Prescribed n w u v r (value n w u v r f) := fun _ lo hi' => value_fixed lo hi'
  obtain ⟨B,d,k⟩ := build h hi
  refine ⟨B,d.normal h hi,?_,k⟩
  intro t free
  have sel : Selected u r (birth t) t := by
    unfold Selected phase
    unfold Free at free
    split <;> omega
  exact (d.read sel le_rfl free.1).trans (by simp [value,free])

end Tatami.Tracks

