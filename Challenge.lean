module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Stabilization of rectangular tatami tilings

Erickson, Ruskey, Woodcock and Schurch (2011), §4.1, Conjecture 3.
The statement uses only the cells of the rectangle. The equivalence
with the arrow model is proved separately in Tatami/Matching.lean.
-/

@[expose] public section

namespace Tatami

/-- A cell is specified by its row and column, both starting at zero. -/
abbrev Cell (r c : ℕ) := Fin r × Fin c

variable {r c : ℕ}

/-- Cells sharing a side. Successor tests use natural numbers to avoid wraparound. -/
def Adjacent (x y : Cell r c) : Prop :=
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
  (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val))

/-- Each cell points to its partner in a domino, or to itself for a monomer.
Every 2 × 2 block must contain a domino, so no four tiles meet at a point. -/
def IsTiling (m : ℕ) (mate : Cell r c → Cell r c) : Prop :=
  (∀ x, mate (mate x) = x) ∧
  (∀ x, mate x = x ∨ Adjacent x (mate x)) ∧
  (Finset.univ.filter (fun x => mate x = x)).card = m ∧
  (∀ i i' : Fin r, ∀ j j' : Fin c, i.val + 1 = i'.val → j.val + 1 = j'.val →
    mate (i, j) = (i, j') ∨ mate (i', j) = (i', j') ∨
    mate (i, j) = (i', j) ∨ mate (i, j') = (i', j'))

set_option synthInstance.maxSize 1024 in
instance (m : ℕ) : DecidablePred (IsTiling (r := r) (c := c) m) := by
  intro mate
  unfold IsTiling Adjacent
  infer_instance

/-- Number of tilings with exactly `m` monomers. Positions are distinguished. -/
def T (r c m : ℕ) : ℕ :=
  (Finset.univ.filter (IsTiling (r := r) (c := c) m)).card

-- Sanity checks for a monomer, parity, four distinct domino positions,
-- and the forbidden four-monomer junction.
example : T 1 1 1 = 1 := by decide
example : T 1 2 1 = 0 := by decide
example : T 2 2 2 = 4 := by decide
example : T 2 2 4 = 0 := by decide

/-- The numbered conjecture asks only for existence of a threshold. -/
def Conjecture3 : Prop :=
  ∀ d m : ℕ, 1 ≤ m →
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → (n * (n + d)) % 2 = m % 2 →
        T n (n + d) m = T N (N + d) m

end Tatami
