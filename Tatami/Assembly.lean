module

public import Mathlib.Data.Fintype.BigOperators
public import Tatami.Matching
public import Tatami.Stable

/-!
# Counting the corner data and assembling the stabilization argument

The finite strings count choices **after** the parameters are prescribed.
Tatami/Bijection.lean identifies these strings with actual tilings.
Tatami/Final.lean applies the resulting count to two rectangles.
-/

@[expose] public section

namespace Tatami.Assembly
open Stable Finset

/-- An admissible parameter triple together with all its binary choices.
The finite coordinate bounds follow from the cost and are not extra fields. -/
structure Code (n d m : ℕ) where
  a : ℤ
  b : ℤ
  h : ℤ
  hh : 0 ≤ h ∧ h ≤ 1
  pay : cost d a b h (center n d a b) = m
  bits : Fin (flips d a b h (center n d a b)).toNat → Bool

variable {n d m : ℕ}

theorem Code.mem (c : Code n d m) : c.a ∈ window d m ∧ c.b ∈ window d m :=
  finite_range (Int.natCast_nonneg d) (by unfold center; omega)
    (by have := c.hh; omega) c.pay

/-- At fixed a, b and h use the empty family if the budget is wrong. -/
abbrev Fibre (n d m a b h : ℤ) :=
  { _bits : Fin (flips d a b h (center n d a b)).toNat → Bool //
    cost d a b h (center n d a b) = m }

abbrev Bounded (n d m : ℕ) :=
  Σ a : ↥(window d m), Σ b : ↥(window d m), Σ h : ↥(Icc (0 : ℤ) 1),
    Fibre n d m a b h

/-- Imposing the finite window and then forgetting it are mutual inverses. -/
def boundedEquiv (n d m : ℕ) : Code n d m ≃ Bounded n d m where
  toFun c := ⟨⟨c.a, c.mem.1⟩, ⟨c.b, c.mem.2⟩, ⟨c.h, mem_Icc.mpr c.hh⟩, ⟨c.bits, c.pay⟩⟩
  invFun z := ⟨z.1, z.2.1, z.2.2.1, mem_Icc.mp z.2.2.1.2, z.2.2.2.2, z.2.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n d m : ℕ) : Fintype (Code n d m) :=
  Fintype.ofEquiv _ (boundedEquiv n d m).symm

theorem fibre_card (n d m a b h : ℤ) :
    Fintype.card (Fibre n d m a b h) = term n d m a b h := by
  unfold Fibre term
  rw [Fintype.card_subtype]
  by_cases he : cost d a b h (center n d a b) = m
  · simp [he]
  · simp [he]

/-- A cardinality calculation for the parameter type, valid at every size. -/
theorem code_card (n d m : ℕ) :
    Fintype.card (Code n d m) = total n d m := by
  rw [Fintype.card_congr (boundedEquiv n d m)]
  unfold Bounded total
  simp only [Fintype.card_sigma, fibre_card, sum_coe_sort]
  have two : Icc (0 : ℤ) 1 = {0, 1} := by
    ext i
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  simp only [two, sum_pair (show (0 : ℤ) ≠ 1 by decide)]
  let W := window d m
  let g (a b : ℤ) := term n d m a b 0 + term n d m a b 1
  rw [sum_coe_sort W (fun a => ∑ b : ↥W, g a b)]
  apply sum_congr rfl
  intro a _
  exact sum_coe_sort W (g a)

/-- The input needed from a geometric bijection at one size. -/
theorem count_of_equiv (e : Matching.Boards (n+d) n m ≃ Code n d m) :
    T n (n+d) m = total n d m :=
  (Matching.count (n+d) n m).trans ((Fintype.card_congr e).trans (code_card n d m))

theorem parity_cast (h : n * (n+d) % 2 = m % 2) :
    ((n : ℤ) * (n + (d : ℤ))) % 2 = (m : ℤ) % 2 := by
  have eq := congrArg (fun k : ℕ => (k : ℤ)) h
  simpa only [Int.natCast_emod, Int.natCast_mul, Int.natCast_add, show ((2:ℕ):ℤ) = 2 by rfl] using eq

/-- No relation between the parities of the two heights is required. -/
theorem stable_between {r : ℕ}
    (hn : n * (n+d) % 2 = m % 2) (hr : r * (r+d) % 2 = m % 2)
    (cn : T n (n+d) m = total n d m) (cr : T r (r+d) m = total r d m) :
    T n (n+d) m = T r (r+d) m :=
  cn.trans ((independent (parity_cast hn) (parity_cast hr)).trans cr.symm)

/-- Any eventual counting identity suffices. Choose an admissible reference
height beyond the cutoff whenever one exists. Without such a height the
implication in the original statement is vacuous. -/
theorem conjecture_of_count
    (cover : ∀ d m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      n * (n+d) % 2 = m % 2 → T n (n+d) m = total n d m) :
    Conjecture3 := by
  intro d m hm
  obtain ⟨N, hN⟩ := cover d m hm
  by_cases h : ∃ r : ℕ, N+1 ≤ r ∧ r * (r+d) % 2 = m % 2
  · obtain ⟨r, hr, hp⟩ := h
    refine ⟨r, by omega, ?_⟩
    intro n hn hpn
    exact stable_between hpn hp (hN n (by omega) hpn) (hN r (by omega) hp)
  · refine ⟨N+1, by omega, ?_⟩
    intro n hn hpn
    exact (h ⟨n, hn, hpn⟩).elim

theorem conjecture_of_equiv
    (cover : ∀ d m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      n * (n+d) % 2 = m % 2 → Nonempty (Matching.Boards (n+d) n m ≃ Code n d m)) :
    Conjecture3 := by
  apply conjecture_of_count
  intro d m hm
  obtain ⟨N, hN⟩ := cover d m hm
  refine ⟨N, ?_⟩
  intro n hn hp
  obtain ⟨e⟩ := hN n hn hp
  exact count_of_equiv e

end Tatami.Assembly
