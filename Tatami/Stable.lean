module

public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The four-corner sum of docs/Count.md. Its equality with the number
of actual tilings is proved in Tatami/Bijection.lean. -/
@[expose] public section

namespace Tatami.Stable
open Finset

def k (c j : ℤ) : ℤ := max (c-j) (j-1-c)
def M (c j : ℤ) : ℤ := (k c j + 1) / 2
def F (c j : ℤ) : ℤ := k c j / 2

def pair (f : ℤ → ℤ → ℤ) (d c j : ℤ) : ℤ := f c j + f (d-c) j
def center (n d a b : ℤ) : ℤ := (n+d-b+a) % 2
def cost (d a b h e : ℤ) : ℤ :=
  e + pair M d a ((h+e)%2) + pair M d b h
def flips (d a b h e : ℤ) : ℤ :=
  pair F d a ((h+e)%2) + pair F d b h
def term (n d m a b h : ℤ) : ℕ :=
  let e := center n d a b
  if cost d a b h e = m then 2 ^ (flips d a b h e).toNat else 0

def window (d m : ℤ) := Icc (-2*m-1) (d+2*m+1)
def total (n d m : ℤ) : ℕ :=
  ∑ a ∈ window d m, ∑ b ∈ window d m, (term n d m a b 0 + term n d m a b 1)

theorem pair_parity {d j : ℤ} (hd : 0 ≤ d) (he : d%2 = 0)
    (hj : j = 0 ∨ j = 1) (a : ℤ) : pair M d a j % 2 = (a+d/2)%2 := by
  unfold pair M k
  simp only [max_def]
  rcases hj with rfl|rfl <;> split_ifs <;> by_cases ha : a % 2 = 0 <;> omega

theorem bounds (c j : ℤ) (hj : j = 0 ∨ j = 1) :
    0 ≤ M c j ∧ c ≤ 2*M c j+1 ∧ -c ≤ 2*M c j+1 := by
  unfold M k
  omega

theorem finite_range {d m a b h e : ℤ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hh : h = 0 ∨ h = 1) (hc : cost d a b h e = m) :
    a ∈ window d m ∧ b ∈ window d m := by
  have hs : (h+e)%2 = 0 ∨ (h+e)%2 = 1 := by omega
  have p := bounds a _ hs
  have q := bounds (d-a) _ hs
  have r := bounds b _ hh
  have s := bounds (d-b) _ hh
  unfold cost pair at hc
  simp only [window, mem_Icc]
  omega

theorem pair_bound (d c j : ℤ) :
    2*c - d ≤ 2*pair M d c j + 1 ∧ d - 2*c ≤ 2*pair M d c j + 1 := by
  have corners (r : ℤ) : r-j ≤ 2*M r j ∧ j-1-r ≤ 2*M r j := by
    unfold M k
    omega
  have ha := corners c
  have hb := corners (d-c)
  unfold pair
  omega

/-- Twice the ordinary coordinates of a contributing centre lie in
the room with the margin required in equation (8) of docs/Count.md. -/
theorem fit {n d a b h m : ℤ} (hd : 0 ≤ d) (hn : m+d+2 ≤ n)
    (hc : cost d a b h (center n d a b) = m) :
    let e := center n d a b
    let X := n+d-b+a
    let Y := n+d-b-a
    2*d+2+e ≤ X ∧ X ≤ 2*n-2-e ∧ 2+e ≤ Y ∧ Y ≤ 2*n-2-e := by
  have hp := pair_bound d a ((h+center n d a b)%2)
  have hq := pair_bound d b h
  dsimp only
  unfold cost at hc
  unfold center at *
  omega

theorem reflect (n d m a b h : ℤ) (hd : d%2 = 1) :
    term (n+1) d m (d-a) b h = term n d m a b h := by
  have hx : center (n+1) d (d-a) b = center n d a b := by unfold center; omega
  have sym (f : ℤ → ℤ → ℤ) (s : ℤ) : pair f d (d-a) s = pair f d a s := by
    unfold pair
    rw [sub_sub_cancel, add_comm]
  simp only [term, hx, cost, flips, sym]
  rfl

theorem odd_step (n d m : ℤ) (hd : d%2 = 1) :
    total (n+1) d m = total n d m := by
  unfold total
  symm
  refine sum_bij (fun a _ => d-a) ?_ ?_ ?_ ?_
  · simp only [window, mem_Icc]
    intros
    omega
  · intros
    omega
  · intro a ha
    refine ⟨d-a, ?_, by omega⟩
    simp only [window, mem_Icc] at *
    omega
  · intro a _
    apply sum_congr rfl
    intro b _
    rw [reflect n d m a b 0 hd, reflect n d m a b 1 hd]

theorem same_parity {n r : ℤ} (d m : ℤ) (hn : n%2 = r%2) :
    total n d m = total r d m := by
  have hx (a b : ℤ) : center n d a b = center r d a b := by unfold center; omega
  simp only [total, term, hx]

theorem independent {n r d m : ℤ}
    (hn : (n*(n+d))%2 = m%2) (hr : (r*(r+d))%2 = m%2) :
    total n d m = total r d m := by
  by_cases h : n%2 = r%2
  · exact same_parity d m h
  have hd : d%2 = 1 := by
    rw [Int.mul_emod, Int.add_emod] at hn hr
    by_contra hh
    have hd0 : d%2 = 0 := by omega
    have alt (a : ℤ) : a%2 = 0 ∨ a%2 = 1 := by omega
    rcases alt n with h₁ | h₁ <;> rcases alt r with h₂ | h₂ <;>
      simp [h₁,h₂,hd0] at hn hr <;> omega
  exact (odd_step n d m hd).symm.trans (same_parity d m (by omega))

end Tatami.Stable
