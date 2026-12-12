module
public import Challenge
public import Tatami

/-! # Verification entry point for Conjecture 3

Challenge.lean defines the finite counting problem. Tatami/Final.lean
proves the statement using the equivalence in Tatami/Bijection.lean.
Run `lake env lean Solution.lean` to inspect the target and axiom reports.
-/

#print Tatami.Conjecture3
#check Tatami.conjecture3
#check Tatami.stabilizes
#check Tatami.Encoding.count

-- Restate the quantifiers independently at the verification boundary.
example : ∀ d m : ℕ, 1 ≤ m → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    (n * (n+d)) % 2 = m % 2 → Tatami.T n (n+d) m = Tatami.T N (N+d) m :=
  Tatami.conjecture3

#print axioms Tatami.Diagonal.local_iff
#print axioms Tatami.Diagonal.shape
#print axioms Tatami.Diagonal.unique_single
#print axioms Tatami.Diagonal.uniform
#print axioms Tatami.Diagonal.pivot
#print axioms Tatami.Diagonal.conserved
#print axioms Tatami.Diagonal.overlap
#print axioms Tatami.Diagonal.turn_exists
#print axioms Tatami.Diagonal.after_turn
#print axioms Tatami.Separation.separated
#print axioms Tatami.Separation.boundary_budget
#print axioms Tatami.Separation.three_require_double_width
#print axioms Tatami.Separation.charged_lower
#print axioms Tatami.Separation.exclude_two
#print axioms Tatami.Separation.two_cost
#print axioms Tatami.Separation.zero_cost
#print axioms Tatami.Separation.extremal_parameters
#print axioms Tatami.Bridge.no_turn
#print axioms Tatami.Bridge.two_turns
#print axioms Tatami.Stable.pair_parity
#print axioms Tatami.Stable.finite_range
#print axioms Tatami.Stable.fit
#print axioms Tatami.Stable.independent
#print axioms Tatami.Matching.equiv
#print axioms Tatami.Layers.middle
#print axioms Tatami.Normalize.phase_restore
#print axioms Tatami.Phase.single_phase
#print axioms Tatami.Core.exists_shows
#print axioms Tatami.Core.shows_unique
#print axioms Tatami.Tracks.Normal.middle
#print axioms Tatami.Tracks.unique
#print axioms Tatami.Tracks.realize
#print axioms Tatami.Tracks.Normal.count
#print axioms Tatami.Strips.flip_iff_of_large
#print axioms Tatami.Strips.choices
#print axioms Tatami.Encoding.Key.labels_injective
#print axioms Tatami.Encoding.Key.labels_surjective
#print axioms Tatami.Encoding.equivalence
#print axioms Tatami.Encoding.count
#print axioms Tatami.stabilizes
#print axioms Tatami.conjecture3
