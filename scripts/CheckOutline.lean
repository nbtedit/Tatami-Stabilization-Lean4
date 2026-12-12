import Tatami

/-! Inspect the statement of each result in reading order.
Run `lake env lean scripts/CheckOutline.lean` after `lake build`.
In the Lean editor, follow a name to its declaration.
The main theorem and axiom report are checked in Solution.lean. -/

-- Finite tilings
#check Tatami.Cell
#check Tatami.Adjacent
#check Tatami.IsTiling
#check Tatami.T
#check Tatami.Conjecture3

-- 1. Layers and normalization
#check Tatami.Matching.Canonical
#check Tatami.Matching.mate_board
#check Tatami.Matching.board_mate
#check Tatami.Matching.equiv
#check Tatami.Matching.count
#check Tatami.Diagonal.local_iff
#check Tatami.Diagonal.ordered
#check Tatami.Diagonal.shape
#check Tatami.Diagonal.unique_single
#check Tatami.Diagonal.uniform
#check Tatami.Diagonal.Horizontal
#check Tatami.Diagonal.Vertical
#check Tatami.Diagonal.Turn
#check Tatami.Diagonal.pivot
#check Tatami.Diagonal.turn_exists
#check Tatami.Phase.mixed_turn
#check Tatami.Layers.balance
#check Tatami.Layers.middle
#check Tatami.Layers.early
#check Tatami.Layers.late
#check Tatami.Core.bounds
#check Tatami.Core.extend
#check Tatami.Normalize.reorient
#check Tatami.Normalize.count_eq
#check Tatami.Normalize.mono_eq
#check Tatami.Normalize.card_eq
#check Tatami.Normalize.flip_iff
#check Tatami.Normalize.phase_restore
#check Tatami.Core.extend_schedule
#check Tatami.Phase.Schedule.turn

-- 2. The zigzag partition
#check Tatami.Diagonal.Active
#check Tatami.Diagonal.horiz_vert
#check Tatami.Diagonal.vert_horiz
#check Tatami.Diagonal.TrackBit
#check Tatami.Diagonal.bit_step
#check Tatami.Diagonal.conserved
#check Tatami.Separation.birth
#check Tatami.Separation.death
#check Tatami.Bridge.first
#check Tatami.Bridge.last
#check Tatami.Bridge.whole

-- 3. Matching across a turn
#check Tatami.Diagonal.before_turn
#check Tatami.Diagonal.after_turn

-- 4. Compatibility and separation
#check Tatami.Diagonal.overlap
#check Tatami.Phase.Schedule.together
#check Tatami.Separation.Interior
#check Tatami.Separation.Conserves
#check Tatami.Separation.overlap_limits
#check Tatami.Separation.separated
#check Tatami.Separation.boundary_budget

-- 5. The one-turn theorem
#check Tatami.Bridge.no_turn
#check Tatami.Separation.three_require_double_width
#check Tatami.Separation.charged
#check Tatami.Separation.charged_lower
#check Tatami.Bridge.two_turns
#check Tatami.Phase.firstJump
#check Tatami.Phase.single_phase
#check Tatami.Core.Shows
#check Tatami.Core.exists_shows
#check Tatami.Core.busy
#check Tatami.Core.locked
#check Tatami.Core.read_back
#check Tatami.Core.shows_unique

-- 6.1  Extracting the corner data
#check Tatami.Tracks.Normal
#check Tatami.Tracks.Selected
#check Tatami.Tracks.Free
#check Tatami.Tracks.Normal.actualBit
#check Tatami.Tracks.Normal.middle
#check Tatami.Tracks.Normal.miss
#check Tatami.Tracks.Normal.center
#check Tatami.Tracks.record
#check Tatami.Tracks.front
#check Tatami.Tracks.rear
#check Tatami.Tracks.right
#check Tatami.Tracks.left
#check Tatami.Tracks.Normal.tag_mem
#check Tatami.Tracks.Normal.tag_inj
#check Tatami.Tracks.Normal.tag_surj
#check Tatami.Tracks.card_charges
#check Tatami.Tracks.Normal.count
#check Tatami.Encoding.Key
#check Tatami.Encoding.hasKey
#check Tatami.Encoding.Key.unique

-- 6.2  Reconstructing the tiling
#check Tatami.Stable.pair_bound
#check Tatami.Stable.fit
#check Tatami.Encoding.Key.interior
#check Tatami.Encoding.Key.middle
#check Tatami.Encoding.Key.size
#check Tatami.Tracks.unique
#check Tatami.Tracks.turnPos
#check Tatami.Tracks.turnNeg
#check Tatami.Tracks.disjoint_signs
#check Tatami.Tracks.targets
#check Tatami.Tracks.covered
#check Tatami.Tracks.build
#check Tatami.Tracks.realize
#check Tatami.Strips.quiet_mark
#check Tatami.Strips.early_iff
#check Tatami.Strips.late_iff
#check Tatami.Strips.flip_iff_of_large
#check Tatami.Strips.choices
#check Tatami.Encoding.partition
#check Tatami.Encoding.Key.labels
#check Tatami.Encoding.Key.labels_injective
#check Tatami.Encoding.Key.labels_surjective
#check Tatami.Encoding.equivalence

-- 6.3  Comparing admissible heights
#check Tatami.Stable.finite_range
#check Tatami.Assembly.code_card
#check Tatami.Encoding.count
#check Tatami.Stable.same_parity
#check Tatami.Stable.reflect
#check Tatami.Stable.odd_step
#check Tatami.Stable.independent
#check Tatami.Assembly.stable_between
#check Tatami.reference_parity
#check Tatami.stabilizes
#check Tatami.conjecture3
