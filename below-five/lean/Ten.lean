import Ten.WalkMain
import Ten.MarkerGrowth
import Ten.Selection
import Ten.Cyclic
import Ten.ThirtyTwo
import Ten.ThreeCount
import Ten.Centres
import Ten.Fejer
import Ten.TreeWeights
import Ten.Shifts
import Ten.ListVariance
import Ten.Volume
import Ten.Multiscale
import Ten.RowTransfer
import Ten.RowSmoothing
import Ten.Reference
import Ten.Epoch
import Ten.TraceBlocks
import Ten.KernelRoute
import Ten.Diagonal
import Ten.Exposed
import Ten.Independent
import Ten.TraceGrowth
import Ten.Cosets
import Ten.TupleTwist
import Ten.PowerStep
import Ten.Ordinary
import Ten.OrdinaryChain
import Ten.FastChain
import Ten.MaskRadius
import Ten.MaskLaw
import Ten.TestedChain

#print axioms Ten.Walk.family
#print axioms Ten.Walk.packing
#print axioms Ten.Markers.read_product
#print axioms Ten.Markers.amplify
#print axioms Ten.Selection.shifted
#print axioms Ten.Cyclic.fixed_count
#print axioms Ten.Three.thirty_two
#print axioms Ten.Three.mark_count
#print axioms Ten.Centres.scalar
#print axioms Ten.Centres.start
#print axioms Ten.Centres.balance
#print axioms Ten.Centres.insert
#print axioms Ten.Routing.iterated
#print axioms Ten.Routing.fejer_iterated
#print axioms Ten.TreeWeights.path_error
#print axioms Ten.TreeWeights.path_radius
#print axioms Ten.TreeWeights.join_runs
#print axioms Ten.TreeWeights.prefix_bound
#print axioms Ten.Squares.many_differences
#print axioms Ten.Squares.image_bound
#print axioms Ten.Squares.cap
#print axioms Ten.Squares.exceptional
#print axioms Ten.ListVariance.size
#print axioms Ten.ListVariance.selected
#print axioms Ten.ListVariance.unrestricted_scalar
#print axioms Ten.ListVariance.combined
#print axioms Ten.ListVariance.iterate
#print axioms Ten.Volume.binary
#print axioms Ten.Volume.fewer
#print axioms Ten.Volume.short_lifts
#print axioms Ten.Volume.abelian_size
#print axioms Ten.Volume.layer
#print axioms Ten.Volume.derived_index
#print axioms Ten.Volume.plateau
#print axioms Ten.Volume.trivial_solvable_image
#print axioms Ten.Multiscale.fixed_letters
#print axioms Ten.RowTransfer.squares
#print axioms Ten.RowTransfer.repeated
#print axioms Ten.RowTransfer.tensor
#print axioms Ten.RowSmoothing.minus
#print axioms Ten.RowSmoothing.project
#print axioms Ten.RowSmoothing.frobenius
#print axioms Ten.RowSmoothing.move_dist
#print axioms Ten.RowSmoothing.smooth
#print axioms Ten.RowSmoothing.high
#print axioms Ten.Reference.expansion
#print axioms Ten.Reference.cross
#print axioms Ten.Reference.radius
#print axioms Ten.Epoch.remainder
#print axioms Ten.Epoch.product
#print axioms Ten.TraceBlocks.smallest
#print axioms Ten.TraceBlocks.collect
#print axioms Ten.TraceBlocks.next_power
#print axioms Ten.KernelRoute.disjoint_route
#print axioms Ten.KernelRoute.via_buffer
#print axioms Ten.KernelRoute.fix_output
#print axioms Ten.Diagonal.reset
#print axioms Ten.Diagonal.walk_markov
#print axioms Ten.Diagonal.shared
#print axioms Ten.Escape.one_block
#print axioms Ten.Escape.blocks
#print axioms Ten.Escape.invariant
#print axioms Ten.Escape.signs
#print axioms Ten.Escape.two_choices
#print axioms Ten.Escape.exposed
#print axioms Ten.Diagonal.independent
#print axioms Ten.Involution.Cube.elementary
#print axioms Ten.Involution.grow_card
#print axioms Ten.Involution.Cube.enlarge
#print axioms Ten.Involution.stages
#print axioms Ten.Involution.fibre
#print axioms Ten.Involution.trace
#print axioms Ten.Involution.estimate
#print axioms Ten.Involution.extend
#print axioms Ten.Involution.clique_mass
#print axioms Ten.Involution.sandwiched
#print axioms Ten.Twist.Chains.closed
#print axioms Ten.Twist.Chains.disjoint_commute
#print axioms Ten.Twist.average
#print axioms Ten.Twist.gram
#print axioms Ten.Twist.rows
#print axioms Ten.Twist.Chains.trace_bound
#print axioms Ten.Twist.cycle_mean
#print axioms Ten.Twist.type_bound
#print axioms Ten.Twist.on_subset
#print axioms Ten.Twist.Chains.row_cycles
#print axioms Ten.Twist.Cut.paths
#print axioms Ten.Twist.Cut.cut_bound
#print axioms Ten.Twist.Chains.estimate
#print axioms Ten.Twist.induction_bound
#print axioms Ten.Twist.averaged
#print axioms Ten.Twist.drop_slots
#print axioms Ten.Twist.interpolate
#print axioms Ten.Twist.deleted
#print axioms Ten.Twist.monotone
#print axioms Ten.Twist.tuples
#print axioms Ten.Twist.Spherical.mass_factors
#print axioms Ten.Twist.Spherical.at_slot
#print axioms Ten.Twist.Spherical.degree_factors
#print axioms Ten.Twist.least
#print axioms Ten.Twist.ScalarAverages.spherical
#print axioms Ten.Twist.ScalarAverages.lower
#print axioms Ten.Twist.one_block
#print axioms Ten.Twist.power_cost
#print axioms Ten.Twist.split_trace
#print axioms Ten.Twist.Positive.scalar
#print axioms Ten.Twist.Positive.sign
#print axioms Ten.Twist.Positive.expand
#print axioms Ten.Twist.advance
#print axioms Ten.Twist.matrix_advance
#print axioms Ten.Twist.test_piece
#print axioms Ten.Twist.from_pieces
#print axioms Ten.Twist.step
#print axioms Ten.Twist.word_power
#print axioms Ten.Twist.power_step
#print axioms Ten.Harmonic.Pure.zero_test
#print axioms Ten.Harmonic.symm_pure
#print axioms Ten.Harmonic.zero_of_flat
#print axioms Ten.Harmonic.fill
#print axioms Ten.Harmonic.independent_rows
#print axioms Ten.Harmonic.vanish
#print axioms Ten.Harmonic.span_rows
#print axioms Ten.Harmonic.decomp
#print axioms Ten.Harmonic.trace_over
#print axioms Ten.Harmonic.op_matrix
#print axioms Ten.Harmonic.change_mass
#print axioms Ten.Harmonic.harmonic_trace
#print axioms Ten.Harmonic.restrict_sums
#print axioms Ten.Harmonic.degree_sums
#print axioms Ten.Harmonic.trace_weights
#print axioms Ten.Harmonic.factor_bound
#print axioms Ten.Harmonic.low_sum
#print axioms Ten.Harmonic.shorten
#print axioms Ten.Harmonic.advance
#print axioms Ten.Harmonic.ordinary
#print axioms Ten.Climb.time_bound
#print axioms Ten.Twist.trace_time
#print axioms Ten.Twist.trace_length
#print axioms Ten.Climb.run_window
#print axioms Ten.Climb.ordinary_climb
#print axioms Ten.Reference.sharp_radius
#print axioms Ten.Reference.scale_val
#print axioms Ten.Reference.reference_word
#print axioms Ten.Climb.terminal_decay
#print axioms Ten.Climb.fast_climb
#print axioms Ten.Law.cap_left
#print axioms Ten.Law.cap_right
#print axioms Ten.Law.op_gram
#print axioms Ten.Law.gram_trace
#print axioms Ten.Law.half_cap
#print axioms Ten.Law.half_trace
#print axioms Ten.Law.half_test
#print axioms Ten.Law.tested_climb
#print axioms Ten.Climb.interval_decay
#print axioms Ten.Twist.word_sum
#print axioms Ten.Twist.trace_word
#print axioms Ten.Law.op_pos
#print axioms Ten.Law.half_op
#print axioms Ten.Law.inside_half
