import Reduction.ReadAdvance
import Reduction.ReadAmplify
import Reduction.ReadArrow
import Reduction.ReadArrowAverage
import Reduction.ReadArrowConditional
import Reduction.ReadArrowGram
import Reduction.ReadArrowMass
import Reduction.ReadArrowMoment
import Reduction.ReadArrowPair
import Reduction.ReadArrowPosterior
import Reduction.ReadArrowPrice
import Reduction.ReadArrowSigned
import Reduction.ReadArrowUniform
import Reduction.ReadArrows
import Reduction.ReadBessel
import Reduction.ReadBlock
import Reduction.ReadBridge
import Reduction.ReadBudget
import Reduction.ReadCentral
import Reduction.ReadCheap
import Reduction.ReadClosure
import Reduction.ReadCommon
import Reduction.ReadCommute
import Reduction.ReadCompare
import Reduction.ReadCompleteCopies
import Reduction.ReadCondition
import Reduction.ReadConjugates
import Reduction.ReadConjugator
import Reduction.ReadConvert
import Reduction.ReadCopies
import Reduction.ReadCut
import Reduction.ReadDamp
import Reduction.ReadDecode
import Reduction.ReadDensity
import Reduction.ReadDistance
import Reduction.ReadFactorial
import Reduction.ReadFibre
import Reduction.ReadForget
import Reduction.ReadFresh
import Reduction.ReadFullCommon
import Reduction.ReadFullPieces
import Reduction.ReadFullVolume
import Reduction.ReadGain
import Reduction.ReadGiant
import Reduction.ReadGrid
import Reduction.ReadGridRun
import Reduction.ReadImages
import Reduction.ReadInsertAssembly
import Reduction.ReadInsertBase
import Reduction.ReadInsertBudget
import Reduction.ReadInsertDecode
import Reduction.ReadInsertForecast
import Reduction.ReadInsertLower
import Reduction.ReadInsertMiss
import Reduction.ReadInsertOften
import Reduction.ReadInsertPairs
import Reduction.ReadInsertPrice
import Reduction.ReadInsertStep
import Reduction.ReadInsertTrue
import Reduction.ReadInsertUniform
import Reduction.ReadInsertUpgrade
import Reduction.ReadInsertWidth
import Reduction.ReadJoint
import Reduction.ReadKernelLaw
import Reduction.ReadLadder
import Reduction.ReadLengths
import Reduction.ReadLiftFirst
import Reduction.ReadLogRun
import Reduction.ReadMatrix
import Reduction.ReadMiddle
import Reduction.ReadMixedCheap
import Reduction.ReadMixedSmooth
import Reduction.ReadMixedTransport
import Reduction.ReadOrbitCount
import Reduction.ReadOrder
import Reduction.ReadPairOrbit
import Reduction.ReadPairs
import Reduction.ReadPath
import Reduction.ReadPathMoments
import Reduction.ReadPeak
import Reduction.ReadPieces
import Reduction.ReadPinned
import Reduction.ReadPlain
import Reduction.ReadPlainAdvance
import Reduction.ReadPlainAllLog
import Reduction.ReadPlainAmplify
import Reduction.ReadPlainAny
import Reduction.ReadPlainArena
import Reduction.ReadPlainCentral
import Reduction.ReadPlainClosure
import Reduction.ReadPlainCompare
import Reduction.ReadPlainCompleteCopies
import Reduction.ReadPlainCopies
import Reduction.ReadPlainDifference
import Reduction.ReadPlainDistance
import Reduction.ReadPlainGain
import Reduction.ReadPlainGridRun
import Reduction.ReadPlainHolder
import Reduction.ReadPlainInduction
import Reduction.ReadPlainJoint
import Reduction.ReadPlainLift
import Reduction.ReadPlainLogRun
import Reduction.ReadPlainLow
import Reduction.ReadPlainMatrix
import Reduction.ReadPlainOpening
import Reduction.ReadPlainOrder
import Reduction.ReadPlainPinBridge
import Reduction.ReadPlainPinned
import Reduction.ReadPlainPins
import Reduction.ReadPlainPool
import Reduction.ReadPlainQuery
import Reduction.ReadPlainRowTest
import Reduction.ReadPlainSeed
import Reduction.ReadPlainSigned
import Reduction.ReadPlainSlice
import Reduction.ReadPlainSquareRoot
import Reduction.ReadPlainStart
import Reduction.ReadPlainStep
import Reduction.ReadPlainSuborbit
import Reduction.ReadPlainSupport
import Reduction.ReadPlainTail
import Reduction.ReadPlainTensor
import Reduction.ReadPlainTranscript
import Reduction.ReadPlainTransfer
import Reduction.ReadPlainTrim
import Reduction.ReadPlainTurn
import Reduction.ReadPlainVariance
import Reduction.ReadPlainWitness
import Reduction.ReadPool
import Reduction.ReadPositive
import Reduction.ReadPower
import Reduction.ReadPrimeBlocks
import Reduction.ReadRandomPrice
import Reduction.ReadRatio
import Reduction.ReadRedraft
import Reduction.ReadReduced
import Reduction.ReadResidue
import Reduction.ReadRouting
import Reduction.ReadRow
import Reduction.ReadRowTest
import Reduction.ReadScore
import Reduction.ReadSlice
import Reduction.ReadSmall
import Reduction.ReadSmallFinish
import Reduction.ReadSmooth
import Reduction.ReadSparse
import Reduction.ReadSplit
import Reduction.ReadSplitPaths
import Reduction.ReadSquareRoot
import Reduction.ReadSuborbit
import Reduction.ReadSupport
import Reduction.ReadSurprise
import Reduction.ReadTop
import Reduction.ReadTransport
import Reduction.ReadTrim
import Reduction.ReadTriple
import Reduction.ReadTruncate
import Reduction.ReadTwoWords
import Reduction.ReadVariance
import Reduction.ReadVolumeExit
import Reduction.ReadVolumeGain
import Reduction.ReadVotes
import Reduction.ReadWitness
import Reduction.ReadWrong

open Babai.Alt
#check Reading.Redraft.short_words
#print Reading.Redraft.short_words
#print axioms Reading.Redraft.short_words
#print axioms Reading.Insert.short_words_redraft
#print axioms Reading.Plain.proposition2_1_sean
#print axioms Reading.MixedSmooth.nested_smoothing_all
#print axioms Reading.mixed_transport
#print axioms Reading.mixed_cheap_points
#print axioms Reading.Plain.AllLog.proposition_3_1
#print axioms Reading.Plain.Arbitrary.all_pins
#print axioms Reading.Plain.proposition5_1
#print axioms Reading.FullCommon.common_intersection
#print axioms Reading.fixed_volume
#print axioms Reading.Redraft.prop_7_1
#print axioms Reading.Redraft.volume_exit
#print axioms Reading.FullPieces.lemma8_8
#print axioms Reading.FullPieces.lemma8_8_windows
#print axioms Reading.FullPieces.prop8_1
#print axioms Reading.Insert.right_guess
#print axioms Reading.Insert.forecast
#print axioms Reading.Arrow.given_prefix
#print axioms Reading.Arrow.lemma10_1
#print axioms Reading.lemma10_4
#print axioms Reading.Insert.beta_lower
#print axioms Reading.Insert.prop11_3
#print axioms Reading.Insert.assertion_iv

#check Reading.Plain.proposition5_1
#check Reading.Plain.lift_orbit
#check Reading.Plain.difference_bound
#print axioms Reading.Plain.Transcript.adaptive_signed
#print axioms Reading.Plain.Transcript.adaptive_nonneg
#print axioms Reading.Plain.LogRun.proposition_3_2
#print axioms Reading.Plain.lift_orbit
#print axioms Reading.Plain.signed
#print axioms Reading.Plain.normalized_joint
#print axioms Reading.Plain.difference_bound

open Lean

private partial def visitReduction (env : Environment) (c : Name) :
    StateM NameSet Unit := do
  if (← get).contains c then return
  let some idx := env.getModuleIdxFor? c | return
  let m := env.header.moduleNames[idx.toNat]!
  if !((`Reduction).isPrefixOf m || (`Radius).isPrefixOf m) then return
  modify fun s => s.insert c
  let some info := env.checked.get.find? c | return
  let visit (e : Expr) := e.getUsedConstants.forM (visitReduction env)
  visit info.type
  match info with
  | .defnInfo v => visit v.value
  | .thmInfo v => visit v.value
  | .opaqueInfo v => visit v.value
  | .inductInfo v => v.ctors.forM (visitReduction env)
  | _ => pure ()


set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let path := ((visitReduction env ``Reading.Redraft.short_words).run {}).2
  let opening := ((visitReduction env ``Reading.Plain.proposition5_1).run {}).2
  let windows := ((visitReduction env ``Reading.FullPieces.lemma8_8_windows).run {}).2
  for c in [``Reading.FullPieces.consecutive_windows,
      ``Reading.FullPieces.success] do
    unless windows.contains c do throwError "Window proof misses {c}"
  for c in [``Reading.choosePieces, ``Reading.split_pieces, ``Reading.FullPieces.lemma8_8] do
    if windows.contains c then throwError "Window proof still uses {c}"
  logInfo "Verified Lemma 8.7 using consecutive windows. The main theorem requires this proof."
  let moment := ((visitReduction env ``Reading.Arrow.lemma10_1).run {}).2
  for c in [``Babai.Alt.Reading.Plain.proposition5_1,
      ``Babai.Alt.Reading.Plain.AllLog.first_transitive,
      ``Babai.Alt.Reading.Plain.AllLog.opening,
      ``Babai.Alt.Reading.Plain.AllLog.from_level,
      ``Babai.Alt.Reading.Plain.LogRun.transport_step,
      ``Babai.Alt.Reading.Plain.LogRun.iterate,
      ``Babai.Alt.Reading.Plain.LogRun.log_law,
      ``Babai.Alt.Reading.Plain.LogRun.next_transport,
      ``Babai.Alt.Reading.Plain.LogRun.cheap_at_level,
      ``Babai.Alt.Reading.Plain.distance_transport,
      ``Babai.Alt.Reading.Plain.firstCubicWitness,
      ``Babai.Alt.Reading.Plain.variance_small,
      ``Babai.Alt.Reading.Plain.ReadPool.four_column_pool,
      ``Babai.Alt.Reading.Plain.ReadPool.light_rows_exact,
      ``Babai.Alt.Reading.Plain.noConcentration_L1,
      ``Babai.Alt.Reading.Plain.Pruning.first_level,
      ``Babai.Alt.Reading.Plain.Amplify.exclude_log,
      ``Babai.Alt.Reading.Plain.pinned_collision,
      ``Babai.Alt.Reading.Plain.impossible_trim,
      ``Babai.Alt.Reading.Plain.Grid.run,
      ``Babai.Alt.Reading.Plain.Closure.component,
      ``Babai.Alt.Reading.Plain.Closure.expand,
      ``Babai.Alt.Reading.Plain.Closure.shrink,
      ``Babai.Alt.Reading.Plain.Matrix.wide_bounds,
      ``Babai.Alt.Reading.Plain.Matrix.narrow_bounds,
      ``Babai.Alt.Reading.Plain.Matrix.cell_relative,
      ``Babai.Alt.Reading.Plain.Matrix.cell_lower_99,
      ``Babai.Alt.Reading.Plain.Matrix.cell_pair,
      ``Babai.Alt.Reading.Plain.Matrix.cell_upper,
      ``Babai.Alt.Reading.Plain.Row.grid_impossible,
      ``Babai.Alt.Reading.Plain.Row.row_fourth,
      ``Babai.Alt.Reading.Plain.Row.product_second,
      ``Babai.Alt.Reading.Plain.Pair.compare_arena,
      ``Babai.Alt.Reading.Plain.Seed.single,
      ``Babai.Alt.Reading.Plain.first_phase,
      ``Babai.Alt.Reading.Plain.advance_additive,
      ``Babai.Alt.Reading.Plain.advance_proportional,
      ``Babai.Alt.Reading.Plain.advance_gain,
      ``Babai.Alt.Reading.Plain.order_from_level,
      ``Babai.Alt.Reading.Plain.finish_high_order,
      ``Babai.Alt.Reading.Plain.finish_high_order_exact,
      ``Babai.Alt.Reading.Plain.highOrderGainPowers,
      ``Babai.Alt.Reading.Plain.copyBounds,
      ``Babai.Alt.Reading.Plain.fixedCopyBounds,
      ``Babai.Alt.Reading.Plain.Copies.complete_ratio,
      ``Babai.Alt.Reading.Plain.Copies.complete_ratio_perms,
      ``Babai.Alt.Reading.Plain.involutionSquareRoot,
      ``Babai.Alt.Reading.Plain.involutionSuborbit,
      ``Babai.Alt.Reading.Plain.Suborbit.extract_suborbit,
      ``Babai.Alt.Reading.Plain.Suborbit.induced_lift,
      ``Babai.Alt.Reading.Plain.Suborbit.induced_cross,
      ``Babai.Alt.Reading.Plain.transitive_of_cross,
      ``Babai.Alt.Reading.Plain.orbit_capacity,
      ``Babai.Alt.Reading.Plain.lift_orbit,
      ``Babai.Alt.Reading.Plain.lift_mixed_order,
      ``Babai.Alt.Reading.Plain.lift_mixed_word,
      ``Babai.Alt.Reading.Plain.lift_budget,
      ``Babai.Alt.Reading.Plain.small_level,
      ``Babai.Alt.Reading.Plain.boot_small] do
    unless opening.contains c do throwError "Missing opening dependency {c}"
  for c in [``Babai.Alt.Reading.Plain.signed,
      ``Babai.Alt.Reading.Plain.regular,
      ``Babai.Alt.Reading.Plain.normalized_joint,
      ``Babai.Alt.Reading.Plain.common_joint_exact,
      ``Babai.Alt.Reading.Plain.positive_difference,
      ``Babai.Alt.Reading.Plain.difference_bound,
      ``Babai.Alt.Reading.Plain.low_entry,
      ``Babai.Alt.Reading.Plain.low_test,
      ``Babai.Alt.Reading.Plain.ordered_fraction,
      ``Babai.Alt.Reading.Plain.tail_test] do
    unless moment.contains c do throwError "Missing comparison dependency {c}"
  for c in [``Babai.simple_growth,
      ``Babai.Alt.Reading.convert_level,
      ``Babai.Alt.Reading.fixed_volume,
      ``Babai.Alt.Reading.gain_from_images,
      ``Babai.Alt.Reading.pair_orbit,
      ``Babai.Alt.Reading.volume_gain,
      ``Babai.Alt.Reading.orbit_count_endpoints,
      ``Babai.Alt.Reading.conditioned,
      ``Babai.Alt.Direct.symmetric_bound,
      ``Babai.Alt.Reading.pair_sum,
      ``Babai.Alt.Reading.power_from_layers,
      ``Babai.Alt.Reading.random_damp,
      ``Babai.Alt.Reading.success_gain,
      ``Babai.Alt.Reading.success_average,
      ``Babai.Alt.Reading.success_pointwise,
      ``Babai.Alt.Reading.Fibre.batch_reciprocal,
      ``Babai.Alt.Reading.positive_compare,
      ``Babai.Alt.Reading.positive_cutoff,
      ``Babai.Alt.Reading.block_expansion,
      ``Babai.Alt.Direct.gram_transfer,
      ``Babai.Alt.Direct.gramNorm_sq,
      ``Babai.Alt.Reading.double_data,
      ``Babai.Alt.Reading.giant_orbit,
      ``Babai.Alt.Reading.path_collision,
      ``Babai.Alt.Reading.power_volume,
      ``Babai.Alt.Reading.half_restrictions,
      ``Babai.Alt.Reading.path_moments,
      ``Babai.Alt.Reading.eventual_smoothing,
      ``Babai.Alt.Reading.chooseSparseFamily,
      ``Babai.Alt.Reading.short_lengths,
      ``Babai.Alt.Reading.small_support,
      ``Babai.Alt.Reading.Arrow.joint_count,
      ``Babai.Alt.Reading.Insert.insert_shift,
      ``Babai.Alt.Reading.Insert.likely_width,
      ``Babai.Alt.Reading.Arrow.quotient_fixed,
      ``Babai.Alt.Reading.Insert.miss_count,
      ``Babai.Alt.Reading.FullPieces.thin,
      ``Babai.Alt.Reading.Redraft.prop_7_1,
      ``Babai.Alt.Reading.Insert.short_words_redraft,
      ``Babai.Alt.Reading.Redraft.paths_exception,
      ``Babai.Alt.Reading.Arrow.signed,
      ``Babai.Alt.Reading.Insert.miss_bound,
      ``Babai.Alt.Reading.Insert.often,
      ``Babai.Alt.Reading.Insert.insert_pool,
      ``Babai.Alt.Reading.Insert.expected_pairs,
      ``Babai.Alt.Reading.Insert.alternating_of_step,
      ``Babai.Alt.Reading.Insert.prop11_3,
      ``Babai.Alt.Reading.Arrow.base_sharp,
      ``Babai.Alt.Reading.Insert.slip_inj,
      ``Babai.Alt.Reading.Insert.good_pin,
      ``Babai.Alt.Reading.Insert.passing_for_label,
      ``Babai.Alt.Reading.FullPieces.pick_eq,
      ``Babai.Alt.Reading.Arrow.trace_bound,
      ``Babai.Alt.Reading.Insert.exact_list_price,
      ``Babai.Alt.Reading.Insert.insert_budget,
      ``Babai.Alt.Reading.Insert.pair_reciprocal,
      ``Babai.Alt.Reading.FullPieces.lemma8_8,
      ``Babai.Alt.Reading.FullPieces.lemma8_8_windows,
      ``Babai.Alt.Reading.FullPieces.consecutive_windows,
      ``Babai.Alt.Reading.Insert.log_le_volume,
      ``Babai.Alt.Reading.Insert.candidates_insert,
      ``Babai.Alt.Reading.Insert.insert_uniform,
      ``Babai.Alt.Reading.Arrow.joint_mass_two,
      ``Babai.Alt.Reading.Arrow.gram_relabel,
      ``Babai.Alt.Reading.FullPieces.prop8_1,
      ``Babai.Alt.Reading.Arrow.lemma10_1,
      ``Babai.Alt.Reading.FullPieces.fifty,
      ``Babai.Alt.Reading.Arrow.two_draw_bound,
      ``Babai.Alt.Reading.Arrow.sum_prefix,
      ``Babai.Alt.Reading.Insert.raw_eq,
      ``Babai.Alt.Reading.Arrow.factorial_bound,
      ``Babai.Alt.Reading.Arrow.transfer_price,
      ``Babai.Alt.Reading.Insert.balanced,
      ``Babai.Alt.Reading.Insert.rule_width,
      ``Babai.Alt.Reading.Insert.checks_slip,
      ``Babai.Alt.Reading.Arrow.joint_mass,
      ``Babai.Alt.Reading.Insert.recovers,
      ``Babai.Alt.Reading.Insert.rule_hit,
      ``Babai.Alt.Reading.Arrow.gram_diag,
      ``Babai.Alt.Reading.Arrow.uniform,
      ``Babai.Alt.Reading.Arrow.pair,
      ``Babai.Alt.Reading.Redraft.bank_bounds,
      ``Babai.Alt.Reading.Insert.forecast,
      ``Babai.Alt.Reading.Insert.true_misses,
      ``Babai.Alt.Reading.Insert.choices_width,
      ``Babai.Alt.Reading.Arrow.gram_relabel_diag,
      ``Babai.Alt.Reading.Insert.often_of_three,
      ``Babai.Alt.Reading.Insert.good_iff,
      ``Babai.Alt.Reading.Insert.price,
      ``Babai.Alt.Reading.Insert.upgrade,
      ``Babai.Alt.Reading.Redraft.volume_exit,
      ``Babai.Alt.Reading.Insert.ready,
      ``Babai.Alt.Reading.Insert.falling_lower,
      ``Babai.Alt.Reading.Arrow.conditional,
      ``Babai.Alt.Reading.Arrow.pair_mass,
      ``Babai.Alt.Reading.Insert.short_words_of_step,
      ``Babai.Alt.Reading.Insert.miss_iff,
      ``Babai.Alt.Reading.Arrow.posterior_bound,
      ``Babai.Alt.Reading.Insert.lower_one,
      ``Babai.Alt.Reading.Insert.miss_three,
      ``Babai.Alt.Reading.Insert.correct,
      ``Babai.Alt.Reading.Insert.choices_iff,
      ``Babai.Alt.Reading.Arrow.uniform_apart,
      ``Babai.Alt.Reading.FullPieces.success,
      ``Babai.Alt.Reading.Arrow.gram_identity,
      ``Babai.Alt.Reading.Insert.random_layer,
      ``Babai.Alt.Reading.arrow_slots,
      ``Babai.Alt.Reading.Matrix.Lines.rows,
      ``Babai.Alt.Reading.Matrix.density_flip,
      ``Babai.Alt.Reading.arrows,
      ``Babai.Alt.Reading.Matrix.different_views,
      ``Babai.Alt.Reading.Grid.pin_cost,
      ``Babai.Alt.Reading.Matrix.density_arc,
      ``Babai.Alt.Reading.Matrix.arc_lines,
      ``Babai.Alt.Reading.Matrix.Lines.flip,
      ``Babai.Alt.Reading.arrow_price,
      ``Babai.Alt.Reading.arrow_factor,
      ``Babai.Alt.Reading.Matrix.Lines.pos,
      ``Babai.Alt.Reading.Matrix.Lines.slots,
      ``Babai.Alt.Reading.weighted_arrows,
      ``Babai.Alt.Reading.peak_exists_large,
      ``Babai.Alt.Reading.arrow_off_diagonal,
      ``Babai.Alt.Reading.arrow_pair_card,
      ``Babai.Alt.Reading.Matrix.Lines.cols,
      ``Babai.Alt.Reading.arrow_step,
      ``Babai.Alt.Reading.Plain.opening_from_growth,
      ``Babai.Alt.Reading.Plain.opening,
      ``Babai.Alt.Reading.Plain.alt_level,
      ``Babai.Alt.Reading.Plain.alt_transitive,
      ``Babai.Alt.Reading.Plain.alt_volume,
      ``Babai.Alt.Reading.Plain.proposition5_1,
      ``Babai.Alt.Reading.Plain.AllLog.first_transitive,
      ``Babai.Alt.Reading.Plain.AllLog.opening,
      ``Babai.Alt.Reading.Plain.AllLog.from_level,
      ``Babai.Alt.Reading.Plain.LogRun.transport_step,
      ``Babai.Alt.Reading.Plain.LogRun.iterate,
      ``Babai.Alt.Reading.Plain.LogRun.log_law,
      ``Babai.Alt.Reading.Plain.LogRun.next_transport,
      ``Babai.Alt.Reading.Plain.LogRun.cheap_at_level,
      ``Babai.Alt.Reading.Plain.distance_transport,
      ``Babai.Alt.Reading.Plain.firstCubicWitness,
      ``Babai.Alt.Reading.Plain.variance_small,
      ``Babai.Alt.Reading.Plain.ReadPool.four_column_pool,
      ``Babai.Alt.Reading.Plain.ReadPool.light_rows_exact,
      ``Babai.Alt.Reading.Plain.noConcentration_L1,
      ``Babai.Alt.Reading.Plain.Pruning.first_level,
      ``Babai.Alt.Reading.Plain.Amplify.exclude_log,
      ``Babai.Alt.Reading.Plain.pinned_collision,
      ``Babai.Alt.Reading.Plain.impossible_trim,
      ``Babai.Alt.Reading.Plain.Grid.run,
      ``Babai.Alt.Reading.Plain.Closure.component,
      ``Babai.Alt.Reading.Plain.Closure.expand,
      ``Babai.Alt.Reading.Plain.Closure.shrink,
      ``Babai.Alt.Reading.Plain.Matrix.wide_bounds,
      ``Babai.Alt.Reading.Plain.Matrix.narrow_bounds,
      ``Babai.Alt.Reading.Plain.Matrix.cell_relative,
      ``Babai.Alt.Reading.Plain.Matrix.cell_lower_99,
      ``Babai.Alt.Reading.Plain.Matrix.cell_pair,
      ``Babai.Alt.Reading.Plain.Matrix.cell_upper,
      ``Babai.Alt.Reading.Plain.Row.grid_impossible,
      ``Babai.Alt.Reading.Plain.Row.row_fourth,
      ``Babai.Alt.Reading.Plain.Row.product_second,
      ``Babai.Alt.Reading.Plain.Pair.compare_arena,
      ``Babai.Alt.Reading.Plain.Seed.single,
      ``Babai.Alt.Reading.Plain.first_phase,
      ``Babai.Alt.Reading.Plain.advance_additive,
      ``Babai.Alt.Reading.Plain.advance_proportional,
      ``Babai.Alt.Reading.Plain.advance_gain,
      ``Babai.Alt.Reading.Plain.order_from_level,
      ``Babai.Alt.Reading.Plain.finish_high_order,
      ``Babai.Alt.Reading.Plain.finish_high_order_exact,
      ``Babai.Alt.Reading.Plain.highOrderGainPowers,
      ``Babai.Alt.Reading.Plain.copyBounds,
      ``Babai.Alt.Reading.Plain.fixedCopyBounds,
      ``Babai.Alt.Reading.Plain.Copies.complete_ratio,
      ``Babai.Alt.Reading.Plain.Copies.complete_ratio_perms,
      ``Babai.Alt.Reading.Plain.involutionSquareRoot,
      ``Babai.Alt.Reading.Plain.involutionSuborbit,
      ``Babai.Alt.Reading.Plain.Suborbit.extract_suborbit,
      ``Babai.Alt.Reading.Plain.Suborbit.induced_lift,
      ``Babai.Alt.Reading.Plain.Suborbit.induced_cross,
      ``Babai.Alt.Reading.Plain.transitive_of_cross,
      ``Babai.Alt.Reading.Plain.orbit_capacity,
      ``Babai.Alt.Reading.Plain.lift_orbit,
      ``Babai.Alt.Reading.Plain.lift_mixed_order,
      ``Babai.Alt.Reading.Plain.lift_mixed_word,
      ``Babai.Alt.Reading.Plain.lift_budget,
      ``Babai.Alt.Reading.Plain.small_level,
      ``Babai.Alt.Reading.Plain.boot_small,
      ``Babai.Alt.Reading.Plain.signed,
      ``Babai.Alt.Reading.Plain.regular,
      ``Babai.Alt.Reading.Plain.normalized_joint,
      ``Babai.Alt.Reading.Plain.common_joint_exact,
      ``Babai.Alt.Reading.Plain.positive_difference,
      ``Babai.Alt.Reading.Plain.difference_bound,
      ``Babai.Alt.Reading.Plain.low_entry,
      ``Babai.Alt.Reading.Plain.low_test,
      ``Babai.Alt.Reading.Plain.ordered_fraction,
      ``Babai.Alt.Reading.Plain.tail_test,
      ``Babai.Alt.Reading.MixedSmooth.nested_smoothing_all,
      ``Babai.Alt.Reading.MixedSmooth.nested_square_all,
      ``Babai.Alt.Reading.MixedTransport.ordinary_square,
      ``Babai.Alt.Reading.mixed_transport,
      ``Babai.Alt.Reading.mixed_cheap_exact,
      ``Babai.Alt.Reading.mixed_cheap_law,
      ``Babai.Alt.Reading.small_finish,
      ``Babai.Alt.Reading.small_subgroup,
      ``Babai.Alt.Reading.initial_billion_mixed,
      ``Babai.Alt.Reading.lemma10_4] do
    unless path.contains c do throwError "Missing dependency {c}"
    logInfo m!"Required {c}"
  for c in [`Babai.Alt.Reading.choosePieces,
      `Babai.Alt.Reading.split_pieces,
      `Babai.Alt.Reading.both,
      `Babai.Alt.Direct.polynomial,
      `Babai.Alt.Opening.prop7_13,
      `Babai.Alt.Opening.from_ball,
      `Babai.Alt.Slot.Build.log_law,
      `Babai.Alt.Boot.all_degrees,
      `Babai.Alt.Boot.Simple.logarithmic_alternative,
      `Babai.Alt.fixed_volume,
      `Babai.Alt.volume_exit,
      `Babai.Alt.Blocks.from_middle,
      `Babai.Alt.Endgame.setup_lists,
      `Babai.Alt.Endgame.list_gain,
      `Babai.Alt.Reading.via_series,
      `Babai.Alt.Reading.gupta_step,
      `Babai.Alt.Decoder.Trained.often,
      `Babai.Alt.Decoder.make_forecast,
      `Babai.Alt.Overlap.list_forecast,
      `Babai.Alt.Overlap.fibre_choice,
      `Babai.Alt.Overlap.batch_damp,
      `Babai.Alt.Prefix.cutoff,
      `Babai.Alt.Prefix.kernel,
      `Babai.Alt.Agreement.doubling_gap,
      `Babai.Alt.Endgame.after_opening,
      `Babai.Alt.Endgame.prop15_1_volume,
      `Babai.Alt.Opening.polynomial_of_square,
      `Babai.Alt.fixed_of_volume,
      `Babai.Alt.promotes,
      `Babai.Alt.Reading.fixed_volume_fallback,
      `Babai.Alt.Blocks.double_data,
      `Babai.Alt.Blocks.routing,
      `Babai.Alt.Boot.cheap_law,
      `Babai.Alt.Boot.small,
      `Babai.Alt.Boot.volume_step,
      `Babai.Alt.Boot.extract,
      `Babai.Alt.Reading.extract_large,
      `Babai.Alt.Finish.increase,
      `Babai.Alt.small_support,
      `Babai.Alt.Reading.complete_volume,
      `Babai.Alt.Reading.complete_lists,
      `Babai.Alt.Reading.volume_exit,
      `Babai.Alt.Reading.setup_lists_gain,
      `Babai.Alt.Reading.many_starts,
      `Babai.Alt.Reading.full_step,
      `Babai.Alt.Reading.three_setup,
      `Babai.Alt.Reading.three_upgrade,
      `Babai.Alt.Reading.three_forecast,
      `Babai.Alt.Reading.make_three,
      `Babai.Alt.Reading.three_often,
      `Babai.Alt.Reading.three_pairs,
      `Babai.Alt.Reading.triple,
      `Babai.Alt.Reading.false_alarm,
      `Babai.Alt.Reading.random_layer,
      `Babai.Alt.Reading.posterior_bound,
      `Babai.Alt.Reading.lemma10_1,
      `Babai.Alt.Reading.random_average,
      `Babai.Alt.Reading.haar_gram_random,
      `Babai.Alt.Reading.kernel_reciprocal,
      `Babai.Alt.Reading.random_moment,
      `Babai.Alt.Reading.section_seven_gain,
      `Babai.Alt.Reading.twoWordsThin,
      `Babai.Alt.Reading.prop8_1,
      `Babai.Alt.Reading.short_words,
      `Babai.Alt.Reading.Assembly.finish,
      `Babai.Alt.Reading.verified,
      `Babai.Alt.Direct.pay,
      `Babai.Alt.Reading.opening_from_growth,
      `Babai.Alt.Reading.complete_fixed,
      `Babai.Alt.Reading.Induction.all_sizes,
      `Babai.Alt.Reading.Induction.first_turn,
      `Babai.Alt.Reading.Induction.second_turn,
      `Babai.Alt.Reading.Induction.orbit_lift,
      `Babai.Alt.Reading.LogRun.first_generated,
      `Babai.Alt.Reading.LogRun.first_cuts,
      `Babai.Alt.Reading.LogRun.next_transport,
      `Babai.Alt.Reading.Grid.run,
      `Babai.Alt.Reading.firstCubicWitness,
      `Babai.Alt.Reading.variance_small,
      `Babai.Alt.Reading.small_level,
      `Babai.Alt.Reading.involutionSuborbit,
      `Babai.Alt.Reading.advance_additive,
      `Babai.Alt.Reading.advance_proportional,
      `Babai.Alt.Reading.order_from_level,
      `Babai.Alt.Reading.highOrderGain,
      `Babai.Alt.Reading.Induced.smaller_large,
      `Babai.Alt.Reading.positive_difference,
      `Babai.Alt.Reading.positive_joint,
      `Babai.Alt.Reading.split_meets_positive,
      `Babai.Alt.Direct.low_test,
      `Babai.Alt.Direct.tail_test,
      `Babai.Alt.Reading.Smooth.nested_square,
      `Babai.Alt.Reading.Smooth.ordinary_square,
      `Babai.Alt.Reading.linear_volume_boot,
      `Babai.Alt.Reading.cheap_law,
      `Babai.Alt.Reading.boot_small,
      `Babai.Alt.Reading.small_subgroup_law,
      `Babai.Alt.Reading.linear_transport,
      `Babai.Alt.Reading.Row.grid_impossible,
      `Babai.Alt.Reading.impossible_trim,
      `Babai.Alt.Reading.noConcentration_L1,
      `Babai.Alt.Reading.Pruning.first_level,
      `Babai.Alt.Reading.Copies.complete_ratio,
      `Babai.Alt.Reading.Suborbit.extract_suborbit,
      `Babai.Alt.Reading.finish_high_order,
      `Babai.Alt.Reading.order_word,
      `Babai.Alt.Reading.first_phase,
      `Babai.Alt.Reading.Row.row_fourth,
      `Babai.Alt.Reading.cheap_law_exact,
      `Babai.Alt.Reading.Matrix.wide_bounds,
      `Babai.Alt.Reading.Matrix.cell_pair,
      `Babai.Alt.Reading.Matrix.cell_lower,
      `Babai.Alt.Reading.Matrix.cell_upper,
      `Babai.Alt.Reading.Matrix.narrow_bounds,
      `Babai.Alt.Reading.Induced.smaller_with_cuts,
      `Babai.Alt.Reading.Induced.even_restart,
      `Babai.Alt.Reading.even_cuts,
      `Babai.Alt.Reading.even_volume,
      `Babai.Alt.Reading.lift_alternating_orbit,
      `Babai.Alt.Reading.MixMark.opening,
      `Babai.Alt.Reading.MixMark.even_marking,
      `Babai.Alt.Reading.MixMark.even_generated,
      `Babai.Alt.Reading.MixMark.transfer,
      `Babai.Alt.Reading.Arbitrary.mixed,
      `Babai.Alt.Reading.Arbitrary.opening,
      `Babai.Alt.Incidence.signed,
      `Babai.Alt.Incidence.regular,
      `Babai.double_cover,
      `Babai.Law.shearer,
      `Babai.Alt.Direct.low_entry] do
    if path.contains c || opening.contains c || moment.contains c then
      throwError "Unexpected dependency {c}"
    logInfo m!"Excluded {c}"
  let mut modules : NameSet := {}
  for c in path.toList do
    if let some idx := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[idx.toNat]!
      modules := modules.insert m
  for m in modules.toList do
    if [`Reduction.ReadInduction, `Reduction.ReadInduced, `Reduction.ReadRestart,
        `Reduction.ReadMixedOpening, `Reduction.ReadMarkGenerated,
        `Reduction.ReadMarkTransfer, `Reduction.ReadArbitraryMixed,
        `Reduction.ReadLift, `Reduction.ReadOrbitOrder, `Reduction.ReadFinish].contains m then
      throwError "Old opening module reached {m}"
    if m.toString.startsWith "Reduction.Read" then logInfo m!"Reached {m}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless m.toString.startsWith "Reduction.Read" do continue
    seen := seen.insert m
    let some md := env.header.moduleData[i]? | continue
    for c in md.constNames do
      let some ci := env.checked.get.find? c | continue
      if let .thmInfo _ := ci then
        for ax in (← Lean.collectAxioms c) do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} for {c}"
        count := count + 1
  unless seen.toList.length == 164 do throwError "Unexpected reading module count"
  logInfo m!"Scanned {count} theorem declarations in {seen.toList.length} modules including private proofs."
