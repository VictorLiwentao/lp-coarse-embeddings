module

import LpCoarse

/-! Kernel dependency report for the declarations in this project. -/

-- LpCoarse/Arrays.lean
#print axioms LpCoarse.tensor
#print axioms LpCoarse.prod_penalty
#print axioms LpCoarse.independent
#print axioms LpCoarse.weight_independent
#print axioms LpCoarse.tensor_weight
#print axioms LpCoarse.Position
#print axioms LpCoarse.Permutations
#print axioms LpCoarse.noise
#print axioms LpCoarse.negateRow
#print axioms LpCoarse.χ_negateRow
#print axioms LpCoarse.row_bound
#print axioms LpCoarse.damping
#print axioms LpCoarse.fixedSizeWalsh

-- LpCoarse/Blocks.lean
#print axioms LpCoarse.projected
#print axioms LpCoarse.projected_mono
#print axioms LpCoarse.projected_split
#print axioms LpCoarse.projected_le
#print axioms LpCoarse.projected_tendsto
#print axioms LpCoarse.four_points
#print axioms LpCoarse.block_bound
#print axioms LpCoarse.successive_blocks
#print axioms LpCoarse.finite_tails
#print axioms LpCoarse.Widths
#print axioms LpCoarse.suffix
#print axioms LpCoarse.fixed_prefix
#print axioms LpCoarse.select_widths
#print axioms LpCoarse.Centers
#print axioms LpCoarse.choose_blocks
#print axioms LpCoarse.linear_moment
#print axioms LpCoarse.CenterEstimates
#print axioms LpCoarse.blocks_of_centers

-- LpCoarse/Coefficients.lean
#print axioms LpCoarse.small
#print axioms LpCoarse.oscillation
#print axioms LpCoarse.sphere
#print axioms LpCoarse.compression
#print axioms LpCoarse.kappaExact
#print axioms LpCoarse.kappa
#print axioms LpCoarse.kappa_le_exact
#print axioms LpCoarse.Gap
#print axioms LpCoarse.obstruction_iff
#print axioms LpCoarse.transfer
#print axioms LpCoarse.CoarseEmbedding
#print axioms LpCoarse.no_coarse
#print axioms LpCoarse.no_uniform

-- LpCoarse/Concentration.lean
#print axioms LpCoarse.bit
#print axioms LpCoarse.χ_bit
#print axioms LpCoarse.bit_sum
#print axioms LpCoarse.poincare
#print axioms LpCoarse.mean
#print axioms LpCoarse.concentration
#print axioms LpCoarse.hamming
#print axioms LpCoarse.toSet
#print axioms LpCoarse.hamming_concentration

-- LpCoarse/Conditional.lean
#print axioms LpCoarse.FinitePart
#print axioms LpCoarse.project
#print axioms LpCoarse.project_dist
#print axioms LpCoarse.project_contracts
#print axioms LpCoarse.swap_future
#print axioms LpCoarse.resample
#print axioms LpCoarse.freeze_sum
#print axioms LpCoarse.conditional_bound
#print axioms LpCoarse.projected_future

-- LpCoarse/FixedSize.lean
#print axioms LpCoarse.shuffle
#print axioms LpCoarse.mass
#print axioms LpCoarse.shuffle_mass
#print axioms LpCoarse.mismatch
#print axioms LpCoarse.partners
#print axioms LpCoarse.mismatch_bound
#print axioms LpCoarse.swap_cancel
#print axioms LpCoarse.cancel_bound
#print axioms LpCoarse.weight_le
#print axioms LpCoarse.one_entry

-- LpCoarse/Forcing.lean
#print axioms LpCoarse.Approx
#print axioms LpCoarse.SignedApproximation
#print axioms LpCoarse.Test
#print axioms LpCoarse.HasTests
#print axioms LpCoarse.lower_power
#print axioms LpCoarse.moment_bound
#print axioms LpCoarse.diff_sum_le
#print axioms LpCoarse.diff_sum_ge
#print axioms LpCoarse.forced
#print axioms LpCoarse.gap_tolerance
#print axioms LpCoarse.exponent_contradiction
#print axioms LpCoarse.obstruction_of_estimates
#print axioms LpCoarse.diagonal_gap
#print axioms LpCoarse.diagonal_of_estimates

-- LpCoarse/Future.lean
#print axioms LpCoarse.freeze
#print axioms LpCoarse.futureWeight
#print axioms LpCoarse.squares_futureWeight
#print axioms LpCoarse.sign_pair
#print axioms LpCoarse.frozen_row
#print axioms LpCoarse.frozen_distance
#print axioms LpCoarse.future_moment

-- LpCoarse/Geometry.lean
#print axioms LpCoarse.Mixed
#print axioms LpCoarse.scatter
#print axioms LpCoarse.scatter_apply
#print axioms LpCoarse.scatter_zero
#print axioms LpCoarse.scatter_dist
#print axioms LpCoarse.Grid
#print axioms LpCoarse.address
#print axioms LpCoarse.amp
#print axioms LpCoarse.row
#print axioms LpCoarse.array
#print axioms LpCoarse.sign_distance
#print axioms LpCoarse.row_distance
#print axioms LpCoarse.array_distance
#print axioms LpCoarse.mass_complement
#print axioms LpCoarse.near_distance
#print axioms LpCoarse.far_distance

-- LpCoarse/Projection.lean
#print axioms LpCoarse.fiber_moment
#print axioms LpCoarse.average
#print axioms LpCoarse.average_le
#print axioms LpCoarse.recenter
#print axioms LpCoarse.compact_projection

-- LpCoarse/Scales.lean
#print axioms LpCoarse.template
#print axioms LpCoarse.normalize_far
#print axioms LpCoarse.cost
#print axioms LpCoarse.cost_pos
#print axioms LpCoarse.normalize_near
#print axioms LpCoarse.BlockEstimate
#print axioms LpCoarse.tests_of_blocks

-- LpCoarse/Sharpness.lean
#print axioms LpCoarse.SeqSpace
#print axioms LpCoarse.UnitLp
#print axioms LpCoarse.axis
#print axioms LpCoarse.spacing
#print axioms LpCoarse.spacing_pos
#print axioms LpCoarse.axis_dist
#print axioms LpCoarse.small_partition
#print axioms LpCoarse.sharpness
#print axioms LpCoarse.unitLp_sharpness

-- LpCoarse/Walsh.lean
#print axioms LpCoarse.Cube
#print axioms LpCoarse.flip
#print axioms LpCoarse.shift
#print axioms LpCoarse.sign
#print axioms LpCoarse.χ
#print axioms LpCoarse.χ_flip
#print axioms LpCoarse.χ_abs
#print axioms LpCoarse.χ_sq
#print axioms LpCoarse.orthogonal
#print axioms LpCoarse.coeff
#print axioms LpCoarse.parseval
#print axioms LpCoarse.diff
#print axioms LpCoarse.coeff_diff
#print axioms LpCoarse.energy
#print axioms LpCoarse.spectral
#print axioms LpCoarse.weight
#print axioms LpCoarse.penalty
#print axioms LpCoarse.penalty_nonneg
#print axioms LpCoarse.energy_sum
#print axioms LpCoarse.comparison_sum
#print axioms LpCoarse.walsh

-- LpCoarse.lean
#print axioms LpCoarse.mixed_of_estimates
#print axioms LpCoarse.unitLp_of_estimates

-- LpCoarse/Dyadic.lean
#print axioms LpCoarse.Signed.scale
#print axioms LpCoarse.Signed.scale_pos
#print axioms LpCoarse.Signed.scale_next
#print axioms LpCoarse.Signed.scale_mono
#print axioms LpCoarse.Signed.geo
#print axioms LpCoarse.Signed.geo_pos
#print axioms LpCoarse.Signed.cutoff
#print axioms LpCoarse.Signed.cutoff_sum
#print axioms LpCoarse.Signed.kernel_sum
-- LpCoarse/Hats.lean
#print axioms LpCoarse.Signed.nodes
#print axioms LpCoarse.Signed.hat
#print axioms LpCoarse.Signed.hat_nonneg
#print axioms LpCoarse.Signed.nodes_dist
#print axioms LpCoarse.Signed.hat_off
#print axioms LpCoarse.Signed.sum_hat
#print axioms LpCoarse.Signed.hat_lip
#print axioms LpCoarse.Signed.interp
#print axioms LpCoarse.Signed.interp_lip
#print axioms LpCoarse.Signed.flat
#print axioms LpCoarse.Signed.flat_zero
#print axioms LpCoarse.Signed.flat_close
#print axioms LpCoarse.Signed.flat_lip
#print axioms LpCoarse.Signed.interp_inner
-- LpCoarse/Layer.lean
#print axioms LpCoarse.Signed.tent
#print axioms LpCoarse.Signed.kernel
#print axioms LpCoarse.Signed.kernel_small
#print axioms LpCoarse.Signed.kernel_large
#print axioms LpCoarse.Signed.modulus
#print axioms LpCoarse.Signed.Space
#print axioms LpCoarse.Signed.unit
#print axioms LpCoarse.Signed.unit_norm
#print axioms LpCoarse.Signed.matrix
#print axioms LpCoarse.Signed.node
#print axioms LpCoarse.Signed.node_close
#print axioms LpCoarse.Signed.nodes_close
#print axioms LpCoarse.Signed.Layer
#print axioms LpCoarse.Signed.layer_exists
-- LpCoarse/ScaleSum.lean
#print axioms LpCoarse.Signed.Model
#print axioms LpCoarse.Signed.Direct
#print axioms LpCoarse.Signed.direct_mem
#print axioms LpCoarse.Signed.direct_norm
#print axioms LpCoarse.Signed.direct_pair
#print axioms LpCoarse.Signed.sum_abs_bound
#print axioms LpCoarse.Signed.Layer.point
#print axioms LpCoarse.Signed.Layer.point_zero
#print axioms LpCoarse.Signed.Layer.limitScale
#print axioms LpCoarse.Signed.Layer.limit_nonneg
#print axioms LpCoarse.Signed.Layer.point_bound
#print axioms LpCoarse.Signed.Layer.vector
#print axioms LpCoarse.Signed.Layer.vector_zero
#print axioms LpCoarse.Signed.Layer.constant
#print axioms LpCoarse.Signed.Layer.constant_nonneg
#print axioms LpCoarse.Signed.Layer.vector_lip
#print axioms LpCoarse.Signed.Layer.point_error
#print axioms LpCoarse.Signed.Layer.vector_error
#print axioms LpCoarse.Signed.scalar_model
-- LpCoarse/SequenceModel.lean
#print axioms LpCoarse.Signed.holder_piece
#print axioms LpCoarse.Signed.Model.squared_sum
#print axioms LpCoarse.Signed.Model.seqVector
#print axioms LpCoarse.Signed.Model.seq_lip
#print axioms LpCoarse.Signed.Model.seq_error
#print axioms LpCoarse.Signed.Model.lift
-- LpCoarse/SignedApproximation.lean
#print axioms LpCoarse.Signed.Model.Both
#print axioms LpCoarse.Signed.Model.pick
#print axioms LpCoarse.Signed.Model.cross
#print axioms LpCoarse.Signed.Model.form
#print axioms LpCoarse.Signed.Model.form_apply
#print axioms LpCoarse.Signed.Model.form_symmetric
#print axioms LpCoarse.Signed.Model.diagonal
#print axioms LpCoarse.Signed.Model.bound
#print axioms LpCoarse.Signed.Model.both
#print axioms LpCoarse.Signed.Model.both_lip
#print axioms LpCoarse.Signed.Model.approx
#print axioms LpCoarse.scalar_signed
#print axioms LpCoarse.sequence_signed

#print axioms LpCoarse.GaussianModel.rowIsometry
#print axioms LpCoarse.GaussianModel.jointIsometry
#print axioms LpCoarse.GaussianModel.exists_source
#print axioms LpCoarse.mixedLinearIsometry
#print axioms LpCoarse.mixed_isometry

#print axioms LpCoarse.Center.diagonal
#print axioms LpCoarse.Center.tower
#print axioms LpCoarse.Center.input_replace
#print axioms LpCoarse.Center.cond_blend
#print axioms LpCoarse.Center.Tower.mean_close
#print axioms LpCoarse.Center.Tower.makeCenters
#print axioms LpCoarse.centerEstimates
#print axioms LpCoarse.blockEstimate

#check LpCoarse.theoremA
#print axioms LpCoarse.mixed_sequence_bound
#print axioms LpCoarse.unitLp_sequence_bound
#print axioms LpCoarse.theoremA
#print axioms LpCoarse.mixed_sharpness
#print axioms LpCoarse.Fn.Has
#print axioms LpCoarse.Fn.Has.add
#print axioms LpCoarse.Fn.Has.sub
#print axioms LpCoarse.Fn.Has.mul
#print axioms LpCoarse.Fn.Has.sum
#print axioms LpCoarse.Fn.Has.le
#print axioms LpCoarse.Fn.Inequality
#print axioms LpCoarse.Fn.integrate
#print axioms LpCoarse.Fn.walsh_norm
#print axioms LpCoarse.Fn.lower_power_scaled
#print axioms LpCoarse.Fn.walsh_high
#print axioms LpCoarse.Fn.chord
#print axioms LpCoarse.Fn.density
#print axioms LpCoarse.Fn.unitCost
#print axioms LpCoarse.Fn.normalizer
#print axioms LpCoarse.Fn.chord_bounds
#print axioms LpCoarse.Fn.unitCost_pos
#print axioms LpCoarse.Fn.unitCost_int
#print axioms LpCoarse.Fn.normalizer_pos
#print axioms LpCoarse.Fn.dilate
#print axioms LpCoarse.Fn.chord_cost
#print axioms LpCoarse.Fn.chord_eq
#print axioms LpCoarse.Fn.plus
#print axioms LpCoarse.Fn.scale
#print axioms LpCoarse.Fn.walsh_low
#print axioms LpCoarse.Fn.scalar_low
#print axioms LpCoarse.mixed_function_bound
#print axioms LpCoarse.unitLp_function_bound
#print axioms LpCoarse.Fn.ScalarBound
#print axioms LpCoarse.Fn.scalar_high
#print axioms LpCoarse.Fn.dist_cost
#print axioms LpCoarse.Fn.lift_cost
#print axioms LpCoarse.Fn.cost_upper
#print axioms LpCoarse.Fn.count
#print axioms LpCoarse.Fn.mixed_of_scalar
#print axioms LpCoarse.functionAxis
#print axioms LpCoarse.functionAxis_dist
#print axioms LpCoarse.function_sharpness
#print axioms LpCoarse.unitLp_function_sharpness
#print axioms LpCoarse.mixed_function_sharpness
#print axioms LpCoarse.Fn.image_control
#print axioms LpCoarse.Fn.diameter
#print axioms LpCoarse.Fn.function_tests
#print axioms LpCoarse.Pair.radius_bound
#print axioms LpCoarse.Pair.common_tests
#print axioms LpCoarse.Pair.gain
#print axioms LpCoarse.Pair.seq_gain
#print axioms LpCoarse.Pair.fn_gain
#print axioms LpCoarse.Pair.combine
#print axioms LpCoarse.Pair.merge
#print axioms LpCoarse.Pair.common
#print axioms LpCoarse.mixed_pair_bound
#print axioms LpCoarse.mixed_directSum
#print axioms LpCoarse.unitLp_directSum
#print axioms LpCoarse.seqTwo_in_unitLpTwo
#print axioms LpCoarse.seqTwo_transfer
#print axioms LpCoarse.mixed_seqTwo
#print axioms LpCoarse.unitLp_seqTwo
#print axioms LpCoarse.Kernel.powers
#print axioms LpCoarse.Kernel.entry_exp
#print axioms LpCoarse.Kernel.gaussian
#print axioms LpCoarse.Kernel.factor
#print axioms LpCoarse.Kernel.gaussian_vectors
#print axioms LpCoarse.Kernel.uniform_power
#print axioms LpCoarse.Kernel.change
#print axioms LpCoarse.Kernel.change_add
#print axioms LpCoarse.Kernel.change_mul
#print axioms LpCoarse.Kernel.kernel
#print axioms LpCoarse.Kernel.kernel_change
#print axioms LpCoarse.Kernel.size
#print axioms LpCoarse.Kernel.size_pos
#print axioms LpCoarse.Kernel.polynomial_change
#print axioms LpCoarse.Kernel.compare
#print axioms LpCoarse.Kernel.joint_gain
#print axioms LpCoarse.Kernel.sum_power
#print axioms LpCoarse.Kernel.bound
#print axioms LpCoarse.mixed_hilbert_bound
#print axioms LpCoarse.unitLp_hilbert_bound
#print axioms LpCoarse.firstComponent
#print axioms LpCoarse.firstComponent_isometry
#print axioms LpCoarse.hilbert_sharpness
#print axioms LpCoarse.mixed_hilbert_sharpness
#print axioms LpCoarse.unitLp_hilbert_sharpness
