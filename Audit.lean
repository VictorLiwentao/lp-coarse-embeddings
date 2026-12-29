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
