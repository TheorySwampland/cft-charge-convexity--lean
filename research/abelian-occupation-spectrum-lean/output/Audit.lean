import Occupation
import Lean.Util.CollectAxioms

-- Audit only. No part of the library imports this file.
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option format.width 112

open Occupation

-- The predicates, state spaces, grading and executable unit.
#print Occupation.levels
#print Occupation.OnLattice
#print Occupation.Attained
#print Occupation.Generates
#print Occupation.weights
#print Occupation.multiplier
#print Occupation.chargeUnit
#print Occupation.magnitudes
#print Occupation.absoluteUnit
#print Occupation.reducedUnit
#print Occupation.Statistic.State
#print Occupation.Statistic.ground
#print Occupation.counts
#print Occupation.energy
#print Occupation.Kernel
#print Occupation.Allowed
#print Occupation.spectrum
#print Occupation.Algorithm.generators
#print Occupation.Algorithm.computedUnit
#print Occupation.StrongFactor
#print Occupation.convolution
#print Occupation.productUnit
#print Occupation.Projection.character
#print Occupation.Projection.constraint
#print Occupation.Projection.fixedSpectrum
#print Occupation.Capacity.quantum
#print Occupation.Capacity.Fits
#print Occupation.Capacity.model

#print Occupation.Free.factor
#print Occupation.Free.raw
#print Occupation.Capacity.coefficient
#print Occupation.Sharp.Index
#print Occupation.Sharp.Species
#print Occupation.Sharp.Family
#print Occupation.Sharp.Family.weight
#print Occupation.Sharp.Family.cap
#print Occupation.Sharp.Family.special
#print Occupation.Sharp.Family.expand
#print Occupation.Sharp.Family.scale
#print Occupation.Sharp.Tower
#print Occupation.Sharp.stepCost
#print Occupation.Sharp.Tower.energy
#print Occupation.Sharp.Tower.spectrum
#print Occupation.Sharp.Family.tower

#print Occupation.SplitsAt
#print Occupation.Uniform.AllModes
#print Occupation.Uniform.Fermions
#print Occupation.Uniform.inBox
#print Occupation.Uniform.test
#print Occupation.Uniform.obstructions
#print Occupation.Uniform.barrier
#print Occupation.Uniform.candidates
#print Occupation.Uniform.leastUnit
#print Occupation.Algorithm.optimalUnit
#print Occupation.Uniform.Paired
#print Occupation.Uniform.Factors
#print Occupation.Signed.unrestricted
#print Occupation.Signed.restricted
#print Occupation.Signed.Species
#print Occupation.Signed.Family.weight
#print Occupation.Signed.Family.charge
#print Occupation.Signed.Family.cap
#print Occupation.Signed.Family.box
#print Occupation.Signed.Family.tower

-- @ keeps instance arguments and implicit parameters visible.
#check @Occupation.extract
#check @Occupation.splitLabel
#check @Occupation.label_onLattice
#check @Occupation.label_attained
#check @Occupation.Statistic.fermion_index
#check @Occupation.Statistic.fermion_min
#check @Occupation.groundEnergy_isLeast
#check @Occupation.kernel_fg
#check @Occupation.mem_spectrum
#check @Occupation.spectrum_inf_eq
#check @Occupation.occupationSpectrum
#check @Occupation.Algorithm.effectiveSpectrum
#check @Occupation.Projection.invariant_projection
#check @Occupation.Projection.continuous_actions
#check @Occupation.Projection.fixedSpectrum_eq
#check @Occupation.Projection.projectedSpectrum
#check @Occupation.Projection.withPresentation
#check @Occupation.finite_cutoff
#check @Occupation.weightedConvolution
#check @Occupation.weightedPositive
#check @Occupation.convolution_inf_eq
#check @Occupation.Free.freeSpectrum
#check @Occupation.Obstruction.weak_not_closed
#check @Occupation.Obstruction.arithmetic_limit
#check @Occupation.Capacity.least_iff_fits
#check @Occupation.Capacity.gap_of_not_fits
#check @Occupation.Capacity.Four.minimum_sixty
#check @Occupation.Capacity.Four.minimum_full
#check @Occupation.Capacity.Four.lcm_fails
#check @Occupation.complementary_residues
#check @Occupation.extract_absolute
#check @Occupation.absolute_onLattice
#check @Occupation.spectrum_absolute
#check @Occupation.Projection.projectedAbsolute
#check @Occupation.weightedReduced
#check @Occupation.Free.reduced
#check @Occupation.Capacity.Four.first_lcm_multiple
#check @Occupation.Example.repeats_and_signs
#check @Occupation.Example.parity_spectrum
#check @Occupation.Example.normalization
#check @Occupation.Example.single_particle
#check @Occupation.Example.plus_realized
#check @Occupation.Example.parent_not_periodic
#check @Occupation.Example.agrees_on_invariants
#check @Occupation.Example.mixed_projection

#check @Occupation.absolute_onLattice_with
#check @Occupation.weightedReduced_with
#check @Occupation.Sharp.card_species
#check @Occupation.Sharp.family_exists
#check @Occupation.Sharp.Family.lcm_weight
#check @Occupation.Sharp.Family.mass_cap
#check @Occupation.Sharp.Family.outside
#check @Occupation.Sharp.Tower.gap
#check @Occupation.Sharp.Tower.realize
#check @Occupation.Sharp.Family.first_minimum
#check @Occupation.Sharp.Family.second_minimum
#check @Occupation.Sharp.Family.defect
#check @Occupation.Sharp.Family.violates
#check @Occupation.Sharp.Family.threshold
#check @Occupation.Sharp.sharp_multiplier

#check @Occupation.SplitsAt.split
#check @Occupation.SplitsAt.onLattice
#check @Occupation.Uniform.bounded_iff
#check @Occupation.Uniform.test_iff
#check @Occupation.Uniform.split_of_barrier
#check @Occupation.Uniform.all_iff_splits
#check @Occupation.Uniform.all_iff_fermions
#check @Occupation.Uniform.test_all
#check @Occupation.Uniform.obstruction_iff
#check @Occupation.Uniform.obstruction_fails
#check @Occupation.Uniform.leastUnit_spec
#check @Occupation.Uniform.leastUnit_eq
#check @Occupation.Algorithm.optimalUnit_spec
#check @Occupation.Projection.fixedSpectrum_presented
#check @Occupation.Projection.optimalPresented
#check @Occupation.Example.redundant_generates
#check @Occupation.Example.redundant_optimum
#check @Occupation.Uniform.Paired.lcm_dvd
#check @Occupation.Uniform.sharp_uniform
#check @Occupation.Signed.lcm_dvd
#check @Occupation.Signed.Family.mass_box
#check @Occupation.Signed.Family.outside
#check @Occupation.Signed.Family.low
#check @Occupation.Signed.Family.high
#check @Occupation.Signed.Family.violation
#check @Occupation.Signed.sharp_positive

-- Explicit transitive dependencies, including the adapted upstream lemmas.
#print axioms Occupation.extract
#print axioms Occupation.splitLabel
#print axioms Occupation.label_onLattice
#print axioms Occupation.label_attained
#print axioms Occupation.Statistic.fermion_index
#print axioms Occupation.Statistic.fermion_min
#print axioms Occupation.groundEnergy_isLeast
#print axioms Occupation.kernel_fg
#print axioms Occupation.spectrum_inf_eq
#print axioms Occupation.occupationSpectrum
#print axioms Occupation.Algorithm.effectiveSpectrum
#print axioms Occupation.Projection.invariant_projection
#print axioms Occupation.Projection.continuous_actions
#print axioms Occupation.Projection.fixedSpectrum_eq
#print axioms Occupation.Projection.projectedSpectrum
#print axioms Occupation.Projection.withPresentation
#print axioms Occupation.finite_cutoff
#print axioms Occupation.weightedConvolution
#print axioms Occupation.weightedPositive
#print axioms Occupation.convolution_inf_eq
#print axioms Occupation.convolution_attained
#print axioms Occupation.Free.freeSpectrum
#print axioms Occupation.Obstruction.weak_not_closed
#print axioms Occupation.Obstruction.arithmetic_limit
#print axioms Occupation.Capacity.least_iff_fits
#print axioms Occupation.Capacity.gap_of_not_fits
#print axioms Occupation.Capacity.tower_diverges
#print axioms Occupation.Capacity.Four.minimum_sixty
#print axioms Occupation.Capacity.Four.minimum_full
#print axioms Occupation.Capacity.Four.lcm_fails
#print axioms Occupation.complementary_residues
#print axioms Occupation.extract_absolute
#print axioms Occupation.absolute_onLattice
#print axioms Occupation.spectrum_absolute
#print axioms Occupation.Projection.projectedAbsolute
#print axioms Occupation.weightedReduced
#print axioms Occupation.Free.reduced
#print axioms Occupation.Capacity.Four.first_lcm_multiple
#print axioms Occupation.Example.repeats_and_signs
#print axioms Occupation.Example.parity_spectrum
#print axioms Occupation.Example.normalization
#print axioms Occupation.Example.single_particle
#print axioms Occupation.Example.plus_realized
#print axioms Occupation.Example.parent_not_periodic
#print axioms Occupation.Example.agrees_on_invariants
#print axioms Occupation.Example.mixed_projection
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.CountSelection.exists_bounded_counts_with_sum
#print axioms Occupation.Davenport.IsMinimalZeroSumSeq.le_card
#print axioms Occupation.Tau.diagonalCLM_apply
#print axioms Occupation.Tau.isSelfAdjoint_diagonalCLM_iff
#print axioms AddSubmonoid.fg_of_subtractive
#print axioms Set.IsPWO.image_of_monotone

#print axioms Occupation.absolute_onLattice_with
#print axioms Occupation.weightedReduced_with
#print axioms Occupation.Sharp.card_species
#print axioms Occupation.Sharp.family_exists
#print axioms Occupation.Sharp.Family.lcm_weight
#print axioms Occupation.Sharp.Family.mass_cap
#print axioms Occupation.Sharp.Family.outside
#print axioms Occupation.Sharp.Tower.gap
#print axioms Occupation.Sharp.Tower.realize
#print axioms Occupation.Sharp.Family.first_minimum
#print axioms Occupation.Sharp.Family.second_minimum
#print axioms Occupation.Sharp.Family.defect
#print axioms Occupation.Sharp.Family.violates
#print axioms Occupation.Sharp.Family.threshold
#print axioms Occupation.Sharp.sharp_multiplier
#print axioms Occupation.Egyptian.exists_isSylvesterEgyptian
#print axioms Occupation.Egyptian.IsSylvesterEgyptian.pairwise_coprime

#print axioms Occupation.SplitsAt.split
#print axioms Occupation.SplitsAt.onLattice
#print axioms Occupation.Uniform.bounded_iff
#print axioms Occupation.Uniform.test_iff
#print axioms Occupation.Uniform.split_of_barrier
#print axioms Occupation.Uniform.all_iff_splits
#print axioms Occupation.Uniform.all_iff_fermions
#print axioms Occupation.Uniform.test_all
#print axioms Occupation.Uniform.obstruction_iff
#print axioms Occupation.Uniform.obstruction_fails
#print axioms Occupation.Uniform.leastUnit_spec
#print axioms Occupation.Uniform.leastUnit_eq
#print axioms Occupation.Algorithm.optimalUnit_spec
#print axioms Occupation.Projection.fixedSpectrum_presented
#print axioms Occupation.Projection.optimalPresented
#print axioms Occupation.Example.redundant_generates
#print axioms Occupation.Example.redundant_optimum
#print axioms Occupation.Uniform.Paired.lcm_dvd
#print axioms Occupation.Uniform.sharp_uniform
#print axioms Occupation.Signed.lcm_dvd
#print axioms Occupation.Signed.Family.mass_box
#print axioms Occupation.Signed.Family.outside
#print axioms Occupation.Signed.Family.low
#print axioms Occupation.Signed.Family.high
#print axioms Occupation.Signed.Family.violation
#print axioms Occupation.Signed.sharp_positive

-- Check the imported project's declaration inventory as well as named results.
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for mod in env.header.moduleNames, info in env.header.moduleData do
    if (`Occupation).isPrefixOf mod then
      mods := mods + 1
      for decl in info.constNames do
        let deps ← Lean.collectAxioms decl
        for ax in deps do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected dependency {ax} for {decl}"
        count := count + 1
  if count == 0 then throwError "Missing module inventory"
  logInfo m!"Checked {count} declarations from {mods} Occupation modules"

-- Executability tests. No proof uses the output of these commands.
open Occupation.Example in
#eval ("label", chargeUnit (weights signed (particles (Fin 5))))
#eval ("factor", productUnit (![2, 2, 0, -3, 3] : Fin 5 → ℤ))
open Occupation.Example in
#eval ("finite", Algorithm.computedUnit parity evenCharge)
open Occupation.Example in
#eval ("mixed", Algorithm.computedUnit packed (observed (Kernel packed)))
open Occupation.Example in
#eval ("optimum", Algorithm.optimalUnit parity evenCharge)
open Occupation.Example in
#eval ("redundant", chargeUnit (weights evenCharge redundant), Uniform.leastUnit parity evenCharge redundant)
open Occupation.Example in
#eval ("obstruction", (Uniform.obstructions parity evenCharge (Algorithm.generators parity) 1).image
  (fun x => x.val 0))
open Occupation.Example in
#eval ("mixed optimum", Algorithm.optimalUnit packed (observed (Kernel packed)))
