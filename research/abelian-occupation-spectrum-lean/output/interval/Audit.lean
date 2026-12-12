import Occupation.Interval
import Lean.Util.CollectAxioms

set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option format.width 112

open Occupation

#print Occupation.Interval.IsDiscreteConvex
#print Occupation.Interval.OnResidues
#print Occupation.Interval.Slot
#print Occupation.Interval.left
#print Occupation.Interval.right
#print Occupation.Interval.pack
#print Occupation.Interval.doubled
#print Occupation.Interval.Triple
#print Occupation.Interval.encode
#print Occupation.Interval.delta
#print Occupation.Interval.equations
#print Occupation.Interval.computedStep
#print Occupation.Interval.Limit.cost
#print Occupation.Interval.Limit.factor
#print Occupation.Interval.Limit.single

#check @Occupation.Interval.isDiscreteConvex_iff_monotone_sub
#check @Occupation.Interval.IsDiscreteConvex.add_le_add_of_lt
#check @Occupation.Interval.ground_convex
#check @Occupation.Interval.balance
#check @Occupation.Interval.mix_charge
#check @Occupation.Interval.mix_energy
#check @Occupation.Interval.splits_original
#check @Occupation.Interval.OnResidues.forward
#check @Occupation.Interval.splits_magnitude
#check @Occupation.Interval.of_difference
#check @Occupation.Interval.intervalSpectrum
#check @Occupation.Interval.searchedStep
#check @Occupation.Interval.generates
#check @Occupation.Interval.effective
#check @Occupation.Interval.presented
#check @Occupation.Interval.independent
#check @Occupation.Interval.paired_with
#check @Occupation.Interval.paired
#check @Occupation.Interval.convexConvolution
#check @Occupation.Interval.Limit.strong
#check @Occupation.Interval.Limit.no_step

#print axioms Occupation.Interval.isDiscreteConvex_iff_monotone_sub
#print axioms Occupation.Interval.IsDiscreteConvex.add_le_add_of_lt
#print axioms Occupation.Interval.ground_convex
#print axioms Occupation.Interval.balance
#print axioms Occupation.Interval.mix_charge
#print axioms Occupation.Interval.mix_energy
#print axioms Occupation.Interval.splits_original
#print axioms Occupation.Interval.OnResidues.forward
#print axioms Occupation.Interval.splits_magnitude
#print axioms Occupation.Interval.of_difference
#print axioms Occupation.Interval.intervalSpectrum
#print axioms Occupation.Interval.searchedStep
#print axioms Occupation.Interval.generates
#print axioms Occupation.Interval.effective
#print axioms Occupation.Interval.presented
#print axioms Occupation.Interval.independent
#print axioms Occupation.Interval.paired_with
#print axioms Occupation.Interval.paired
#print axioms Occupation.Interval.convexConvolution
#print axioms Occupation.Interval.Limit.strong
#print axioms Occupation.Interval.Limit.no_step

-- Check the imported project's declaration inventory as well as named results.
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for mod in env.header.moduleNames, info in env.header.moduleData do
    if (`Occupation.Interval).isPrefixOf mod then
      mods := mods + 1
      for decl in info.constNames do
        let deps ← Lean.collectAxioms decl
        for ax in deps do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected dependency {ax} for {decl}"
        count := count + 1
  if count == 0 then throwError "Missing module inventory"
  logInfo m!"Checked {count} declarations from {mods} Occupation.Interval modules"

open Occupation.Example in
#eval ("parity step", Occupation.Interval.computedStep parity evenCharge)
#eval ("paired step", reducedUnit (![2, 2, 0, -3, 3] : Fin 5 → ℤ))
