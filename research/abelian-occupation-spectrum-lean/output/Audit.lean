import Occupation

set_option pp.universes false
set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option format.width 112

open Occupation

#check @Occupation.label_onLattice
#check @Occupation.occupationSpectrum
#check @Occupation.Algorithm.effectiveSpectrum
#check @Occupation.weightedConvolution
#check @Occupation.weightedPositive
#print axioms Occupation.label_onLattice
#print axioms Occupation.label_attained
#print axioms Occupation.occupationSpectrum
#print axioms Occupation.Algorithm.effectiveSpectrum
#print axioms Occupation.weightedConvolution
#print axioms Occupation.weightedPositive
#print axioms Occupation.convolution_attained
#print axioms OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Bounded.CountSelection.exists_bounded_counts_with_sum
#print axioms Occupation.Davenport.IsMinimalZeroSumSeq.le_card
