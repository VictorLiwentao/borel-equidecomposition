module
import BorelEquidecomposition

open BorelEquidecomposition

#print Partition
#print CompletionPartition
#print ConullMatch
#print Domain
#print Direct
#print directSubgroup
#print FixedGap
#print TvGap
#print ExpansionPrinciple
#print DomainExpansion
#print MatchingPrinciple
#print NeighbourExpansion

#check matchingPrinciple
#check Euclidean.three
#check Euclidean.uniform_of_one_domain
#check Euclidean.euclidean_of_inputs
#check Euclidean.classification_of_inputs
#check Euclidean.upgrade
#check Euclidean.of_measurable_partition

#print axioms Equidec.partition
#print axioms Partition.volume
#print axioms Partition.necessary
#print axioms CompletionPartition.conull
#print axioms CompletionPartition.ofIndexed
#print axioms schroederBernstein
#print axioms repair
#print axioms PM.growth
#print axioms PM.step
#print axioms PM.reroute
#print axioms PM.augment
#print axioms PM.editLimit
#print axioms PM.price_minimum
#print axioms matchingPrinciple
#print axioms uniform_expansion
#print axioms uniform_ball_cover
#print axioms uniform_of_inputs
#print axioms classification_of_uniform
#print axioms DomainExpansion.of_overlap
#print axioms DomainExpansion.all_compact
#print axioms TvGap.testGap
#print axioms continuous_field_of_gap
#print axioms local_divergence
#print axioms Compression.compressInvariant
#print axioms foldCompress
#print axioms local_packing
#print axioms Centres.uniform_centres
#print axioms Centres.oneCentre_of_smoothing
#print axioms Centres.Inputs.fixedGap
#print axioms FixedGap.small
#print axioms absorption_of_smallGap
#print axioms conjugate_dilation
#print axioms Direct.preservesVolume
#print axioms Euclidean.three
#print axioms Euclidean.uniform_of_one_domain
#print axioms Euclidean.euclidean_of_inputs
#print axioms Euclidean.classification_of_inputs
#print axioms Euclidean.upgrade
#print axioms Euclidean.of_measurable_partition

#print Rn
#print UniformConclusion
#print Angular.σ
#print Angular.Rot
#print Angular.shell
#print Angular.band
#print Angular.EnergyGap
#print Angular.SphereGap

example : BorelSpace (Rn 3) := inferInstance
example : (inferInstance : MeasurableSpace (Rn 3)) = borel (Rn 3) :=
  BorelSpace.measurable_eq

#check Angular.Harmonic.energy_gap
#check Angular.sphere_gap
#check Euclidean.displacement_gap
#check Euclidean.expanding_shell
#check Euclidean.expansion_three
#check Euclidean.uniform_three
#check Euclidean.classification_three
#check Euclidean.uniform_borel_equidecomposition
#check Euclidean.borel_equidecomposition


#print axioms Angular.Free.separated
#print axioms Angular.Free.card_shell
#print axioms Angular.spinProb_ball
#print axioms Angular.Harmonic.finrank_H_lower
#print axioms Angular.Harmonic.Frame.schur
#print axioms Angular.Harmonic.diag_lip
#print axioms Angular.Harmonic.eigenframe
#print axioms Angular.Harmonic.high_event
#print axioms Angular.Harmonic.Frame.rank_high
#print axioms Angular.Harmonic.Frame.bad_fourth
#print axioms Angular.Harmonic.four_avoid
#print axioms Angular.Harmonic.eventual_displacement
#print axioms Angular.Harmonic.low_layers
#print axioms Angular.Harmonic.LayerGap.energyGap
#print axioms Angular.Harmonic.energy_gap
#print axioms Angular.sphere_gap
#print axioms Angular.zonal
#print axioms Angular.radial_mixing
#print axioms Angular.three_averages
#print axioms Angular.angular_tv
#print axioms Angular.lift_control
#print axioms Euclidean.displacement_gap
#print axioms Euclidean.expanding_shell
#print axioms Euclidean.expansion_three
#print axioms Euclidean.uniform_three
#print axioms Euclidean.classification_three
#print axioms Euclidean.uniform_borel_equidecomposition
#print axioms Euclidean.borel_equidecomposition

#check Euclidean.borel_equidecomposition_explicit
#check Euclidean.gap_succ
#check Euclidean.expansion_succ
#check Euclidean.singular_gap
#check Euclidean.compact_expansion
#check Euclidean.absorption
#check Euclidean.uniform
#check Euclidean.classification
#check Euclidean.equidecomposition

#print axioms Euclidean.borel_equidecomposition_explicit
#print axioms Euclidean.split_preserving
#print axioms Euclidean.split_lift
#print axioms Euclidean.independent_turn
#print axioms Euclidean.approx_cylinder
#print axioms growth_of_cylinder
#print axioms Euclidean.expansion_succ
#print axioms ProductGap.field_forces_gap
#print axioms ProductGap.transfer
#print axioms Euclidean.gap_succ
#print axioms Euclidean.singular_gap
#print axioms Euclidean.compact_expansion
#print axioms Euclidean.absorption
#print axioms Euclidean.uniform
#print axioms Euclidean.classification
#print axioms Euclidean.equidecomposition
