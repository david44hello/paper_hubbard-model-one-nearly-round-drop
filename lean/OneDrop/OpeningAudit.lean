-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OneDrop.TransferAudit
public import OneDrop.SetDeficit
public import OneDrop.LayerMean
public import OneDrop.CutWitness
public import OneDrop.MaskMeanTotal
public import OneDrop.Nonnegative

#print axioms OneDrop.Nonnegative.trial_bounds
#print axioms OneDrop.CutWitness.fixed_cut
#print axioms OneDrop.Pairs.Experiment.mask_mean_total
#print axioms OneDrop.Pairs.Experiment.cutMean_layers_le_of_pairBounds
#print axioms OneDrop.SetDeficit.symmDiff_le
