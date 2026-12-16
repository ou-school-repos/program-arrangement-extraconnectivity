import Lake
open Lake DSL

package «proofs» where
  allowNonModules := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.style.multiGoal, true⟩,
    ⟨`linter.style.setOption, true⟩,
    ⟨`linter.style.missingEnd, true⟩,
    ⟨`linter.deprecated, true⟩,
    ⟨`linter.style.cdot, true⟩,
    ⟨`linter.docPrime, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib «Proofs» where
  srcDir := "."
  roots := #[
    `Arrangement.ArrDefs,
    `Arrangement.HypercubeEdges,
    `Arrangement.ArrangementExtraconnectivity,
    `Arrangement.AlphabetLocalization,
    `Arrangement.AlphabetFreeze,
    `Arrangement.DefectCollisionHull,
    `Arrangement.ProfileBridge,
    `Arrangement.HullSymbolDisjoint,
    `Arrangement.HullTailGluing,
    `Arrangement.SliceCodim2,
    `Arrangement.HullFixedK,
    `Arrangement.EdgeCollision,
    `Arrangement.HullK2,
    `Arrangement.HullK2Exact,
    `Arrangement.HullK2Arith,
    `Arrangement.HullK2General,
    `Arrangement.HullK2Profile,
    `Arrangement.HullK2All,
    `Arrangement.HullK2Pool,
    `Arrangement.HullK2Kappa,
    `Arrangement.HullK2Rect,
    `Arrangement.PenaltyExact,
    `Arrangement.Phase,
    `Arrangement.InternalPairs,
    `Arrangement.CrossTop,
    `Arrangement.Capstone,
    `Arrangement.EventualProfile,
    `Arrangement.StarCut,
    `Arrangement.ExtraConnectivity,
    `Arrangement.FullStarBasic,
    `Arrangement.PartialStarLinearUpper,
    `Arrangement.A43Connectivity,
    `Arrangement.A43ExtraConnectivity,
    `Arrangement.A105HammingCut,
    `Arrangement.FractureDefs,
    `Arrangement.SliceBasic,
    `Arrangement.FractureArith,
    `Arrangement.HullSliceRecurrence,
    `Arrangement.FractureGap,
    `Arrangement.FractureLadder,
    `Arrangement.EseqAttainmentResearch,
    `Arrangement.MaxDefectCollisions,
    `Arrangement.SliceBoxFiber,
    `Arrangement.MixedBoxFiberExact,
    `Arrangement.CollisionBoundClosed,
    `Arrangement.KappaRangeClosed,
    `Arrangement.KappaTernaryClosed,
    `Arrangement.DefectRecursionBound,
    `Arrangement.CubeOrderPartition,
    `Arrangement.Claims,
    `Arrangement.ProofAudit,
  ]

/-- Research modules outside the `Proofs` capstone dependency chain. Build with
    `lake build Research`; this is not part of the default target. -/
lean_lib «Research» where
  srcDir := "."
  roots := #[
    `Arrangement.CrossCollisionsResearch,
    `Arrangement.CollisionIncrementResearch,
    `Arrangement.CollisionSplitResearch,
    `Arrangement.EseqEqualityResearch,
    `Arrangement.SliceArithmeticResearch,
    `Arrangement.SliceAbsorptionResearch,
    `Arrangement.SliceIdentityResearch,
    `Arrangement.FractureArithBridge,
    `Arrangement.KappaSizeCap,
    `Arrangement.FreshSymbolCut,
    `Arrangement.BoxKappaUpper,
    `Arrangement.CubeClosureArithmetic,
    `Arrangement.BaseConnectivity,
    `Arrangement.LargeSlackKappa,
    `Arrangement.HammingKappa,
    `Arrangement.PuncturedBoxArith,
    `Arrangement.PuncturedBox,
    `Arrangement.KappaExact,
    `Arrangement.HammingCollisionMax,
    `Arrangement.KappaBinaryClosed,
    `Arrangement.CubeOrderAttainment,
    `Arrangement.SquareShell,
    `Arrangement.SquareShellSet,
    `Arrangement.SliceStacking,
    `Arrangement.MaxDefectThree,
    `Arrangement.LevRudnevSigma,
    `Arrangement.LevRudnevChain,
    `Arrangement.LevRudnevRec,
    `Arrangement.LevRudnevFace,
    `Arrangement.LevRudnevLemma,
    `Arrangement.LevRudnevSlice,
    `Arrangement.LevRudnevBox,
    `Arrangement.LevRudnevSlice2,
    `Arrangement.LevRudnevSlice3,
    `Arrangement.LevRudnevThm24,
    `Arrangement.LevRudnevAttain,
    `Arrangement.LevRudnevSlope,
    `Arrangement.PlateauClosed,
    `Arrangement.PlateauHamming,
    `Arrangement.SliceCertificateResearch,
    `Arrangement.CubeEdgeIsoperimetryResearch,
    `Arrangement.BinaryBoxResearch,
    `Arrangement.BoxShadowResearch,
    `Arrangement.A105SliceClosureResearch,
    `Arrangement.A72NeighborhoodResearch,
    `Arrangement.A83ProfileResearch,
    `Arrangement.A105ProfileClosureResearch,
    `Arrangement.A105ResidualBridgeResearch,
    `Arrangement.A94StateUniquenessResearch,
    `Arrangement.RootedLayerArithmeticResearch,
    `Arrangement.RootedBoundsResearch,
    `Arrangement.PlainRecursionResearch,
    `Arrangement.SliceEnvelopeResearch,
    `Arrangement.SliceProfileBridgeResearch,
    `Arrangement.FaultResilienceArithmeticResearch,
    `Arrangement.FiberCascadeResearch,
    `Arrangement.ProductShellabilityResearch,
    `Arrangement.ClaimsResearch,
  ]

lean_lib Refuted where
  srcDir := "."
  globs := #[.submodules `Arrangement.refuted]
