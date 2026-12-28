module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Stone
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import NYMomentum.Defs.Annihilation
public import NYMomentum.Defs.Cc
public import NYMomentum.Defs.CcBox
public import NYMomentum.Defs.Config
public import NYMomentum.Defs.Fock
public import NYMomentum.Defs.L2
public import NYMomentum.Defs.Sector
public import NYMomentum.Defs.Torus
public import NYMomentum.Support.CcMemLpBox
public import NYMomentum.Support.SectorClosed

/-!
# `letterOp`
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

@[expose] public noncomputable section

namespace NYMomentum

variable {d : ℕ} {R : ℝ}

/-- The operator of a letter at the translation `y`: `(true, f)` gives `a(f)^*`, `(false, f)` gives
`a(f)`. -/
def letterOp (L : ℝ) [Fact (0 < L)] (y : Torus d L) (l : Bool × Cc d) : Fock d L →L[ℂ] Fock d L :=
  if l.1 then (annihilation (l.2.memLp_box L y).toLp).adjoint
  else annihilation (l.2.memLp_box L y).toLp

end NYMomentum

end
