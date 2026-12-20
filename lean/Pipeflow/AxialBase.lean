/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeWeak

/-! # Scalar coordinates of the partial Fourier transform -/

noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Set
open scoped ContDiff

/-- Integration in physical axial coordinates. -/
def timeMeasure : Pipe → Measure ℝ
  | .infinite => volume
  | .periodic L _ => volume.restrict (Ico 0 L)

/-- Smooth axial test functions on the line or one period. -/
def timeTest (P : Pipe) (η : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ η ∧ match P with
    | .infinite => HasCompactSupport η
    | .periodic L _ => Function.Periodic η L

/-- Pair each disc slice with the fixed vector p, conjugate-linear in p. -/
def coeff {μ : Measure ℝ} (p : DiscScalar) :
    Lp DiscScalar 2 μ →L[ℂ] Lp ℂ 2 μ := (innerSL ℂ p).compLpL 2 μ

lemma coeff_ae {μ : Measure ℝ} (p : DiscScalar) (f : Lp DiscScalar 2 μ) :
    ∀ᵐ t ∂μ, coeff p f t = inner ℂ p (f t) :=
  (innerSL ℂ p).coeFn_compLp f

end Pipeflow.FourierPipe
