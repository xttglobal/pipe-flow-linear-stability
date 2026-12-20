/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinFourier
import Pipeflow.FourierPipeDiv
import Pipeflow.FourierPipeJoin

/-! # From the weak pipe generator to the forced disc modes -/
noncomputable section
namespace Pipeflow
open MeasureTheory FourierPipe Modal Complex
open scoped ContDiff

/-- Separate the axial and angular variables of the velocity and the resolvent load.
We keep the difference between the unprojected equation and the generator as an
L² vector field and recover its pressure in the disc after transforming.

* `rellich` is H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
  Equations*, Theorem 9.16 at exponent 2. We use it to close the range of the disc gradient.
* `FourierPipe.axialReduction FourierPipe.axialFourier` supplies the scalar partial Fourier isometry in the axial variable,
  with its action on weak derivatives and on multiplication by transverse coordinates. -/
theorem fourierPipe
    (rellich : ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)), Bornology.IsBounded Ω →
      (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 F ∧ Ω = {x | F x < 1} ∧
        ∀ x, F x = 1 → fderiv ℝ F x ≠ 0) →
      ∃ K : Set (Graph.Field Ω), IsCompact K ∧ ∀ (f : Graph.Field Ω) (g : Fin d → Graph.Field Ω),
        ‖f‖ ≤ 1 → (∀ i, ‖g i‖ ≤ 1) →
        (∀ i (φ : (Fin d → ℝ) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → (∫ x in Ω, φ x * g i x) =
            -∫ x in Ω, fderiv ℝ φ x (Pi.single i 1) * f x) → f ∈ K)
    (hAxial : ∀ P, ∃ S : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (axialMeasure P),
      (∀ (w : Prop) (i : Fin 2) (f g : PipeScalar P), ScalarD w i.castSucc f g →
        ∀ᵐ a ∂axialMeasure P, DiscD w i (S f a) (S g a)) ∧
      (∀ f g : PipeScalar P, ScalarD False 2 f g →
        ∀ᵐ a ∂axialMeasure P, S g a = (I * a) • S f a) ∧
      (∀ (i : Fin 2) (f g : PipeScalar P), (∀ᵐ x ∂P.μ, g x = (x i.castSucc : ℂ) * f x) →
        ∀ᵐ a ∂axialMeasure P, S g a = coord i (S f a))) :
    ∀ R : ℝ, 0 < R → ∀ P, ∀ u g : Velocity P, Generator R u g → ∀ z : ℂ,
      ∃ U F : ℝ × ℤ → DiscVector, Integrable (fun q => discSize (U q) ^ 2) (frequencyMeasure P) ∧
      Integrable (fun q => discSize (F q) ^ 2) (frequencyMeasure P) ∧
      (∫ q, discSize (U q) ^ 2 ∂frequencyMeasure P) = ‖u‖^2 ∧
      (∫ q, discSize (F q) ^ 2 ∂frequencyMeasure P) = ‖z • u - g‖^2 ∧
      ∀ᵐ q ∂frequencyMeasure P, ForcedMode R q.1 q.2 z (U q) (F q) := by
  intro R _ P u g hg z
  obtain ⟨S,hx,hz,hc⟩ := hAxial P
  exact apply_joined S R u g z
    (joined S hx hz hc solenoidal_div (gradients_closed rellich) R u g hg z)

end Pipeflow
