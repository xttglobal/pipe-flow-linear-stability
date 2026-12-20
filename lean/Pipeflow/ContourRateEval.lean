/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourRateEvalDef
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Within-set differentiation of the common contour form -/

noncomputable section
namespace Pipeflow.Contour

/-- The explicit rate applies on either side of a join and does not require
any of the complex rows to be nonzero. -/
theorem hasEvaluate {s : Set ℝ} {t : ℝ} (κ : ℝ) {f D p : ℝ → ℝ} {o : ℝ → ℂ}
    {e : ℝ → ℝ} {ρ R C μ : ℝ → ℂ} {u : ℝ → SixState}
    {df dD dp : ℝ} {doff : ℂ} {de : ℝ} {dρ dR dC dμ : ℂ} {du : SixState}
    (hf : HasDerivWithinAt f df s t) (hD : HasDerivWithinAt D dD s t)
    (hp : HasDerivWithinAt p dp s t) (ho : HasDerivWithinAt o doff s t)
    (he : HasDerivWithinAt e de s t) (hρ : HasDerivWithinAt ρ dρ s t)
    (hR : HasDerivWithinAt R dR s t) (hC : HasDerivWithinAt C dC s t)
    (hμ : HasDerivWithinAt μ dμ s t) (hu : HasDerivWithinAt u du s t) :
    HasDerivWithinAt (fun r => evaluate κ (f r) (D r) (p r) (o r) (e r)
      (ρ r) (R r) (C r) (μ r) (u r))
      (evalRate κ (f t) (D t) (p t) (o t) (e t) (ρ t) (R t) (C t) (μ t) (u t)
        df dD dp doff de dρ dR dC dμ du) s t := by
  have h := hasDerivWithinAt_pi.mp hu
  have hS := hR.fun_neg.fun_mul (hρ.const_sub 2)
  have hA := (h 0).fun_sub (hR.fun_mul (h 2))
  have hB := (h 1).fun_sub (hS.fun_mul (h 2))
  have hA₁ := (h 3).fun_sub (hR.fun_mul (h 5))
  have hB₁ := (h 4).fun_sub (hS.fun_mul (h 5))
  have hz := ((h 2).fun_sub (hC.fun_mul (hB.fun_add (hρ.fun_mul hA)))).mul_const
    (Real.sqrt κ : ℂ)
  have hw := ((h 5).fun_sub (hC.fun_mul (hB₁.fun_add (hρ.fun_mul hA₁)))).mul_const
    (Real.sqrt κ : ℂ)
  have hf₀ := hA.fun_add (hA₁.fun_mul hμ)
  have hf₂ := hA.fun_sub (hA₁.fun_mul hμ)
  have hf₁ := (hB.fun_add (hB₁.fun_mul hμ)).fun_sub ((hρ.fun_mul hf₂).div_const 4)
  have hf₃ := (hB.fun_sub (hB₁.fun_mul hμ)).fun_sub ((hρ.fun_mul hf₀).div_const 4)
  have hplus := (hf₀.norm_sq.const_mul 16).fun_add hf₁.norm_sq
  have hminus := (hf₂.norm_sq.const_mul 16).fun_add hf₃.norm_sq
  have hfast := hD.fun_mul (hplus.fun_sub (((hf.const_mul 9).const_add 1).fun_mul hminus))
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hz
  have hcross := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t ((hconj.fun_mul ho).fun_mul hw)
  have hslow := ((hp.fun_mul hz.norm_sq).fun_add (hcross.const_mul 2)).fun_add
    (he.fun_mul hw.norm_sq)
  exact hfast.fun_add hslow

end Pipeflow.Contour
