/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContourRates
import Pipeflow.ContourRateEval
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.SqrtDeriv

/-! # Rate of the separating form along the contour -/
noncomputable section
namespace Pipeflow.Contour

/-- Rate at fixed parameters, with the path, weight, denominator, coefficients
and state varying at the supplied rates. -/
def formRate (n : ℕ) (l κ c t Dsq p : ℝ) (o : ℂ) (e : ℝ) (u : SixState)
    (dx : ℂ) (df dDsq dp : ℝ) (doff : ℂ) (de : ℝ) (du : SixState) : ℝ :=
  let x := path n l t
  let N := waveN n l x
  let dN := (l:ℂ)^2 * dx
  let m := x * waveV κ c x
  let dm := dx * waveV κ c x + x * (Complex.I * κ * (-dx))
  let M := N + m
  let dM := dN + dm
  let γ := (n:ℂ)^2 / N
  let dγ := -((n:ℂ)^2 * dN) / N^2
  let b := 4*Complex.I*κ*x*γ
  let db := 4*Complex.I*κ*dx*γ + 4*Complex.I*κ*x*dγ
  let dρ := (dm*M - m*dM) / M^2
  let dR := (db*M - b*dM) / M^2
  let dC := (dx*M - x*dM) / M^2
  let dμ := -((Complex.sqrt M)⁻¹ / 2 * dM) / (Complex.sqrt M)^2
  evalRate κ (weight n l t) (100/Dsq) p o e (m/M) (b/M) (x/M) (Complex.sqrt M)⁻¹ u
    df (-(100*dDsq) / Dsq^2) dp doff de dρ dR dC dμ du

theorem hasForm {n : ℕ} {l κ c t : ℝ} {s : Set ℝ} {Dsq p : ℝ → ℝ} {o : ℝ → ℂ}
    {e : ℝ → ℝ} {u : ℝ → SixState} {dx : ℂ} {df dDsq dp : ℝ} {doff : ℂ} {de : ℝ} {du : SixState}
    (hn : 1 ≤ n) (hk : 0 ≤ κ) (ht : t ∈ Set.Ioc (0:ℝ) 1) (h0 : Dsq t ≠ 0)
    (hx : HasDerivWithinAt (path n l) dx s t) (hf : HasDerivWithinAt (weight n l) df s t)
    (hD : HasDerivWithinAt Dsq dDsq s t) (hp : HasDerivWithinAt p dp s t)
    (ho : HasDerivWithinAt o doff s t) (he : HasDerivWithinAt e de s t)
    (hu : HasDerivWithinAt u du s t) :
    HasDerivWithinAt (fun r => form n l κ c r (Dsq r) (p r) (o r) (e r) (u r))
      (formRate n l κ c t (Dsq t) (p t) (o t) (e t) (u t) dx df dDsq dp doff de du) s t := by
  let N := fun r => waveN n l (path n l r)
  let m := fun r => path n l r * waveV κ c (path n l r)
  let M := fun r => N r + m r
  have hr : 0 < (path n l t).re := (path_re n l t).symm ▸ ht.1
  have hi : 0 ≤ (path n l t).im := path_im ⟨ht.1.le, ht.2⟩
  have hN₀ : N t ≠ 0 := by
    simpa [waveV, N] using
      Complex.slitPlane_ne_zero (slit (l := l) (c := c) hn (le_refl 0) hr hi)
  have hslit : M t ∈ Complex.slitPlane := slit hn hk hr hi
  have hM₀ := Complex.slitPlane_ne_zero hslit
  have hN : HasDerivWithinAt N ((l:ℂ)^2 * dx) s t :=
    (hx.const_mul ((l:ℂ)^2)).const_add ((n:ℂ)^2)
  have hV := ((hx.const_sub 1).sub_const (c:ℂ)).const_mul (Complex.I * κ)
  have hm := hx.fun_mul hV
  have hM := hN.fun_add hm
  have hγ : HasDerivWithinAt (fun r => (n:ℂ)^2 / N r)
      (-((n:ℂ)^2 * ((l:ℂ)^2 * dx)) / (N t)^2) s t := by
    simpa only [zero_mul, zero_sub] using
      (hasDerivWithinAt_const t s ((n:ℂ)^2)).fun_div hN hN₀
  have hb := (hx.const_mul (4*Complex.I*κ)).fun_mul hγ
  have hS := Complex.hasDerivAt_sqrt hslit
  rw [neg_div, one_div, Complex.cpow_neg] at hS
  have hS₀ : Complex.sqrt (M t) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hM₀)
  have hμ := (hS.comp_hasDerivWithinAt t hM).inv hS₀
  have hD' : HasDerivWithinAt (fun r => 100 / Dsq r) (-(100*dDsq) / Dsq t ^ 2) s t := by
    simpa only [zero_mul, zero_sub] using (hasDerivWithinAt_const t s (100:ℝ)).fun_div hD h0
  exact hasEvaluate κ hf hD' hp ho he (hm.fun_div hM hM₀) (hb.fun_div hM hM₀)
    (hx.fun_div hM hM₀) hμ hu

end Pipeflow.Contour
