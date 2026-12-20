/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistWeak

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Complex
open scoped ContDiff

def rotCLM (t : ℝ) : DiscPoint →L[ℝ] DiscPoint :=
  ⟨rotLin t, (rotLin t).continuous_of_finiteDimensional⟩

theorem rotSmooth (t : ℝ) : ContDiff ℝ ∞ (rotate t) := by
  rw [show rotate t = ⇑(rotCLM t) from (funext (rotLin_apply t)).symm]
  exact (rotCLM t).contDiff

def rotHomeo (t : ℝ) : DiscPoint ≃ₜ DiscPoint where
  toFun := rotate t
  invFun := rotate (-t)
  left_inv := rotNeg t
  right_inv := fun x => by simpa using rotNeg (-t) x
  continuous_toFun := (rotSmooth t).continuous
  continuous_invFun := (rotSmooth (-t)).continuous

theorem test_pull (φ : DiscPoint → ℂ) (t : ℝ) (f : DiscScalar) :
    test φ (pull t f) = test (φ ∘ rotate (-t)) f := by
  unfold test
  rw [← (rotMP t).integral_comp (rotHomeo t).toMeasurableEquiv.measurableEmbedding
    (fun x => (φ ∘ rotate (-t)) x * f x)]
  apply integral_congr_ae
  filter_upwards [pull_ae t f] with x hx
  simp only [hx, Function.comp_apply, rotNeg]

theorem deriv_pull (t : ℝ) {φ : DiscPoint → ℂ} (hd : ContDiff ℝ ∞ φ)
    (x v : DiscPoint) :
    fderiv ℝ (φ ∘ rotate (-t)) x (rotate t v) = fderiv ℝ φ (rotate (-t) x) v := by
  rw [fderiv_comp x (hd.differentiable (by simp) _) ((rotSmooth (-t)).differentiable (by simp) _)]
  have hr : fderiv ℝ (rotate (-t)) x = rotCLM (-t) := by
    rw [show rotate (-t) = ⇑(rotCLM (-t)) from (funext (rotLin_apply (-t))).symm]
    exact (rotCLM (-t)).hasFDerivAt.fderiv
  rw [hr, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ _ (rotLin (-t) _) = _
  rw [rotLin_apply, rotNeg]

theorem expand_dir (L : DiscPoint →L[ℝ] ℂ) (w : DiscPoint) :
    L w = (w 0 : ℂ) * L (Pi.single 0 1) + (w 1 : ℂ) * L (Pi.single 1 1) := by
  have decomp : w 0 • (Pi.single 0 1 : DiscPoint) + w 1 • (Pi.single 1 1 : DiscPoint) = w := by
    ext i
    fin_cases i <;> simp
  calc
    _ = L (w 0 • (Pi.single 0 1 : DiscPoint) + w 1 • (Pi.single 1 1 : DiscPoint)) :=
      congrArg L decomp.symm
    _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem weak_pull {wall f g h} (h₀ : DiscD wall 0 f g) (h₁ : DiscD wall 1 f h)
    (t : ℝ) (i : Fin 2) :
    let w := rotate t (Pi.single i 1)
    DiscD wall i (pull t f) ((w 0 : ℂ) • pull t g + (w 1 : ℂ) • pull t h) := by
  intro w φ hd hc hs
  let ψ := φ ∘ rotate (-t)
  have hψ := hd.comp (rotSmooth (-t))
  have hk : HasCompactSupport ψ := hc.comp_homeomorph (rotHomeo (-t))
  have hu : wall ∨ tsupport ψ ⊆ unitDisc := by
    refine hs.imp_right fun he => ?_
    change tsupport (φ ∘ (rotHomeo (-t))) ⊆ unitDisc
    rw [tsupport_comp_eq_preimage]
    exact fun x hx => (rotMem (-t) x).mp (he hx)
  let d (j : Fin 2) := fun x => fderiv ℝ ψ x (Pi.single j 1)
  have e₀ : test ψ g = -test (d 0) f := h₀ ψ hψ hk hu
  have e₁ : test ψ h = -test (d 1) f := h₁ ψ hψ hk hu
  have eq : (fun x => fderiv ℝ φ x (Pi.single i 1)) ∘ rotate (-t) =
      fun x => (w 0 : ℂ) * d 0 x + (w 1 : ℂ) * d 1 x := by
    funext x
    exact (deriv_pull t hd x (Pi.single i 1)).symm.trans (expand_dir _ w)
  change test φ ((w 0 : ℂ) • pull t g + (w 1 : ℂ) • pull t h) =
    -test (fun x => fderiv ℝ φ x (Pi.single i 1)) (pull t f)
  rw [test_add hd.continuous, test_smul, test_smul, test_pull, test_pull, test_pull, eq,
    test_sum_left (dcont hψ _) (dcont hψ _), e₀, e₁]
  ring

theorem weak_pull_zero {wall f g h} (h₀ : DiscD wall 0 f g) (h₁ : DiscD wall 1 f h)
    (t : ℝ) : DiscD wall 0 (pull t f) (C t • pull t g + D t • pull t h) := by
  simpa [rotate, Pi.single_apply, C, D] using weak_pull h₀ h₁ t 0

theorem weak_pull_one {wall f g h} (h₀ : DiscD wall 0 f g) (h₁ : DiscD wall 1 f h)
    (t : ℝ) : DiscD wall 1 (pull t f) (C t • pull t h - D t • pull t g) := by
  simpa [rotate, Pi.single_apply, C, D, sub_eq_add_neg, add_comm] using weak_pull h₀ h₁ t 1

end Pipeflow.Modal
