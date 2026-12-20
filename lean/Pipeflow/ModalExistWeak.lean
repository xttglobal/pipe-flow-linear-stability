/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistForce
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Complex
open scoped ContDiff

theorem discBounded : Bornology.IsBounded unitDisc := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
  exact (Real.norm_eq_abs _).trans_le (xy_bound hx i)

theorem discFinite : IsFiniteMeasure discMeasure :=
  isFiniteMeasure_restrict.mpr discBounded.measure_lt_top.ne

theorem onDisc {g : DiscPoint → ℂ} (hg : Continuous g) : MemLp g 2 discMeasure := by
  haveI := discFinite
  have hK := Metric.isCompact_of_isClosed_isBounded isClosed_closure discBounded.closure
  obtain ⟨b, hb⟩ := (hK.image hg).isBounded.exists_norm_le
  apply MemLp.of_bound hg.aestronglyMeasurable b
  filter_upwards [ae_restrict_mem discOpen.measurableSet] with x hx
  exact hb _ ⟨x, subset_closure hx, rfl⟩

def test (φ : DiscPoint → ℂ) (f : DiscScalar) : ℂ :=
  ∫ x, φ x * f x ∂discMeasure

theorem test_smul (φ : DiscPoint → ℂ) (z : ℂ) (f : DiscScalar) :
    test φ (z • f) = z * test φ f := by
  unfold test
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul z f] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem test_add {φ : DiscPoint → ℂ} (hc : Continuous φ) (f g : DiscScalar) :
    test φ (f + g) = test φ f + test φ g := by
  unfold test
  refine (integral_congr_ae ?_).trans (integral_add ((onDisc hc).integrable_mul (Lp.memLp f))
    ((onDisc hc).integrable_mul (Lp.memLp g)))
  filter_upwards [Lp.coeFn_add f g] with x hx
  exact (congrArg (φ x * ·) hx).trans (mul_add _ _ _)

theorem test_zero (φ : DiscPoint → ℂ) : test φ 0 = 0 := by
  unfold test
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℂ 2 discMeasure] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

theorem test_sum_left {φ ψ : DiscPoint → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (c d : ℂ) (f : DiscScalar) :
    test (fun x => c * φ x + d * ψ x) f = c * test φ f + d * test ψ f := by
  unfold test
  rw [← integral_const_mul, ← integral_const_mul]
  refine (integral_congr_ae ?_).trans (integral_add
    (((onDisc hφ).integrable_mul (Lp.memLp f)).const_mul c)
    (((onDisc hψ).integrable_mul (Lp.memLp f)).const_mul d))
  exact Filter.Eventually.of_forall fun x => by simp only; ring

theorem dcont {φ : DiscPoint → ℂ} (hφ : ContDiff ℝ ∞ φ) (v : DiscPoint) :
    Continuous (fun x => fderiv ℝ φ x v) :=
  (hφ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

theorem weak_smul {wall i f g} (h : DiscD wall i f g) (z : ℂ) :
    DiscD wall i (z • f) (z • g) := by
  intro φ hφ hK hs
  change test φ (z • g) = -test (fun x => fderiv ℝ φ x (Pi.single i 1)) (z • f)
  rw [test_smul, test_smul, ← mul_neg]
  exact congrArg (z * ·) (h φ hφ hK hs)

theorem weak_add {wall i f g u v} (h : DiscD wall i f g) (k : DiscD wall i u v) :
    DiscD wall i (f + u) (g + v) := by
  intro φ hφ hK hs
  change test φ (g + v) = -test (fun x => fderiv ℝ φ x (Pi.single i 1)) (f + u)
  rw [test_add hφ.continuous, test_add (dcont hφ _), neg_add]
  exact congrArg₂ (· + ·) (h φ hφ hK hs) (k φ hφ hK hs)

theorem weak_sub {wall i f g u v} (h : DiscD wall i f g) (k : DiscD wall i u v) :
    DiscD wall i (f - u) (g - v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using weak_add h (weak_smul k (-1))

theorem test_detect {g : DiscScalar} (h : ∀ φ : DiscPoint → ℂ, ContDiff ℝ ∞ φ →
    HasCompactSupport φ → tsupport φ ⊆ unitDisc → test φ g = 0) : g = 0 := by
  haveI := discFinite
  have hi := (Lp.memLp g).integrable (by norm_num)
  have hz := discOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hi.locallyIntegrable.locallyIntegrableOn unitDisc)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hr : ∀ᵐ x ∂discMeasure, x ∈ unitDisc → g x = 0 := by
    apply hz
    intro φ hd hc hs
    have e := h (Complex.ofReal ∘ φ) (ofRealCLM.contDiff.comp hd)
      (hc.comp_left ofReal_zero) ((tsupport_comp_subset ofReal_zero φ).trans hs)
    simpa only [test, Function.comp_apply, Complex.real_smul] using e
  filter_upwards [hr, ae_restrict_mem discOpen.measurableSet] with x hx hy using hx hy

theorem weak_zero {wall i g} (h : DiscD wall i 0 g) : g = 0 := by
  apply test_detect
  intro φ hd hc hs
  exact (h φ hd hc (.inr hs)).trans ((congrArg Neg.neg (test_zero _)).trans neg_zero)

end Pipeflow.Modal
