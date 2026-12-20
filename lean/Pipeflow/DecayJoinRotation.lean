/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinWork
import Pipeflow.ModalExistPull
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Infinitesimal rotations for weak derivatives on the disc -/

noncomputable section
namespace Pipeflow.DecayWork
open MeasureTheory Complex Modal Set
open scoped ContDiff Topology

variable {f g : DiscScalar} {i : Fin 2}

lemma test_coord (i : Fin 2) (φ : DiscPoint → ℂ) (v : DiscScalar) :
    test φ (coord i v) = test (fun x => (x i : ℂ) * φ x) v := by
  apply integral_congr_ae
  filter_upwards [coord_ae i v] with x hx
  rw [hx]
  ring

lemma weak_coord (h : DiscD True i f g) (j : Fin 2) :
    DiscD True i (coord j f) (coord j g + (if i = j then (1 : ℂ) else 0) • f) := by
  intro φ hd hk _
  let X := ofRealCLM.comp (ContinuousLinearMap.proj j : DiscPoint →L[ℝ] ℝ)
  let Y := fun x => fderiv ℝ φ x (Pi.single i 1)
  let c := if i = j then (1 : ℂ) else 0
  have he : test (fun x => (x j : ℂ) * φ x) g =
      -test (fun x => 1 * ((x j : ℂ) * Y x) + c * φ x) f := by
    have hφ := h (⇑X * φ) (X.contDiff.mul hd) hk.mul_left (Or.inl trivial)
    change test (⇑X * φ) g = -test (fun x => fderiv ℝ (⇑X * φ) x (Pi.single i 1)) f at hφ
    rw [show (fun x => (x j : ℂ) * φ x) = ⇑X * φ from rfl, hφ]
    congr 2
    funext x
    rw [(X.hasFDerivAt.mul (hd.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp [X, Y, c, Pi.single_apply, eq_comm, mul_comm]
    split <;> simp_all
  change test φ (coord j g + c • f) = -test Y (coord j f)
  rw [test_add hd.continuous, test_smul, test_coord, he, test_coord,
    test_sum_left (φ := fun x => (x j : ℂ) * Y x) ((show Continuous (fun x : DiscPoint => (x j : ℂ)) by fun_prop).mul
      (dcont hd _)) hd.continuous]
  ring

private def tangent (x : DiscPoint) : DiscPoint := ![x 1, -x 0]

private lemma turn (x : DiscPoint) (t : ℝ) :
    HasDerivAt (fun s => rotate (-s) x) (tangent (rotate (-t) x)) t := by
  have hc := (hasDerivAt_id' t).neg.cos
  have hs := (hasDerivAt_id' t).neg.sin
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [rotate, tangent] using (hc.mul_const (x 0)).fun_sub (hs.mul_const (x 1))
  · simpa [rotate, tangent, sub_eq_add_neg, add_comm] using
      (hs.mul_const (x 0)).fun_add (hc.mul_const (x 1))

private lemma turn_test {φ : DiscPoint → ℂ} (hd : ContDiff ℝ ∞ φ) (f : DiscScalar) :
    HasDerivAt (fun t => test (φ ∘ rotate (-t)) f)
      (test (fun x => fderiv ℝ φ x (tangent x)) f) 0 := by
  let Y := fun x => fderiv ℝ φ x (tangent x)
  have ct : Continuous tangent := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [tangent] <;> fun_prop
  have cy : Continuous Y := (hd.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk ct)
  have hK := Metric.isCompact_of_isClosed_isBounded isClosed_closure discBounded.closure
  obtain ⟨C,hC⟩ := (hK.image cy).isBounded.exists_norm_le
  let F := fun (t : ℝ) (x : DiscPoint) => φ (rotate (-t) x) * f x
  let G := fun (t : ℝ) (x : DiscPoint) => Y (rotate (-t) x) * f x
  have meas (ψ : DiscPoint → ℂ) (hψ : Continuous ψ) (t : ℝ) :
      Integrable (fun x => ψ (rotate (-t) x) * f x) discMeasure :=
    (onDisc (hψ.comp (rotSmooth (-t)).continuous)).integrable_mul (Lp.memLp f)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := discMeasure) (x₀ := 0)
    (F := F) (F' := G) (bound := fun x => C * ‖f x‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (meas φ hd.continuous t).aestronglyMeasurable)
    (meas φ hd.continuous 0) (meas Y cy 0).aestronglyMeasurable
    (Graph.inDisc.mono fun x hx t _ => by
      dsimp only [G]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hC _ ⟨_,subset_closure ((rotMem (-t) x).mpr hx),rfl⟩) (norm_nonneg _))
    (((Lp.memLp f).integrable (by norm_num)).norm.const_mul _)
    (Filter.Eventually.of_forall fun x t _ =>
      (((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (turn x t))).mul_const (f x))
  have h₀ : rotate (-(0 : ℝ)) = id := by
    ext x i
    fin_cases i <;> simp [rotate]
  simpa only [F, G, Y, test, Function.comp_apply, h₀, id_eq] using h.2

/-- The infinitesimal angular derivative of a scalar of order n. -/
lemma angular_deriv {n : ℤ} (h : f ∈ Graph.angular n) {d : Fin 2 → DiscScalar}
    (hd : ∀ i, DiscD True i f (d i)) :
    coord 0 (d 1) - coord 1 (d 0) = (I * n) • f := by
  apply sub_eq_zero.mp
  apply test_detect
  intro φ hφ hk _
  have hc : HasDerivAt (fun t => test (φ ∘ rotate (-t)) f) (I * n * test φ f) 0 := by
    have e : (fun t => test (φ ∘ rotate (-t)) f) = fun t => chi n t * test φ f := by
      funext t
      rw [← test_pull, Graph.mem_angular.mp h t, test_smul]
    rw [e]
    simpa [chi] using
      (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (I * n)).cexp.mul_const (test φ f))
  have he := (turn_test hφ f).unique hc
  let Y (i : Fin 2) := fun x => fderiv ℝ φ x (Pi.single i 1)
  have hw (i j : Fin 2) (hne : i ≠ j) : test φ (coord j (d i)) = -test (Y i) (coord j f) := by
    have e := weak_coord (hd i) j φ hφ hk (Or.inl trivial)
    simp only [if_neg hne, zero_smul, add_zero] at e
    exact e
  have e : (fun x => fderiv ℝ φ x (tangent x)) =
      fun x => 1 * ((x 1 : ℂ) * Y 0 x) + (-1) * ((x 0 : ℂ) * Y 1 x) := by
    funext x
    rw [expand_dir]
    simp [tangent, Y]
  rw [e, test_sum_left (φ := fun x => (x 1 : ℂ) * Y 0 x) (ψ := fun x => (x 0 : ℂ) * Y 1 x)
    ((show Continuous (fun x : DiscPoint => (x 1 : ℂ)) by fun_prop).mul
    (dcont hφ _)) ((show Continuous (fun x : DiscPoint => (x 0 : ℂ)) by fun_prop).mul
    (dcont hφ _))] at he
  have sub (v w : DiscScalar) : test φ (v-w) = test φ v - test φ w := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ w, test_add hφ.continuous, test_smul]
    ring
  rw [sub, sub, test_smul, hw 1 0 (by decide), hw 0 1 (by decide), test_coord, test_coord]
  linear_combination he

end Pipeflow.DecayWork
