/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphDomain
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Abel

/-! # The planar Stokes and axial Poisson block

For the axisymmetric mode only, add a constant to the divergence to record
the missing constant pressure. We use the unnormalized integral throughout.
-/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Set Complex
open scoped ContDiff

def oneField : DiscScalar := (memLp_const (μ := discMeasure) (p := 2) (1 : ℂ)).toLp _

lemma one_ae : ⇑oneField =ᵐ[discMeasure] fun _ => (1 : ℂ) :=
  (memLp_const (μ := discMeasure) (p := 2) (1 : ℂ)).coeFn_toLp

lemma weak_one (i : Fin 2) : DiscD False i oneField 0 := by
  intro φ hd hk hs
  let v : DiscPoint := Pi.single i 1
  have hφ := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hk
  have hD := ((hd.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
    (continuous_const (y := v))).integrable_of_hasCompactSupport (μ := volume) (hk.fderiv_apply ℝ v)
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := φ) (g := fun _ => (1 : ℂ)) (v := v)
    (by simpa using hD) (by simp) (by simpa using hφ)
    (fun x _ => hd.differentiable (by simp) x) (fun _ _ => differentiableAt_const _)
  have hzero : (∫ x, φ x * (0 : DiscScalar) x ∂discMeasure) = 0 := by
    rw [← integral_zero DiscPoint ℂ (μ := discMeasure)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℂ 2 discMeasure] with x hx
    exact (congrArg (φ x * ·) hx).trans (mul_zero _)
  rw [hzero]
  have eq : (∫ x, fderiv ℝ φ x v * oneField x ∂discMeasure) = ∫ x, fderiv ℝ φ x v := by
    refine (integral_congr_ae (g := fun x => fderiv ℝ φ x v) ?_).trans ?_
    · filter_upwards [one_ae] with x hx using by simp [hx]
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have ht : x ∉ tsupport (fun y => fderiv ℝ φ y v) := fun hx' =>
        hx ((hs.resolve_left id) (tsupport_fderiv_apply_subset ℝ v hx'))
      exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y v) ht
  rw [eq]
  simpa using hi

def correction (n : ℤ) : DiscScalar →L[ℂ] DiscScalar :=
  if n = 0 then (innerSL ℂ oneField).smulRight oneField else 0

lemma corr_mode (n : ℤ) (p : DiscScalar) : correction n p ∈ angular n := by
  by_cases h : n = 0
  · subst n
    rw [correction, if_pos rfl, ContinuousLinearMap.smulRight_apply]
    apply Submodule.smul_mem
    rw [← angular_iff one_ae]
    simp [Angular]
  · simp [correction, h]

lemma corr_weak (n : ℤ) (p : DiscScalar) (i : Fin 2) :
    DiscD False i (correction n p) 0 := by
  by_cases h : n = 0
  · rw [correction, if_pos h, ContinuousLinearMap.smulRight_apply]
    simpa using weak_smul (innerSL ℂ oneField p) (weak_one i)
  · simpa [correction, h] using (weak_zero (w := False) (i := i))

abbrev Grad := Fin 2 → DiscScalar

def planar : Grad →L[ℂ] DiscVector :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0]

def principal (n : ℤ) : domain n →L[ℂ] Data where
  toFun x := (planar (dp x) - (ddu x 0 0 + ddu x 1 1),
    du x 0 0 + du x 1 1 + correction n (prs x), fun i => ddu x 0 i 0 + ddu x 1 i 1)
  map_add' x y := by
    simp only [dp, ddu, du, prs, Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      map_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp
      abel
    · dsimp
      abel
    · funext i
      exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    simp only [RingHom.id_apply, dp, ddu, du, prs, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, map_smul, Prod.smul_mk, smul_add, smul_sub]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    exact (smul_add _ _ _).symm
  cont := by unfold dp ddu du prs; fun_prop

/-- A linear solution operator is automatically bounded by the closed graph
theorem. Only existence and uniqueness on the indicated data are needed. -/
lemma inverse_on {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F)
    (Y : Submodule ℂ F) [CompleteSpace Y] (h : ∀ y : Y, ∃! x : E, P x = y) :
    ∃ S : Y →L[ℂ] E, ∀ (y : Y) (x : E), S y = x ↔ P x = y := by
  choose S hS hu using h
  let T : Y →ₗ[ℂ] E := {
    toFun := S
    map_add' := fun y z => (hu (y + z) _ ((map_add P _ _).trans (congrArg₂ (· + ·) (hS y) (hS z)))).symm
    map_smul' := fun c y => (hu (c • y) _ ((map_smul P c (S y)).trans (congrArg (c • ·) (hS y)))).symm }
  have he : (T.graph : Set (Y × E)) = {p | P p.2 = p.1} := by
    ext p
    change p.2 = S p.1 ↔ P p.2 = p.1
    exact ⟨fun hh => by rw [hh, hS], fun hh => hu _ _ hh⟩
  have hc : IsClosed (T.graph : Set (Y × E)) := by
    rw [he]
    exact isClosed_eq (P.continuous.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)
  exact ⟨⟨T, T.continuous_of_isClosed_graph hc⟩, fun y x =>
    ⟨fun hh => by rw [← hh]; exact hS y, fun hh => (hu y x hh).symm⟩⟩

end Pipeflow.Graph

