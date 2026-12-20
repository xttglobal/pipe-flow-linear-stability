/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.AxialBase
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Lifting an axial isometry to disc-valued functions -/

noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory

variable {μ ν : Measure ℝ}

private def pureSlice (p : DiscScalar) (a : Lp ℂ 2 μ) : Lp DiscScalar 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℂ p).compLp a

private lemma pureSlice_ae (p : DiscScalar) (a : Lp ℂ 2 μ) :
    ∀ᵐ t ∂μ, pureSlice p a t = a t • p :=
  (ContinuousLinearMap.toSpanSingleton ℂ p).coeFn_compLp a

private lemma coeff_pureSlice (p q : DiscScalar) (a : Lp ℂ 2 μ) :
    coeff q (pureSlice p a) = inner ℂ q p • a := by
  apply Lp.ext
  filter_upwards [coeff_ae q (pureSlice p a), pureSlice_ae p a,
    Lp.coeFn_smul (inner ℂ q p) a] with t h k e
  rw [h, k, inner_smul_right, e, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma inner_pureSlice (p : DiscScalar) (a : Lp ℂ 2 μ) (f : Lp DiscScalar 2 μ) :
    inner ℂ (pureSlice p a) f = inner ℂ a (coeff p f) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pureSlice_ae p a, coeff_ae p f] with t h k
  rw [h, k, inner_smul_left, RCLike.inner_apply']

private lemma pureSlice_indicator (p : DiscScalar) {s : Set ℝ} (hs : MeasurableSet s)
    (hμ : μ s ≠ ⊤) :
    pureSlice p (indicatorConstLp 2 hs hμ (1 : ℂ)) = indicatorConstLp 2 hs hμ p := by
  apply Lp.ext
  filter_upwards [pureSlice_ae p (indicatorConstLp 2 hs hμ (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ) (c := (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ) (c := p)] with t ht ha hp
  rw [ht, ha, hp]
  by_cases h : t ∈ s <;> simp [h]

variable (U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν)

private def matchesCoeff (x : Lp DiscScalar 2 μ × Lp DiscScalar 2 ν) : Prop :=
  ∀ p : DiscScalar, coeff p x.2 = U (coeff p x.1)

/-- Require the inner product identity against every pair with matching coefficients.
Testing against the pair itself will give the norm identity. -/
private def tensorGraph : Submodule ℂ (Lp DiscScalar 2 μ × Lp DiscScalar 2 ν) where
  carrier := {x | matchesCoeff U x ∧
    ∀ y, matchesCoeff U y → inner ℂ x.1 y.1 = inner ℂ x.2 y.2}
  zero_mem' := by simp [matchesCoeff]
  add_mem' := by
    intro x y hx hy
    constructor
    · intro p
      simp only [Prod.snd_add, Prod.fst_add, map_add, hx.1 p, hy.1 p]
    · intro z hz
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hx.2 z hz, hy.2 z hz]
  smul_mem' := by
    intro c x hx
    constructor
    · intro p
      change coeff p (c • x.2) = U (coeff p (c • x.1))
      rw [map_smul, map_smul, map_smul, hx.1 p]
    · intro z hz
      change inner ℂ (c • x.1) z.1 = inner ℂ (c • x.2) z.2
      rw [inner_smul_left, inner_smul_left, hx.2 z hz]

private lemma tensorGraph_closed :
    IsClosed (tensorGraph U : Set (Lp DiscScalar 2 μ × Lp DiscScalar 2 ν)) := by
  change IsClosed {x : Lp DiscScalar 2 μ × Lp DiscScalar 2 ν | matchesCoeff U x ∧
    ∀ y, matchesCoeff U y → inner ℂ x.1 y.1 = inner ℂ x.2 y.2}
  simp only [Set.setOf_and, matchesCoeff, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun p => ?_)
    (isClosed_iInter fun y => isClosed_iInter fun _ => ?_)
  · exact isClosed_eq ((coeff p).continuous.comp continuous_snd)
      (U.continuous.comp ((coeff p).continuous.comp continuous_fst))
  · exact isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)

private lemma pureSlice_graph (p : DiscScalar) (a : Lp ℂ 2 μ) :
    (pureSlice p a, pureSlice p (U a)) ∈ tensorGraph U := by
  constructor
  · intro q
    simp only [coeff_pureSlice, map_smul]
  · intro y hy
    simp only [inner_pureSlice, hy p, U.inner_map_map]

private lemma tensorGraph_norm (x : tensorGraph U) : ‖x.val.1‖ = ‖x.val.2‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x.val.2,
    x.property.2 x.val x.property.1]

private def graphFst : tensorGraph U →ₗᵢ[ℂ] Lp DiscScalar 2 μ where
  toLinearMap := (LinearMap.fst ℂ _ _).comp (tensorGraph U).subtype
  norm_map' := by
    intro x
    change ‖x.val.1‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [tensorGraph_norm U x, max_self]

private def graphSnd : tensorGraph U →ₗᵢ[ℂ] Lp DiscScalar 2 ν where
  toLinearMap := (LinearMap.snd ℂ _ _).comp (tensorGraph U).subtype
  norm_map' := by
    intro x
    change ‖x.val.2‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [tensorGraph_norm U x, max_self]

private lemma graphFst_onto : Function.Surjective (graphFst U) := by
  letI : CompleteSpace (tensorGraph U) := (tensorGraph_closed U).completeSpace_coe
  refine Lp.induction (by norm_num) (fun f => f ∈ Set.range (graphFst U)) ?_ ?_
    (graphFst U).isometry.isClosedEmbedding.isClosed_range
  · intro p s hs hμ
    exact ⟨⟨_, pureSlice_graph U p (indicatorConstLp 2 hs hμ.ne (1 : ℂ))⟩,
      pureSlice_indicator p hs hμ.ne⟩
  · rintro f g hf hg _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x + y, by rw [map_add, hx, hy]⟩

/-- Lift a scalar isometry by acting on each scalar coordinate of a disc-valued function. -/
theorem axialTensor
    {μ ν : Measure ℝ}
    (U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν) :
    ∃ S : Lp DiscScalar 2 μ →ₗᵢ[ℂ] Lp DiscScalar 2 ν,
      ∀ (p : DiscScalar) f, coeff p (S f) = U (coeff p f) := by
  let E := LinearIsometryEquiv.ofSurjective (graphFst U) (graphFst_onto U)
  refine ⟨(graphSnd U).comp E.symm.toLinearIsometry, fun p f => ?_⟩
  have h : coeff p (graphSnd U (E.symm f)) = U (coeff p (E (E.symm f))) :=
    (E.symm f).property.1 p
  rw [E.apply_symm_apply] at h
  exact h

end Pipeflow.FourierPipe
