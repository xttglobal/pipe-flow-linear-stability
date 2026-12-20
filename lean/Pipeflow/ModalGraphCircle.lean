/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Persistence for a compact affine pencil

It suffices to bound the inverse times the change in the central value.
This avoids choosing eigenvectors continuously through a multiple root.
-/

namespace Pipeflow
open Filter Set Metric
open scoped Topology Ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- For compact maps the fixed point equation detects every failure of invertibility. -/
theorem compact_fixed_iff {T : E →L[ℂ] E} (hT : IsCompactOperator T) :
    (∃ x, x ≠ 0 ∧ T x = x) ↔ ¬IsUnit (1 - T) := by
  have h := hT.hasEigenvalue_iff_mem_spectrum (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [spectrum.mem_iff, map_one] at h
  rw [← h]
  constructor
  · rintro ⟨x, hx, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using he), hx⟩
  · intro he
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    exact ⟨x, hx.2, by simpa using hx.apply_eq_smul⟩

/-- A pencil which is invertible on the circle but singular at its centre
has a singular point in the closed disc after every small perturbation. -/
theorem persistCircle {B : ℝ → ℂ → E →L[ℂ] E} {r ρ : ℝ} {s : ℂ}
    (hc : Continuous (fun q : ℝ × ℂ => B q.1 q.2))
    (hd : ∀ t, Differentiable ℂ (B t))
    (hs : ¬ IsUnit (B r s)) (hρ : 0 < ρ)
    (hb : ∀ z ∈ sphere s ρ, IsUnit (B r z)) :
    ∀ᶠ t in 𝓝 r, ∃ z ∈ closedBall s ρ, ¬ IsUnit (B t z) := by
  let F (t : ℝ) (z : ℂ) := (B t z)⁻¹ʳ * (B t s - B r s)
  have hsmall : ∀ᶠ t in 𝓝 r, ∀ z ∈ sphere s ρ, ‖F t z‖ < 1/2 := by
    apply (isCompact_sphere s ρ).eventually_forall_of_forall_eventually
    intro z hz
    have hF : ContinuousAt (fun q : ℝ × ℂ => F q.1 q.2) (r, z) := by
      have hi := (differentiableAt_inverse (𝕜 := ℂ) (hb z hz)).continuousAt
      have h₁ : Continuous (fun q : ℝ × ℂ => B q.1 s) :=
        hc.comp (continuous_fst.prodMk continuous_const)
      exact (hi.comp (x := (r,z)) hc.continuousAt).mul
        (h₁.continuousAt.sub continuousAt_const)
    exact hF.norm.eventually (gt_mem_nhds (by simp [F]))
  filter_upwards [hsmall] with t ht
  by_contra! h
  have hf : DifferentiableOn ℂ (F t) (closedBall s ρ) :=
    ((hd t).differentiableOn.inverse h).mul_const _
  have hbound : ‖F t s‖ ≤ 1/2 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hf.diffContOnCl_ball Subset.rfl)
      (fun z hz => (ht z (frontier_ball_subset_sphere hz)).le)
      (subset_closure (mem_ball_self hρ))
  have ht' := h s (mem_closedBall_self hρ.le)
  have hu : IsUnit (1 - F t s) :=
    (Units.oneSub (F t s) (hbound.trans_lt (by norm_num))).isUnit
  apply hs
  have he : B t s * (1 - F t s) = B r s := by
    simp only [F, mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ ht', one_mul,
      sub_sub_cancel]
  exact he ▸ ht'.mul hu

/-- The spectrum-countability input is Walter Rudin, *Functional Analysis*,
second edition, Theorem 4.25(c). The shift converts a singular pencil
value into a reciprocal eigenvalue of one fixed compact operator. -/
theorem pencilCircle
    (hcount : ∀ T : E →L[ℂ] E, IsCompactOperator T → (spectrum ℂ T).Countable)
    {K L : E →L[ℂ] E} (hK : IsCompactOperator K) (hL : IsCompactOperator L)
    {w s : ℂ} (hw : IsUnit (1 - (K + w • L))) (hs : 0 < s.re) :
    ∃ ρ ∈ Ioo 0 s.re, ∀ z ∈ sphere s ρ, IsUnit (1 - (K + z • L)) := by
  let A := 1 - (K + w • L)
  let T := A⁻¹ʳ * L
  have hT : IsCompactOperator T := hL.clm_comp A⁻¹ʳ
  have hbad : ∀ z : ℂ, ¬ IsUnit (1 - (K + z • L)) → (z - w)⁻¹ ∈ spectrum ℂ T := by
    intro z hz
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
    obtain ⟨x, hx, he⟩ := (compact_fixed_iff (hK.add (hL.smul z))).mpr hz
    have he' : A x = (z - w) • L x := by
      change K x + z • L x = x at he
      change x - (K x + w • L x) = _
      exact (congrArg (· - (K x + w • L x)) he.symm).trans (by
        rw [add_sub_add_left_eq_sub, sub_smul])
    have hTx : T x = (z - w)⁻¹ • x := by
      have he'' := congrArg (fun U : E →L[ℂ] E => U x) (Ring.inverse_mul_cancel A hw)
      change A⁻¹ʳ (A x) = x at he''
      rw [he', map_smul] at he''
      exact (eq_inv_smul_iff₀ hzw).mpr he''
    exact (hT.hasEigenvalue_iff_mem_spectrum (inv_ne_zero hzw)).mp
      (Module.End.hasEigenvalue_of_hasEigenvector (x := x)
        ⟨Module.End.mem_eigenspace_iff.mpr hTx, hx⟩)
  have hcnt := (hcount T hT).image (fun μ : ℂ => dist (μ⁻¹ + w) s)
  obtain ⟨ρ, hρ, hgood⟩ := (hcnt.dense_compl ℝ).inter_open_nonempty
    (Ioo 0 s.re) isOpen_Ioo (nonempty_Ioo.mpr hs)
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  by_contra h
  exact hgood ⟨_, hbad z h, by simp [mem_sphere.mp hz]⟩

end Pipeflow
