/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.PipeStokesTranslate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Differences of locally defined pressure gradients -/

noncomputable section
namespace Pipeflow.Stokes
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

lemma coordinate_lp (g : Line) (i : Fin 3) :
    MemLp (fun x => g x i) 2 Pipe.infinite.μ :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) i).comp_memLp g

private lemma shifted_test {φ : Point → ℂ} (hφ : Test .infinite φ) (s : ℝ) :
    Test .infinite (φ ∘ shift s) := by
  constructor
  · exact hφ.1.comp (contDiff_id.add contDiff_const)
  · have hc : IsCompact (shift s ⁻¹' tsupport φ) :=
      (Homeomorph.addRight (s • axis)).isCompact_preimage.mpr hφ.2
    exact hc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage φ (shift s).continuous)

private lemma shift_deriv {φ : Point → ℂ} (hφ : Test .infinite φ)
    (g : Line) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, φ (shift s x) * g x i ∂Pipe.infinite.μ)
      (∫ x, partialD 2 φ (shift t x) * g x i ∂Pipe.infinite.μ) t := by
  letI : IsLocallyFiniteMeasure Pipe.infinite.μ :=
    inferInstanceAs (IsLocallyFiniteMeasure (volume.restrict pipe))
  let F (s : ℝ) (x : Point) := φ (shift s x) * g x i
  let F' (s : ℝ) (x : Point) := partialD 2 φ (shift s x) * g x i
  let I := Icc (t-1) (t+1)
  let K := (fun p : Point × ℝ => p.1 - p.2 • axis) '' (tsupport (partialD 2 φ) ×ˢ I)
  have hd := diff_test hφ 2
  have hs : HasCompactSupport (partialD 2 φ) := hd.2
  have hc : IsCompact K := ((show IsCompact _ from hs).prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hd.1.continuous
  let B := K.indicator (fun x => M * ‖g x i‖)
  have hi := (coordinate_lp g i).locallyIntegrable (by norm_num)
  have hb : Integrable B Pipe.infinite.μ := (integrable_indicator_iff hc.measurableSet).mpr
    (((hi.integrableOn_isCompact hc).norm).const_mul M)
  have hF (s : ℝ) : Integrable (F s) Pipe.infinite.μ :=
    hi.integrable_smul_left_of_hasCompactSupport (shifted_test hφ s).1.continuous
      (shifted_test hφ s).2
  have hF' : Integrable (F' t) Pipe.infinite.μ :=
    hi.integrable_smul_left_of_hasCompactSupport (shifted_test hd t).1.continuous
      (shifted_test hd t).2
  have hm : ∀ᵐ x ∂Pipe.infinite.μ, ∀ s ∈ I, ‖F' s x‖ ≤ B x := by
    refine Eventually.of_forall fun x s hs' => ?_
    by_cases hx : x ∈ K
    · unfold B F'
      rw [norm_mul, indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · have hz : shift s x ∉ tsupport (partialD 2 φ) := by
        intro h
        exact hx ⟨(shift s x,s),⟨h,hs'⟩,by simp [shift]⟩
      simp [F',B,indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hz]
  have hdiff : ∀ᵐ x ∂Pipe.infinite.μ, ∀ s ∈ I, HasDerivAt (F · x) (F' s x) s := by
    refine Eventually.of_forall fun x s _ => ?_
    have hv : HasDerivAt (fun t : ℝ => shift t x) axis s := by
      simpa [shift] using ((hasDerivAt_id' s).smul_const axis).const_add x
    exact (((hφ.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hv).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (show I ∈ 𝓝 t from Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) (hF t)
    hF'.aestronglyMeasurable hm hb hdiff).2

private lemma mixed {φ : Point → ℂ} (hφ : Test .infinite φ) (i j : Fin 3) :
    partialD i (partialD j φ) = partialD j (partialD i φ) := by
  funext x
  have hd := ((hφ.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  unfold partialD
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hφ.1.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    (Pi.single i 1) (Pi.single j 1)

private lemma curl {g : Line} {p : Point → ℂ}
    (hg : ∀ φ, Test .infinite φ → tsupport φ ⊆ pipe → ∀ i : Fin 3,
      (∫ x, φ x * g x i ∂Pipe.infinite.μ) =
        -∫ x, partialD i φ x * p x ∂Pipe.infinite.μ)
    {φ : Point → ℂ} (hφ : Test .infinite φ) (hs : tsupport φ ⊆ pipe) (s : ℝ) (i : Fin 3) :
    (∫ x, partialD 2 φ (shift s x) * g x i ∂Pipe.infinite.μ) =
      ∫ x, partialD i φ x * moved g s x 2 ∂Pipe.infinite.μ := by
  have h (j k : Fin 3) :
      (∫ x, partialD j φ (shift s x) * g x k ∂Pipe.infinite.μ) =
      -∫ x, partialD k (partialD j (φ ∘ shift s)) x * p x ∂Pipe.infinite.μ := by
    have ht : tsupport (partialD j (φ ∘ shift s)) ⊆ pipe := by
      refine (tsupport_fderiv_apply_subset ℝ _).trans ?_
      intro x hx
      exact (shift_mem s x).mp (hs (tsupport_comp_subset_preimage φ (shift s).continuous hx))
    rw [← hg _ (diff_test (shifted_test hφ s) j) ht k]
    simp only [partialD, Function.comp_def, shift, ContinuousMap.coe_mk, fderiv_comp_add_right]
  rw [pairing_moved, h, h, mixed (shifted_test hφ s) i 2]

/-- For a locally defined pressure the difference of two translates has
a global L² potential. It is the integral of the axial component along
the translating segment. No global integrability of the pressure occurs. -/
theorem global_difference {g : Line} {p : Point → ℂ}
    (hg : ∀ φ, Test .infinite φ → tsupport φ ⊆ pipe → ∀ i : Fin 3,
      (∫ x, φ x * g x i ∂Pipe.infinite.μ) =
        -∫ x, partialD i φ x * p x ∂Pipe.infinite.μ) :
    Gradient (g - moved g 1) := by
  let w := ∫ t in (0:ℝ)..1, moved g t
  have hw := coordinate_lp w 2
  refine ⟨hw.toLp _,fun φ hφ hs i => ?_⟩
  obtain ⟨T,hT⟩ := pairing hφ i
  obtain ⟨U,hU⟩ := pairing (diff_test hφ i) 2
  have hder (s : ℝ) : HasDerivAt (fun t => T (moved g t)) (U (moved g s)) s := by
    simp_rw [hT, pairing_moved φ, hU, ← curl hg hφ hs]
    exact shift_deriv hφ g i s
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder t) ((U.continuous.comp (moved_continuous g)).intervalIntegrable 0 1)
  rw [U.intervalIntegral_comp_comm ((moved_continuous g).intervalIntegrable 0 1),
    moved_zero] at he
  have ht : T (g - moved g 1) = -U w := by rw [map_sub, show U w = _ from he, neg_sub]
  rw [← hT, ht, hU]
  congr 1
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx]

end Pipeflow.Stokes
