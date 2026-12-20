/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinFourier
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.Contracting

/-! # Resolvent range for the pipe graph -/

noncomputable section
namespace Pipeflow
open MeasureTheory
open scoped NNReal

private lemma halfFix {H : Type} [NormedAddCommGroup H] [CompleteSpace H]
    (F : H → H) (h : ∀ x y, ‖F x - F y‖ ≤ (1/2:ℝ) * ‖x-y‖) :
    ∃ x, F x = x := by
  have hc : ContractingWith ⟨1/2, by norm_num⟩ F :=
    ⟨by change (1/2:ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact h x y⟩
  exact ⟨_, hc.fixedPoint_isFixedPt⟩

/-- At a sufficiently large real point the two lower order terms
composed with the unperturbed Stokes resolvent form a contraction. -/
private lemma drift_small {R τ k d f : ℝ} (hR : 0 < R) (hτ : 16*(R+1) ≤ τ)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (he : τ*k^2 + d^2/R ≤ k*f) : 4*k + d ≤ 1/2*f := by
  have hp := div_nonneg (sq_nonneg d) hR.le
  have hx : τ*k ≤ f := by
    rcases hk.eq_or_lt with h|h
    · rw [← h, mul_zero]; exact hf
    apply le_of_mul_le_mul_left _ h
    linarith only [hp, he]
  have hs : 16*(R+1)*k ≤ f := (mul_le_mul_of_nonneg_right hτ hk).trans hx
  have hu : 4*k ≤ f/4 := by nlinarith only [hs, mul_nonneg hR.le hk]
  have hv : d ≤ f/4 := by
    apply (sq_le_sq₀ hd (by positivity : 0 ≤ f/4)).mp
    have hw : d^2 ≤ k*f*R := (div_le_iff₀ hR).mp (by
      linarith only [he, mul_nonneg (by linarith : 0 ≤ τ) (sq_nonneg k)])
    have hkr : k*R ≤ f/16 := by linarith only [hs,hk]
    linarith only [hw, mul_le_mul_of_nonneg_right hkr hf]
  linarith only [hu,hv]

/-- Solve the shifted problem using the stationary Stokes inverse and its axial derivative. -/
theorem pipeGraph {R τ : ℝ} {P : Pipe} (hR : 0 < R) (hτ : 16*(R+1) ≤ τ)
    (K : solenoidalSpace P →L[ℂ] solenoidalSpace P)
    (D : solenoidalSpace P →L[ℂ] Velocity P)
    (hinj : Function.Injective K)
    (hE : ∀ f, τ * ‖K f‖^2 + ‖D f‖^2/R ≤ (inner ℂ (K f) f).re)
    (hS : ∀ (u : solenoidalSpace P) (v : Velocity P) (f : solenoidalSpace P),
      (∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
        (∀ i, WeakD True i u.val (d i)) ∧ (∀ i j, WeakD False j (d i) (dd i j)) ∧
        d 2 = v ∧ (τ : ℂ) • u - f = helmholtz P ((R⁻¹ : ℝ) • ∑ i, dd i i)) ↔
          K f = u ∧ D f = v) :
    ∃ A : Submodule ℂ (solenoidalSpace P × solenoidalSpace P),
      (∀ u g, (u,g) ∈ A ↔ Generator R u.val g.val) ∧
      (∀ g, (0,g) ∈ A → g = 0) ∧ Dense {u | ∃ g, (u,g) ∈ A} ∧
      ∀ y, ∃ u, (u, (τ : ℂ) • u - y) ∈ A := by
  letI := solenoidalComplete P
  obtain ⟨V,W,hV,hW,hv,hw⟩ := driftFields P
  let B := (helmholtz P).comp (W.comp ((solenoidalSpace P).subtypeL.comp K) - V.comp D)
  have hB (f : solenoidalSpace P) :
      B f = helmholtz P (W (K f).val - V (D f)) := rfl
  have hs (f : solenoidalSpace P) : ‖B f‖ ≤ 1/2 * ‖f‖ := by
    rw [hB]
    refine (helmholtz_bound _).trans ((norm_sub_le _ _).trans
      ((add_le_add (hW _) (hV _)).trans ?_))
    exact drift_small hR hτ (norm_nonneg (K f)) (norm_nonneg (D f)) (norm_nonneg f)
      ((hE f).trans (Complex.re_le_norm _ |>.trans (norm_inner_le_norm _ _)))
  let G := (τ : ℂ) • K - ContinuousLinearMap.id ℂ (solenoidalSpace P) + B
  let A := (K.toLinearMap.prod G.toLinearMap).range
  have hA (u g : solenoidalSpace P) :
      (u,g) ∈ A ↔ ∃ f, K f = u ∧ (τ : ℂ) • K f - f + B f = g := by
    change (∃ f, (K f, (τ : ℂ) • K f - f + B f) = (u,g)) ↔ _
    simp only [Prod.mk.injEq]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro u g
    rw [hA, generator_projected u g hv hw]
    constructor
    · rintro ⟨f, rfl, rfl⟩
      obtain ⟨d,dd,hd,he,hd₂,hp⟩ := (hS _ _ f).mpr ⟨rfl,rfl⟩
      refine ⟨d,dd,hd,he,?_⟩
      rw [hp, hB, ← hd₂, map_sub, map_add, map_sub]
      abel
    · rintro ⟨d,dd,hd,he,hg⟩
      let f := (τ : ℂ) • u - helmholtz P ((R⁻¹ : ℝ) • ∑ i, dd i i)
      obtain ⟨hk,hd₂⟩ := (hS u (d 2) f).mp
        ⟨d,dd,hd,he,rfl,sub_sub_cancel _ _⟩
      refine ⟨f,hk,?_⟩
      rw [hB,hk,hd₂,hg,map_sub,map_add,map_sub]
      unfold f
      abel
  · intro g hg
    obtain ⟨f,hk,hg'⟩ := (hA _ _).mp hg
    have hf := hinj (hk.trans (map_zero K).symm)
    simpa [hf] using hg'.symm
  · suffices Dense (K.range : Set (solenoidalSpace P)) from
      this.mono (by
        rintro _ ⟨f,rfl⟩
        exact ⟨_, (hA _ _).mpr ⟨f,rfl,rfl⟩⟩)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have h : inner ℂ (K f) f = 0 := hf (K f) ⟨f,rfl⟩
    have he := hE f
    rw [h, Complex.zero_re] at he
    apply hinj
    rw [map_zero]
    by_contra hh
    exact (add_pos_of_pos_of_nonneg (mul_pos (by linarith : 0 < τ)
      (sq_pos_of_pos (norm_pos_iff.mpr hh))) (div_nonneg (sq_nonneg _) hR.le)).not_ge he
  · intro y
    obtain ⟨f,hf⟩ := halfFix (fun f => y + B f) fun x z => by
      rw [add_sub_add_left_eq_sub, ← map_sub]
      exact hs _
    refine ⟨K f, (hA _ _).mpr ⟨f,rfl,?_⟩⟩
    have h : B f = f - y := eq_sub_of_add_eq' hf
    rw [h]
    abel

/-- Continue the range to the left by half an inverse norm at a time.
No estimate on a pressure inverse enters this step. -/
theorem pipeHalfPlaneRange {P : Pipe} {B ω : ℝ}
    {A : Submodule ℂ (solenoidalSpace P × solenoidalSpace P)}
    (hB : 1 ≤ B)
    (hb : ∀ z : ℂ, ω ≤ z.re → ∀ u g, (u,g) ∈ A → ‖u‖ ≤ B * ‖z • u - g‖)
    (hr : ∀ z : ℂ, 1 < z.re → ∀ y, ∃ u, (u, z • u - y) ∈ A)
    (z : ℂ) (hz : ω ≤ z.re) : ∀ y, ∃ u, (u, z • u - y) ∈ A := by
  letI := solenoidalComplete P
  have hp := one_pos.trans_le hB
  let δ : ℝ := (1/2)/B
  have hδ : 0 < δ := div_pos (by norm_num) hp
  let Z (n : ℕ) : ℂ := z + ↑((n:ℝ)*δ)
  have hre (n : ℕ) : (Z n).re = z.re + n*δ := by simp [Z]
  obtain ⟨N,hN⟩ := exists_nat_gt ((1-z.re)/δ)
  have hstart : 1 < (Z N).re := by
    rw [hre]
    linarith only [(div_lt_iff₀ hδ).mp hN]
  suffices ∀ n : ℕ, (∀ y, ∃ u, (u, Z n • u - y) ∈ A) →
      ∀ y, ∃ u, (u, z • u - y) ∈ A from this N (hr _ hstart)
  intro n
  induction n with
  | zero => simp [Z]
  | succ n ih =>
    intro h
    apply ih
    choose G hG using h
    have hstep : Z (n+1) = Z n + δ := by
      simp only [Z, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Complex.ofReal_add, add_assoc]
    have hz' : ω ≤ (Z (n+1)).re := by
      rw [hre]
      exact hz.trans (le_add_of_nonneg_right (by positivity))
    have hLip (x y : solenoidalSpace P) : ‖G x - G y‖ ≤ B * ‖x - y‖ := by
      have hsub := A.sub_mem (hG x) (hG y)
      have ho := hb _ hz' _ _ hsub
      simp only [smul_sub] at ho
      convert ho using 3
      abel
    intro y
    obtain ⟨x,hx⟩ := halfFix (fun x => G (y + (δ : ℂ) • x)) fun u v => by
      apply (hLip _ _).trans
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le,
        ← mul_assoc, show B * δ = 1/2 from mul_div_cancel₀ _ hp.ne']
    have hm := hG (y + (δ : ℂ) • x)
    rw [hx,hstep,add_smul] at hm
    refine ⟨x, ?_⟩
    convert hm using 2
    abel

end Pipeflow
