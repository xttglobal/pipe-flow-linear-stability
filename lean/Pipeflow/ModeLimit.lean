/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModeLimitForced
import Pipeflow.ModalGraphCircle

/-! # Limits of normalized forced modes away from the pressure degeneracy -/

noncomputable section
namespace Pipeflow
open Filter MeasureTheory
open scoped Ring Topology ContDiff

namespace Graph
variable {n : ℤ} {R a : ℝ} {z : ℂ} {u f : DiscVector}

private lemma data_norm {b : target n} (hb : b.val = ((R : ℂ) • f, 0)) :
    ‖b‖ ≤ ‖(R : ℂ)‖ * (‖toVel.symm.toContinuousLinearMap‖ * discSize f) := by
  change ‖b.val‖ ≤ _
  rw [hb,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _),norm_smul]
  exact mul_le_mul_of_nonneg_left (toVel.symm.toContinuousLinearMap.le_opNorm (toVel f))
    (norm_nonneg _)

private lemma inverse_estimate (A : domain n →L[ℂ] domain n) (hA : IsUnit A)
    (S : target n →L[ℂ] domain n) (x : domain n) (b : target n)
    (hu : vel x = u) (hb : b.val = ((R : ℂ) • f, 0)) (he : A x = S b) :
    discSize u ≤ ‖toVel.toContinuousLinearMap‖ * (‖A⁻¹ʳ‖ * (‖S‖ *
      (‖(R : ℂ)‖ * (‖toVel.symm.toContinuousLinearMap‖ * discSize f)))) := by
  have hx : A⁻¹ʳ (A x) = x := congrArg (fun U : domain n →L[ℂ] domain n => U x)
    (Ring.inverse_mul_cancel A hA)
  rw [he] at hx
  have hv : ‖u‖ ≤ ‖x‖ := hu ▸ norm_fst_le (x : Jet)
  refine (toVel.toContinuousLinearMap.le_opNorm u).trans
    (mul_le_mul_of_nonneg_left (hv.trans ?_) (norm_nonneg _))
  calc
    ‖x‖ = ‖A⁻¹ʳ (S b)‖ := congrArg norm hx.symm
    _ ≤ ‖A⁻¹ʳ‖ * ‖S b‖ := A⁻¹ʳ.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((S.le_opNorm b).trans
      (mul_le_mul_of_nonneg_left (data_norm hb) (norm_nonneg S))) (norm_nonneg (A⁻¹ʳ))

private lemma residual_lower (S : target n →L[ℂ] domain n)
    (hS : ∀ (y : target n) (x : domain n), S y = x ↔ principal n x = y)
    (hR : 0 < R) {q : (ℝ × ℝ) × ℂ} (hq : q ∈ modeResiduals R n)
    (A : domain n →L[ℂ] domain n) (hA : IsUnit A)
    (hdef : A = 1 - (lift S (constantTerm n R q.1.1) (constant_mem R q.1.1) +
      q.2 • lift S (linearTerm R) (linear_mem R))) :
    1 ≤ ‖toVel.toContinuousLinearMap‖ * (‖A⁻¹ʳ‖ * (‖S‖ *
      (‖(R : ℂ)‖ * (‖toVel.symm.toContinuousLinearMap‖ * q.1.2)))) := by
  obtain ⟨u,f,h,hu,hr⟩ := hq
  obtain ⟨x,b,hx,hb,he⟩ := forced_lift S hS hR h
  simp only [hr, ← mul_div_assoc]
  rw [le_div_iff₀ (discSize_pos hu),one_mul]
  exact inverse_estimate A hA S x b hx hb (by rw [hdef]; exact he)

/-- Near an invertible value the inverse norm times the relative residual
would tend to zero, contradicting the estimate for every forced jet. -/
private lemma singular_of_residual {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (Q : Set ((ℝ × ℝ) × ℂ)) (hc : ((a, 0), z) ∈ closure Q)
    (R c d e k : ℝ) (K : ℝ × ℝ → E →L[ℂ] E) (L : E →L[ℂ] E)
    (hK : Continuous K) (h₁ : IsCompactOperator (K (R,a))) (h₂ : IsCompactOperator L)
    (hbound : ∀ q ∈ Q, ∀ B : E →L[ℂ] E, IsUnit B → B = 1 - (K (R,q.1.1) + q.2 • L) →
      1 ≤ c * (‖B⁻¹ʳ‖ * (d * (e * (k * q.1.2))))) :
    ∃ x, x ≠ 0 ∧ (K (R,a) + z • L) x = x := by
  let A (q : (ℝ × ℝ) × ℂ) := 1 - (K (R,q.1.1) + q.2 • L)
  let p := ((a, (0 : ℝ)), z)
  have hA : Continuous A := continuous_const.sub
    ((hK.comp ((continuous_const (y := R)).prodMk continuous_fst.fst)).add
      (continuous_snd.smul (continuous_const (y := L))))
  apply (compact_fixed_iff (h₁.add (h₂.smul z))).mpr
  change ¬ IsUnit (A p)
  intro hp
  have hunit : ∀ᶠ q in 𝓝 p, IsUnit (A q) :=
    hA.continuousAt.eventually (Units.isOpen.mem_nhds hp)
  have hi : ContinuousAt (fun q => (A q)⁻¹ʳ) p :=
    (differentiableAt_inverse (𝕜 := ℂ) hp).continuousAt.comp (x := p) hA.continuousAt
  have hv : ContinuousAt (fun q => c * (‖(A q)⁻¹ʳ‖ * (d * (e * (k * q.1.2))))) p :=
    continuousAt_const.mul (hi.norm.mul (continuousAt_const.mul (continuousAt_const.mul
      (continuousAt_const.mul continuous_fst.snd.continuousAt))))
  have hsmall := hv.eventually (gt_mem_nhds (a := 1) (by simp [p]))
  obtain ⟨q,hq,hu,hs⟩ :=
    ((mem_closure_iff_frequently.mp hc).and_eventually (hunit.and hsmall)).exists
  exact (not_lt_of_ge (hbound q hq (A q) hu rfl)) hs

lemma residual_eigen (S : target n →L[ℂ] domain n)
    (hS : ∀ (y : target n) (x : domain n), S y = x ↔ principal n x = y)
    (hl : IsCompactOperator (low n)) (hR : 0 < R) (ha : n ≠ 0 ∨ a ≠ 0)
    (hc : ((a, 0), z) ∈ closure (modeResiduals R n)) : Eigen R a n z := by
  apply (fixed_iff S hS R hR a ha z).mpr
  exact singular_of_residual (modeResiduals R n) hc R ‖toVel.toContinuousLinearMap‖ ‖S‖
    ‖(R : ℂ)‖ ‖toVel.symm.toContinuousLinearMap‖
    (fun q => lift S (constantTerm n q.1 q.2) (constant_mem q.1 q.2))
    (lift S (linearTerm R) (linear_mem R))
    (lift_cont S (fun q => constantTerm n q.1 q.2) (fun q => constant_mem q.1 q.2) (constant_cont n))
    (lift_compact S (constantTerm n R a) (constant_mem R a) hl)
    (lift_compact S (linearTerm R) (linear_mem R) hl)
    (fun _ hq => residual_lower S hS hR hq)

end Graph

open Graph Modal

/-- The hypotheses are Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations*, Theorem 9.16 at p = 2 (Rellich–Kondrachov),
Boyer and Fabrie IV.5.2 and IV.5.8 for Stokes, and Gilbarg and Trudinger
9.15 for Poisson. We take the Dirichlet problems at exponent 2
with zero boundary values. They are the inputs of `Graph.low_compact`
and `Graph.solve_normalized`. We use the zero extension convention for
the homogeneous trace from Brezis, Proposition 9.18. -/
theorem modeLimit
    (rellich : ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)), Bornology.IsBounded Ω →
      (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 F ∧ Ω = {x | F x < 1} ∧
        ∀ x, F x = 1 → fderiv ℝ F x ≠ 0) →
      ∃ K : Set (Graph.Field Ω), IsCompact K ∧ ∀ (f : Graph.Field Ω) (g : Fin d → Graph.Field Ω),
        ‖f‖ ≤ 1 → (∀ i, ‖g i‖ ≤ 1) →
        (∀ i (φ : (Fin d → ℝ) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → (∫ x in Ω, φ x * g i x) =
            -∫ x in Ω, fderiv ℝ φ x (Pi.single i 1) * f x) → f ∈ K)
    (hs : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ (f : Fin m → Scalar Ω) (g : Scalar Ω),
      (∃ d : Fin m → Scalar Ω, ∀ i, partialOn Ω False i g (d i)) → (∫ x in Ω, g x) = 0 →
      ∃! z, Graph.stokes Ω f g z)
    (hp : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ f : Scalar Ω, ∃! u, ∃ d, Graph.laplace Ω u d (-f)) :
    ∀ R : ℝ, 0 < R → ∀ a n z, n ≠ 0 ∨ a ≠ 0 →
      ((a, 0), z) ∈ closure (modeResiduals R n) → ∃ u, u ≠ 0 ∧ ForcedMode R a n z u 0 := by
  intro R hR a n z ha hc
  obtain ⟨S,hS⟩ := inverse_on (principal n) (target n)
    (principal_bijective (solve_normalized hs hp) n)
  obtain ⟨u,p,d,dd,g,hu,hm,hd,hdd,hg,he⟩ :=
    residual_eigen S hS (low_compact rellich n) hR ha hc
  refine ⟨u,hu,p,d,dd,g,hm,hd,hdd,hg,?_⟩
  filter_upwards [he, Lp.coeFn_zero ℂ 2 discMeasure] with x hx hz
  exact ⟨hx.1, fun j => by simpa only [Pi.zero_apply,hz,add_zero] using hx.2 j⟩

end Pipeflow
