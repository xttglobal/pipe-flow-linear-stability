/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphSolver

/-! # The exceptional fibre at zero angular and axial frequency -/

noncomputable section
namespace Pipeflow.Graph

lemma body_mem {n : ℤ} (R a : ℝ) (x : domain n) : body R a (low n x) ∈ target n :=
  ⟨forcing_mode x.property.1 R a, fun _ => weak_zero⟩

def normalize (x : domain 0) : domain 0 :=
  let q := correction 0 (shift (prs x))
  ⟨(vel x,prs x - q,du x,ddu x,dp x), by
    have h := mode_iff.mp x.property.1
    exact mode_iff.mpr ⟨h.1,h.2.1,h.2.2.1,(angular 0).sub_mem h.2.2.2 (corr_mode _ _)⟩,
    x.property.2.1,x.property.2.2.1, fun i => by
      simpa [q] using Modal.weak_sub (x.property.2.2.2 i) (corr_weak 0 (shift (prs x)) i)⟩

lemma normalize_total (x : domain 0) : total (prs (normalize x)) = 0 :=
  total_adjust (mode_iff.mp x.property.1).2.2.2

lemma normalize_principal (x : domain 0) (R : ℝ) (s : ℂ)
    (h : principal 0 x = (constantTerm 0 R 0 + s • linearTerm R) (low 0 x)) :
    principal 0 (normalize x) =
      (constantTerm 0 R 0 + s • linearTerm R) (low 0 (normalize x)) := by
  rw [principal_iff] at h ⊢
  refine ⟨?_, h.2⟩
  unfold momentum at h ⊢
  simp only [Complex.ofReal_zero,mul_zero,neg_zero,zero_smul] at h ⊢
  exact h.1

lemma body_eq {x : domain 0} {R : ℝ} {s : ℂ} (ht : total (prs x) = 0) :
    (body R 0 + s • linearTerm R) (low 0 x) =
      (constantTerm 0 R 0 + s • linearTerm R) (low 0 x) := by
  have hg : gauge 0 (low 0 x) = 0 := by
    change ((0 : DiscVector), correction 0 (prs x), (0 : Grad)) = (0 : Data)
    rw [correction_of_total ht]
    rfl
  simp [constantTerm, hg]

lemma zero_lift_iff (S : target 0 →L[ℂ] domain 0)
    (hS : ∀ (y : target 0) (x : domain 0), S y = x ↔ principal 0 x = y)
    (R : ℝ) (s : ℂ) (x : domain 0) :
    (lift S (body R 0) (body_mem R 0) + s • lift S (linearTerm R) (linear_mem R)) x = x ↔
      principal 0 x = (body R 0 + s • linearTerm R) (low 0 x) := by
  let y : target 0 := ⟨body R 0 (low 0 x), body_mem R 0 x⟩
  let z : target 0 := ⟨linearTerm R (low 0 x), linear_mem R x⟩
  change S y + s • S z = x ↔ _
  rw [← map_smul, ← map_add]
  exact hS _ x

lemma zero_fixed_iff (S : target 0 →L[ℂ] domain 0)
    (hS : ∀ (y : target 0) (x : domain 0), S y = x ↔ principal 0 x = y)
    (R : ℝ) (hR : 0 < R) (s : ℂ) :
    Eigen R 0 0 s ↔ ∃ x : domain 0, x ≠ 0 ∧
      (lift S (body R 0) (body_mem R 0) + s • lift S (linearTerm R) (linear_mem R)) x = x := by
  rw [eigen_iff]
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨normalize (scale R x), fun hz => hx ?_, (zero_lift_iff S hS R s _).mpr ?_⟩
    · exact congrArg (fun y : domain 0 => vel y) hz
    · rw [body_eq (normalize_total _)]
      exact normalize_principal _ _ _ ((scaled_equations R 0 hR s x).mpr he)
  · rintro ⟨x,hx,he⟩
    have hp := (zero_lift_iff S hS R s _).mp he
    have hd : du x 0 0 + du x 1 1 + correction 0 (prs x) = 0 := by
      have h := congrArg (fun y : Data => y.2.1) hp
      change du x 0 0 + du x 1 1 + correction 0 (prs x) =
        (0 : DiscScalar) + s • (-(R : ℂ)) • 0 at h
      simpa using h
    have ht : total (prs x) = 0 := by
      have h := congrArg total hd
      rw [map_add, map_add, total_deriv (x.property.2.1 0 0), total_deriv (x.property.2.1 1 1),
        zero_add, zero_add, correction, if_pos rfl, ContinuousLinearMap.smulRight_apply,
        map_smul, smul_eq_mul, map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right total_ne
    refine ⟨scale (R : ℂ)⁻¹ x, ?_, (scaled_equations R 0 hR s _).mp ?_⟩
    · change vel x ≠ 0
      intro hu
      have hz : principal 0 x = (0 : target 0).val := by
        rw [hp]
        change (forcing R 0 (vel x), (0 : DiscScalar × Grad)) +
          s • (-(R : ℂ)) • (vel x, (0 : DiscScalar × Grad)) = (0 : Data)
        rw [hu, map_zero]
        change (0 : Data) + s • (-(R : ℂ)) • 0 = 0
        simp
      exact hx (((hS 0 x).mpr hz).symm.trans (map_zero S))
    · rw [scale_inv _ (Complex.ofReal_ne_zero.mpr hR.ne')]
      exact hp.trans (body_eq ht)

end Pipeflow.Graph

