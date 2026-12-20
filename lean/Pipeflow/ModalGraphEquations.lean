/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphForces

/-! # Pressure scaling and the weak eigenvalue equations -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Complex Filter

variable {n : ℤ}

def scale (c : ℂ) (x : domain n) : domain n :=
  ⟨(vel x, c • prs x, du x, ddu x, c • dp x),
    mode_pressure c x.property.1, x.property.2.1, x.property.2.2.1,
    fun i => weak_smul c (x.property.2.2.2 i)⟩

lemma scale_inv (c : ℂ) (hc : c ≠ 0) (x : domain n) : scale c (scale c⁻¹ x) = x := by
  apply Subtype.ext
  change (vel x, c • c⁻¹ • prs x, du x, ddu x, c • c⁻¹ • dp x) = (x : Jet)
  rw [smul_inv_smul₀ hc, smul_inv_smul₀ hc]

def equations (R a : ℝ) (s : ℂ) (y : Jet) : Prop :=
  ∀ᵐ x ∂discMeasure,
    let z := s + I * a * (1 - (x 0 : ℂ)^2 - (x 1 : ℂ)^2)
    let W := (x 0 : ℂ) * vel y 0 x + (x 1 : ℂ) * vel y 1 x
    let G : Fin 3 → ℂ := ![dp y 0 x, dp y 1 x, I * a * prs y x]
    du y 0 0 x + du y 1 1 x + I * a * vel y 2 x = 0 ∧
    ∀ j : Fin 3, z * vel y j x - (if j = 2 then 2 * W else 0) + G j =
      (ddu y 0 0 j x + ddu y 1 1 j x - (a : ℂ)^2 * vel y j x) / R

lemma eigen_iff (R a : ℝ) (s : ℂ) :
    Eigen R a n s ↔ ∃ x : domain n, vel x ≠ 0 ∧ equations R a s x := by
  constructor
  · rintro ⟨u,p,d,dd,g,h,hm,hd,hdd,hg,he⟩
    exact ⟨⟨(u,p,d,dd,g), hm, hd, hdd, hg⟩, h, he⟩
  · rintro ⟨x,h,he⟩
    exact ⟨vel x, prs x, du x, ddu x, dp x, h, x.property.1, x.property.2.1,
      x.property.2.2.1, x.property.2.2.2, he⟩

def momentum (R a : ℝ) (s : ℂ) (y : Jet) : Prop :=
  planar (dp y) - (ddu y 0 0 + ddu y 1 1) =
    forcing R a (vel y) + (-(a : ℂ)^2) • vel y + (-(I * a)) • axial (prs y) +
      s • (-(R : ℂ)) • vel y

lemma principal_iff (R a : ℝ) (s : ℂ) (x : domain n) :
    principal n x = (constantTerm n R a + s • linearTerm R) (low n x) ↔
    momentum R a s x ∧ du x 0 0 + du x 1 1 = (-(I * a)) • vel x 2 := by
  let M := forcing R a (vel x) + (-(a : ℂ)^2) • vel x + (-(I * a)) • axial (prs x)
  have h : (constantTerm n R a + s • linearTerm R) (low n x) =
      (M + s • (-(R : ℂ)) • vel x, (-(I * a)) • vel x 2 + correction n (prs x),
        (-(I * a)) • (fun i => du x i 2)) := by
    change (forcing R a (vel x), (0 : DiscScalar × Grad)) + (-(a : ℂ)^2) • (vel x, 0) +
      (-(I * a)) • (axial (prs x), vel x 2, fun i => du x i 2) +
      (0, correction n (prs x), (0 : Grad)) + s • (-(R : ℂ)) • (vel x, 0) = _
    simp [M]
  rw [h]
  change ((planar (dp x) - (ddu x 0 0 + ddu x 1 1), du x 0 0 + du x 1 1 + correction n (prs x),
    fun i => ddu x 0 i 0 + ddu x 1 i 1) = _) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, add_left_inj]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  funext i
  have hd := weak_add (weak_add (x.property.2.2.1 0 i 0) (x.property.2.2.1 1 i 1))
    (weak_smul (I * a) (weak_interior (x.property.2.1 i 2)))
  have hz := weak_unique hd (by rw [h.2, neg_smul, neg_add_cancel])
  exact (eq_neg_of_add_eq_zero_left hz).trans (neg_smul _ _).symm

end Pipeflow.Graph

