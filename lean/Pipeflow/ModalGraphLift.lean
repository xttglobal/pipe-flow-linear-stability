/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphPoint

/-! # Compact operators obtained from the inhomogeneous solution operator -/

noncomputable section
namespace Pipeflow.Graph
open Metric Complex
variable {n : ℤ}

def lift (S : target n →L[ℂ] domain n) (B : Data →L[ℂ] Data)
    (hb : ∀ x : domain n, B (low n x) ∈ target n) : domain n →L[ℂ] domain n :=
  S.comp ((B.comp (low n)).codRestrict (target n) hb)

lemma lift_compact (S : target n →L[ℂ] domain n) (B : Data →L[ℂ] Data)
    (hb : ∀ x : domain n, B (low n x) ∈ target n)
    (hl : IsCompactOperator (low n)) : IsCompactOperator (lift S B hb) :=
  ((hl.clm_comp B).codRestrict hb (target_closed n)).clm_comp S

lemma lift_cont (S : target n →L[ℂ] domain n) (B : ℝ × ℝ → Data →L[ℂ] Data)
    (hb : ∀ p, ∀ x : domain n, B p (low n x) ∈ target n)
    (hc : Continuous B) : Continuous (fun p => lift S (B p) (hb p)) := by
  let C p := (B p).comp (low n)
  have hC : Continuous C := hc.clm_comp continuous_const
  let D p := (C p).codRestrict (target n) (hb p)
  have hD : Continuous D := by
    refine (Metric.continuous_iff (f := D)).mpr ?_
    intro p ε hε
    obtain ⟨δ, hδ, h⟩ := (Metric.continuous_iff (f := C)).mp hC p ε hε
    refine ⟨δ, hδ, fun q hq => lt_of_le_of_lt ?_ (h q hq)⟩
    rw [dist_eq_norm (D q) (D p), dist_eq_norm (C q) (C p)]
    exact (D q - D p).opNorm_le_bound (norm_nonneg (C q - C p)) fun x =>
      (C q - C p).le_opNorm x
  exact continuous_const.clm_comp hD

lemma lift_iff (S : target n →L[ℂ] domain n)
    (hS : ∀ (y : target n) (x : domain n), S y = x ↔ principal n x = y)
    (R a : ℝ) (s : ℂ) (x : domain n) :
    (lift S (constantTerm n R a) (constant_mem R a) + s •
      lift S (linearTerm R) (linear_mem R)) x = x ↔
    principal n x = (constantTerm n R a + s • linearTerm R) (low n x) := by
  let y : target n := ⟨constantTerm n R a (low n x), constant_mem R a x⟩
  let z : target n := ⟨linearTerm R (low n x), linear_mem R x⟩
  change S y + s • S z = x ↔ _
  rw [← map_smul, ← map_add]
  exact hS _ x


lemma zero_velocity (x : domain n) (hu : vel x = 0) :
    du x = 0 ∧ ddu x = 0 := by
  have hd : du x = 0 := by
    funext i j
    exact weak_unique (x.property.2.1 i j) (by rw [hu]; rfl)
  refine ⟨hd, ?_⟩
  funext i k j
  exact weak_unique (x.property.2.2.1 i k j) (by rw [hd]; rfl)

lemma fix_ne (S : target n →L[ℂ] domain n)
    (hS : ∀ (y : target n) (x : domain n), S y = x ↔ principal n x = y)
    (R a : ℝ) (s : ℂ) (ha : n ≠ 0 ∨ a ≠ 0) (x : domain n) (hx : x ≠ 0)
    (he : principal n x = (constantTerm n R a + s • linearTerm R) (low n x)) :
    vel x ≠ 0 := by
  intro hu
  obtain ⟨hd,hdd⟩ := zero_velocity x hu
  have hm := ((principal_iff R a s x).mp he).1
  unfold momentum at hm
  rw [hu,hdd] at hm
  simp only [Pi.zero_apply, add_zero, sub_zero, smul_zero, map_zero, zero_add] at hm
  have hg : correction n (prs x) = 0 := by
    rcases ha with hn | ha
    · simp [correction,hn]
    · have he' : (0 : DiscScalar) = (-(I * a)) • prs x := congrFun hm 2
      have hp := (smul_eq_zero.mp he'.symm).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ha)))
      rw [hp, map_zero]
  apply hx
  have hp : principal n x = (0 : target n).val := by
    change (planar (dp x) - (ddu x 0 0 + ddu x 1 1),
      du x 0 0 + du x 1 1 + correction n (prs x), fun i => ddu x 0 i 0 + ddu x 1 i 1) = (0 : Data)
    have hplan : planar (dp x) = 0 := by
      have h₀ : dp x 0 = 0 := (show dp x 0 = (-(I * a)) • (0 : DiscScalar) from congrFun hm 0).trans (smul_zero _)
      have h₁ : dp x 1 = 0 := (show dp x 1 = (-(I * a)) • (0 : DiscScalar) from congrFun hm 1).trans (smul_zero _)
      have hg' : dp x = 0 := by funext i; fin_cases i <;> [exact h₀; exact h₁]
      rw [hg', map_zero]
    rw [hd,hdd,hplan,hg]
    simp
    rfl
  exact ((hS 0 x).mpr hp).symm.trans (map_zero S)

lemma fixed_iff (S : target n →L[ℂ] domain n)
    (hS : ∀ (y : target n) (x : domain n), S y = x ↔ principal n x = y)
    (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : n ≠ 0 ∨ a ≠ 0) (s : ℂ) :
    Eigen R a n s ↔ ∃ x : domain n, x ≠ 0 ∧
      (lift S (constantTerm n R a) (constant_mem R a) + s • lift S (linearTerm R) (linear_mem R)) x = x := by
  rw [eigen_iff]
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨scale R x, fun hz => hx ?_, (lift_iff S hS R a s _).mpr
      ((scaled_equations R a hR s x).mpr he)⟩
    exact congrArg (fun y : domain n => vel y) hz
  · rintro ⟨x,hx,he⟩
    have hp := (lift_iff S hS R a s _).mp he
    refine ⟨scale (R : ℂ)⁻¹ x, fix_ne S hS R a s ha x hx hp, (scaled_equations R a hR s _).mp ?_⟩
    rw [scale_inv _ (ofReal_ne_zero.mpr hR.ne')]
    exact hp

end Pipeflow.Graph

