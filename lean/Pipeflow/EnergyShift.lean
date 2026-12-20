/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraph
import Pipeflow.EnergyShear

/-! # The shifted symmetric energy pencil on a fixed angular sector -/

noncomputable section
namespace Pipeflow.EnergyProof
open Graph Modal Complex
open scoped InnerProductSpace Ring

variable {n : ℤ}

def shift : ℝ := ‖shearOp‖ + 1

def drive : Vel →L[ℂ] Vel := (81 : ℂ) • shearOp - (↑(81*shift) : ℂ) • 1

def value : Data →L[ℂ] Vel :=
  toVel.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ _ _)

def embed : Vel →L[ℂ] Data :=
  toVel.symm.toContinuousLinearMap.prod 0

def readVel (n : ℤ) : domain n →L[ℂ] sector n :=
  (value.comp (low n)).codRestrict _ (fun x => in_sector x.property.1)

lemma read_compact (hl : IsCompactOperator (low n)) : IsCompactOperator (readVel n) :=
  (hl.clm_comp value).codRestrict (fun x => in_sector x.property.1) (sectorClosed n)

lemma embed_mem {f : Vel} (hf : f ∈ sector n) : embed f ∈ target n :=
  ⟨mode_of_sector (p := 0) hf (fun _ => by simp), fun _ => weak_zero⟩

def source (n : ℤ) : sector n →L[ℂ] target n :=
  (embed.comp ((81 : ℂ) • (sector n).subtypeL)).codRestrict _
    (fun f => embed_mem ((sector n).smul_mem _ f.property))

def lower (n : ℤ) (a : ℝ) : Data →L[ℂ] Data :=
  constantTerm n 0 a + embed.comp (drive.comp value)

lemma lower_mem (a : ℝ) (x : domain n) : lower n a (low n x) ∈ target n := by
  have h := in_sector x.property.1
  exact (target n).add_mem (constant_mem 0 a x)
    (embed_mem ((sector n).sub_mem ((sector n).smul_mem (81:ℂ) (shear_sector h))
      ((sector n).smul_mem (↑(81*shift):ℂ) h)))

private lemma lift_real_cont (S : target n →L[ℂ] domain n) (B : ℝ → Data →L[ℂ] Data)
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

lemma lower_cont (S : target n →L[ℂ] domain n) :
    Continuous (fun a => lift S (lower n a) (lower_mem a)) := by
  apply lift_real_cont S (lower n) (fun a => lower_mem a)
  exact ((constant_cont n).comp (continuous_const.prodMk continuous_id :
    Continuous (fun a : ℝ => ((0:ℝ),a)))).add continuous_const

/-- The weak divergence equation forces the two extra rows in the data space. -/
lemma principal_body (a : ℝ) (x : domain n) (f : Vel) :
    principal n x = constantTerm n 0 a (low n x) + embed f ↔
    f = (a : ℂ)^2 • toVel (vel x) - toVel (lap x) + toVel (press a x) ∧
      du x 0 0 + du x 1 1 = (-(I * a)) • vel x 2 := by
  have hz : forcing 0 a = 0 := by rw [force_poly]; simp
  have h : constantTerm n 0 a (low n x) + embed f =
      ((-(a : ℂ)^2) • vel x + (-(I * a)) • Graph.axial (prs x) + toVel.symm f,
       (-(I * a)) • vel x 2 + correction n (prs x),
       (-(I * a)) • (fun i => du x i 2)) := by
    change (forcing 0 a (vel x), (0 : DiscScalar × Grad)) + (-(a : ℂ)^2) • (vel x, 0) +
      (-(I * a)) • (Graph.axial (prs x), vel x 2, fun i => du x i 2) +
      (0, correction n (prs x), (0 : Grad)) + (toVel.symm f, 0) = _
    simp [hz]
  rw [h]
  change ((planar (dp x) - lap x, du x 0 0 + du x 1 1 + correction n (prs x),
    fun i => ddu x 0 i 0 + ddu x 1 i 1) = _) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, add_left_inj]
  have eq : planar (dp x) - lap x =
      (-(a : ℂ)^2) • vel x + (-(I * a)) • Graph.axial (prs x) + toVel.symm f ↔
      f = (a : ℂ)^2 • toVel (vel x) - toVel (lap x) + toVel (press a x) := by
    rw [← map_smul toVel, ← map_sub toVel, ← map_add toVel, ← toVel.symm_apply_eq,
      press, neg_smul, neg_smul, ← sub_eq_iff_eq_add']
    have rearrange : planar (dp x) - lap x -
        (-((a : ℂ)^2 • vel x) + -((I * a) • Graph.axial (prs x))) =
        (a : ℂ)^2 • vel x - lap x + (planar (dp x) + (I * a) • Graph.axial (prs x)) := by abel
    rw [rearrange, eq_comm]
  rw [eq]
  refine ⟨fun k => ⟨k.1, k.2.1⟩, fun k => ⟨k.1, k.2, ?_⟩⟩
  funext i
  have hd := Graph.weak_add (Graph.weak_add (x.property.2.2.1 0 i 0) (x.property.2.2.1 1 i 1))
    (Graph.weak_smul (I * a) (Graph.weak_interior (x.property.2.1 i 2)))
  have he := Graph.weak_unique hd (by rw [k.2, neg_smul, neg_add_cancel])
  exact (eq_neg_of_add_eq_zero_left he).trans (neg_smul _ _).symm

lemma solve_iff (S : target n →L[ℂ] domain n)
    (hS : ∀ (y : target n) (x : domain n), S y = x ↔ principal n x = y)
    (a : ℝ) (x : domain n) (f : sector n) :
    (1 - lift S (lower n a) (lower_mem a)) x = S (source n f) ↔
    drive (toVel (vel x)) + (81:ℂ) • (f : Vel) =
      (a : ℂ)^2 • toVel (vel x) - toVel (lap x) + toVel (press a x) ∧
      du x 0 0 + du x 1 1 = (-(I * a)) • vel x 2 := by
  let y : target n := ⟨_,lower_mem a x⟩
  change x - S y = S (source n f) ↔ _
  rw [sub_eq_iff_eq_add', eq_comm, ← map_add, hS, ← principal_body]
  change (principal n x = constantTerm n 0 a (low n x) + embed (drive (toVel (vel x))) +
    embed ((81:ℂ) • (f : Vel))) ↔ _
  rw [add_assoc, ← map_add]

end Pipeflow.EnergyProof
