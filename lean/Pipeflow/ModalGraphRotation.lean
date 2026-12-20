/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphStokes
import Pipeflow.ModalGraphForces

/-! # Covariance of the Dirichlet problem under disc rotations -/

noncomputable section
namespace Pipeflow.Graph
open Modal

variable {u v l k : DiscScalar} {d e : Grad}

lemma component_smul (c : ℂ) (h : component u d l) : component (c • u) (c • d) (c • l) := by
  obtain ⟨h, dd, hd, rfl⟩ := h
  exact ⟨fun i => Graph.weak_smul c (h i), c • dd, fun i j => Graph.weak_smul c (hd i j),
    (smul_add c (dd 0 0) (dd 1 1)).symm⟩

lemma component_add (hu : component u d l) (hv : component v e k) :
    component (u + v) (d + e) (l + k) := by
  obtain ⟨h, dd, hd, rfl⟩ := hu
  obtain ⟨h', ee, he, rfl⟩ := hv
  exact ⟨fun i => Graph.weak_add (h i) (h' i), dd + ee,
    fun i j => Graph.weak_add (hd i j) (he i j), add_add_add_comm _ _ _ _⟩

lemma component_sub (hu : component u d l) (hv : component v e k) :
    component (u - v) (d - e) (l - k) := by
  simpa [sub_eq_add_neg] using component_add hu (component_smul (-1) hv)

def turn (t : ℝ) (d : Grad) : Grad :=
  ![C t • pull t (d 0) + D t • pull t (d 1), C t • pull t (d 1) - D t • pull t (d 0)]

lemma turn_weak {wall : Prop} (t : ℝ) (h : ∀ i, DiscD wall i u (d i)) (i : Fin 2) :
    DiscD wall i (pull t u) (turn t d i) := by
  fin_cases i
  · exact weak_pull_zero (h 0) (h 1) t
  · exact weak_pull_one (h 0) (h 1) t

lemma component_pull (t : ℝ) (h : component u d l) :
    component (pull t u) (turn t d) (pull t l) := by
  obtain ⟨h, dd, hd, rfl⟩ := h
  refine ⟨turn_weak t h, ![C t • turn t (dd 0) + D t • turn t (dd 1),
    C t • turn t (dd 1) - D t • turn t (dd 0)], ?_, ?_⟩
  · intro i j
    fin_cases i
    · exact Graph.weak_add (Graph.weak_smul (C t) (turn_weak t (hd 0) j))
        (Graph.weak_smul (D t) (turn_weak t (hd 1) j))
    · exact Modal.weak_sub (Graph.weak_smul (C t) (turn_weak t (hd 1) j))
        (Graph.weak_smul (D t) (turn_weak t (hd 0) j))
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, turn, map_add]
    match_scalars <;> first | ring1 | linear_combination Complex.cos_sq_add_sin_sq (t : ℂ)

def turnD (t : ℝ) (d : Fin 3 → Grad) : Fin 3 → Grad :=
  ![C t • turn t (d 0) + D t • turn t (d 1),
    C t • turn t (d 1) - D t • turn t (d 0), turn t (d 2)]

lemma turn_trace (t : ℝ) (d : Fin 3 → Grad) :
    turnD t d 0 0 + turnD t d 1 1 = pull t (d 0 0 + d 1 1) := by
  simp only [turnD, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, turn, map_add]
  match_scalars <;> first | ring1 | linear_combination Complex.cos_sq_add_sin_sq (t : ℂ)

def turnV (t : ℝ) (f : DiscVector) : DiscVector := (act t (toVel f)).ofLp

lemma normalized_pull {z : DiscVector × DiscScalar} {f : DiscVector} {g : DiscScalar}
    (t : ℝ) (h : normalized f g z) :
    normalized (turnV t f) (pull t g) (turnV t z.1, pull t z.2) := by
  obtain ⟨ht,d,p,hp,hc,rfl⟩ := h
  refine ⟨(total_pull _ _).trans ht, turnD t d, turn t p, turn_weak t hp, ?_, turn_trace t d⟩
  intro j
  fin_cases j
  · have h := component_add (component_smul (C t) (component_pull t (hc 0)))
      (component_smul (D t) (component_pull t (hc 1)))
    rw [map_sub, map_sub, smul_sub, smul_sub, sub_add_sub_comm] at h
    exact h
  · have h := component_sub (component_smul (C t) (component_pull t (hc 1)))
      (component_smul (D t) (component_pull t (hc 0)))
    rw [map_sub, map_sub, smul_sub, smul_sub, sub_sub_sub_comm] at h
    exact h
  · have h := component_pull t (hc 2)
    change component _ _ (pull t (0 - f 2)) at h
    rw [map_sub, map_zero] at h
    exact h

lemma normalized_smul {z : DiscVector × DiscScalar} {f : DiscVector} {g : DiscScalar}
    (c : ℂ) (h : normalized f g z) :
    normalized (c • f) (c • g) (c • z.1, c • z.2) := by
  obtain ⟨ht,d,p,hp,hc,rfl⟩ := h
  refine ⟨?_, c • d, c • p, fun i => Graph.weak_smul c (hp i), ?_, (smul_add c (d 0 0) (d 1 1)).symm⟩
  · change total (c • z.2) = 0
    rw [map_smul, ht, smul_zero]
  · intro j
    simp only [map_smul, Pi.smul_apply, ← smul_sub]
    exact component_smul c (hc j)

lemma normalized_mode {n : ℤ} {z : DiscVector × DiscScalar} {f : DiscVector} {g : DiscScalar}
    (hm : ModeType n f g) (h : normalized f g z)
    (hu : ∀ w, normalized f g w → w = z) : ModeType n z.1 z.2 := by
  have he (t : ℝ) : turnV t z.1 = chi n t • z.1 ∧ pull t z.2 = chi n t • z.2 := by
    have hn : chi n t ≠ 0 := Complex.exp_ne_zero _
    have hf : turnV t f = chi n t • f :=
      congrArg (fun u : Vel => u.ofLp) (mem_sector.mp (in_sector hm) t)
    have hg := mem_angular.mp (mode_iff.mp hm).2.2.2 t
    have hk := normalized_smul (chi n t)⁻¹ (normalized_pull t h)
    rw [hf,hg,inv_smul_smul₀ hn,inv_smul_smul₀ hn] at hk
    have hx := hu _ hk
    exact ⟨(inv_smul_eq_iff₀ hn).mp (congrArg Prod.fst hx),
      (inv_smul_eq_iff₀ hn).mp (congrArg Prod.snd hx)⟩
  refine mode_of_sector (u := toVel z.1) (mem_sector.mpr fun t => ?_) (fun t => (he t).2)
  exact congrArg toVel (he t).1

end Pipeflow.Graph

