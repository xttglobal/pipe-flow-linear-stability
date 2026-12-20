/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphRotation
import Pipeflow.ModalGraphLift

/-! # Invertibility of the principal operator in a fixed angular mode -/

noncomputable section
namespace Pipeflow.Graph
open Modal

variable {n : ℤ}

/-- The constant pressure shift that produces the requested mean of the divergence datum. -/
def shift (g : DiscScalar) : DiscScalar := (total g / total oneField / total oneField) • oneField

lemma shift_weak (g : DiscScalar) (i : Fin 2) : DiscD False i (shift g) 0 := by
  simpa [shift] using Graph.weak_smul (total g / total oneField / total oneField) (weak_one i)

lemma shift_mode {g : DiscScalar} (h : g ∈ angular n) : shift g ∈ angular n := by
  by_cases hn : n = 0
  · subst n
    apply Submodule.smul_mem
    rw [← angular_iff one_ae]
    simp [Angular]
  · simp [shift, total_nonaxis hn h]

lemma total_adjust {g : DiscScalar} (h : g ∈ angular n) :
    total (g - correction n (shift g)) = 0 := by
  by_cases hn : n = 0
  · rw [map_sub, correction, if_pos hn, ContinuousLinearMap.smulRight_apply]
    change total g - total (total (shift g) • oneField) = 0
    rw [shift, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ total_ne, div_mul_cancel₀ _ total_ne, sub_self]
  · simp [correction,hn,total_nonaxis hn h]

lemma correction_of_total {p : DiscScalar} (h : total p = 0) : correction n p = 0 := by
  by_cases hn : n = 0
  · rw [correction, if_pos hn, ContinuousLinearMap.smulRight_apply]
    change total p • oneField = 0
    rw [h, zero_smul]
  · simp [correction,hn]

lemma divergence_gradient (x : domain n) (y : target n)
    (he : du x 0 0 + du x 1 1 + correction n (prs x) = y.val.2.1) (i : Fin 2) :
    ddu x 0 i 0 + ddu x 1 i 1 = y.val.2.2 i := by
  have h := Modal.weak_sub (Graph.weak_add (Graph.weak_add (x.property.2.2.1 0 i 0)
    (x.property.2.2.1 1 i 1)) (corr_weak n (prs x) i)) (y.property.2 i)
  have hz := weak_unique h (sub_eq_zero.mpr he)
  rw [add_zero] at hz
  exact sub_eq_zero.mp hz

lemma principal_onto
    (hs : ∀ f : DiscVector, ∀ g : DiscScalar, (∃ d : Grad, ∀ i, DiscD False i g (d i)) →
      total g = 0 → ∃! z, normalized f g z)
    (y : target n) : ∃ x : domain n, principal n x = y := by
  let g := y.val.2.1
  let a := correction n (shift g)
  have hm := mode_iff.mp y.property.1
  have hg : g ∈ angular n := hm.2.2.2
  have hd (i : Fin 2) : DiscD False i (g - a) (y.val.2.2 i) := by
    simpa only [sub_zero] using Modal.weak_sub (y.property.2 i) (corr_weak n (shift g) i)
  obtain ⟨z,hz,huniq⟩ := hs y.val.1 (g-a) ⟨_,hd⟩ (total_adjust hg)
  have hm' := normalized_mode (mode_iff.mpr
    ⟨hm.1,hm.2.1,hm.2.2.1,(angular n).sub_mem hg (corr_mode n (shift g))⟩) hz huniq
  obtain ⟨ht,d,p,hp,hc,hdiv⟩ := hz
  choose dd hdd hl using fun j => (hc j).2
  have hq : ModeType n z.1 (z.2 + shift g) := by
    have h := mode_iff.mp hm'
    exact mode_iff.mpr ⟨h.1,h.2.1,h.2.2.1,(angular n).add_mem h.2.2.2 (shift_mode hg)⟩
  let x : domain n :=
    ⟨(z.1,z.2 + shift g, fun i j => d j i, fun i k j => dd j i k, p), hq,
      fun i j => (hc j).1 i, fun i k j => hdd j i k,
      fun i => by simpa using Graph.weak_add (hp i) (shift_weak g i)⟩
  have he : du x 0 0 + du x 1 1 + correction n (prs x) = y.val.2.1 := by
    change d 0 0 + d 1 1 + correction n (z.2 + shift g) = g
    rw [hdiv, map_add, correction_of_total ht, zero_add]
    exact sub_add_cancel g a
  refine ⟨x, Prod.ext ?_ (Prod.ext he ?_)⟩
  · funext j
    change planar p j - (dd j 0 0 + dd j 1 1) = y.val.1 j
    rw [hl, sub_sub_cancel]
  · exact funext (divergence_gradient x y he)

lemma normalized_zero : normalized 0 0 (0,0) := by
  refine ⟨map_zero total, 0, 0, fun _ => Graph.weak_zero, fun j => ?_, zero_add _⟩
  refine ⟨fun _ => Graph.weak_zero, 0, fun _ _ => Graph.weak_zero, ?_⟩
  simp

lemma principal_kernel
    (hs : ∀ f : DiscVector, ∀ g : DiscScalar, (∃ d : Grad, ∀ i, DiscD False i g (d i)) →
      total g = 0 → ∃! z, normalized f g z)
    (x : domain n) (hx : principal n x = 0) : x = 0 := by
  have h₁ : planar (dp x) - (ddu x 0 0 + ddu x 1 1) = 0 := congrArg Prod.fst hx
  have h₂ : du x 0 0 + du x 1 1 + correction n (prs x) = 0 :=
    congrArg (fun y : Data => y.2.1) hx
  have ht : total (prs x) = 0 := by
    by_cases hn : n = 0
    · have h := congrArg total h₂
      rw [map_add, map_add, total_deriv (x.property.2.1 0 0), total_deriv (x.property.2.1 1 1),
        zero_add, zero_add, correction, if_pos hn, ContinuousLinearMap.smulRight_apply,
        map_smul, smul_eq_mul, map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right total_ne
    · exact total_nonaxis hn (mode_iff.mp x.property.1).2.2.2
  rw [correction_of_total ht,add_zero] at h₂
  have hnorm : normalized 0 0 (vel x,prs x) := by
    refine ⟨ht,fun j i => du x i j,dp x,x.property.2.2.2,fun j =>
      ⟨fun i => x.property.2.1 i j,fun i k => ddu x i k j,
        fun i k => x.property.2.2.1 i k j,?_⟩,h₂⟩
    rw [Pi.zero_apply,sub_zero]
    exact congrFun (sub_eq_zero.mp h₁).symm j
  have he := (hs 0 0 ⟨0,fun i => Graph.weak_zero⟩ (map_zero _)).unique hnorm normalized_zero
  have hu : vel x = 0 := congrArg Prod.fst he
  have hp : prs x = 0 := congrArg Prod.snd he
  obtain ⟨hd,hdd⟩ := zero_velocity x hu
  have hdp : dp x = 0 := funext fun i => weak_unique (x.property.2.2.2 i) hp
  apply Subtype.ext
  exact Prod.ext hu (Prod.ext hp (Prod.ext hd (Prod.ext hdd hdp)))

lemma principal_bijective
    (hs : ∀ f : DiscVector, ∀ g : DiscScalar, (∃ d : Grad, ∀ i, DiscD False i g (d i)) →
      total g = 0 → ∃! z, normalized f g z)
    (n : ℤ) (y : target n) : ∃! x : domain n, principal n x = y := by
  obtain ⟨x,h⟩ := principal_onto hs y
  refine ⟨x,h,fun w hw => sub_eq_zero.mp (principal_kernel hs _ ?_)⟩
  rw [map_sub, hw, h, sub_self]

end Pipeflow.Graph

