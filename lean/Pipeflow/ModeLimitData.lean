/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphSolver

/-! # Angular type of the Stokes data determined by a mode

The definition of a forced mode puts no symmetry condition on its forcing.
Weak derivatives are unique, so rotating the solution also determines how
the data transform.
-/

noncomputable section
namespace Pipeflow.Graph
open Modal

private lemma unique_derivative {w : Prop} {i : Fin 2} {f g h : DiscScalar}
    (hg : DiscD w i f g) (hh : DiscD w i f h) : g = h :=
  sub_eq_zero.mp (weak_unique (Modal.weak_sub hg hh) (sub_self _))

private lemma normalized_data_unique {z : DiscVector × DiscScalar}
    {f f' : DiscVector} {g g' : DiscScalar} (h : normalized f g z)
    (h' : normalized f' g' z) : f = f' ∧ g = g' := by
  obtain ⟨_,d,p,hp,hc,rfl⟩ := h
  obtain ⟨_,d',p',hp',hc',rfl⟩ := h'
  have hd : d = d' := funext fun j => funext fun i =>
    unique_derivative ((hc j).1 i) ((hc' j).1 i)
  have hdp : p = p' := funext fun i => unique_derivative (hp i) (hp' i)
  subst d' p'
  refine ⟨funext fun j => ?_, rfl⟩
  obtain ⟨dd,hdd,he⟩ := (hc j).2
  obtain ⟨dd',hdd',he'⟩ := (hc' j).2
  have heq : dd = dd' := funext fun i => funext fun k =>
    unique_derivative (hdd i k) (hdd' i k)
  subst dd'
  exact sub_right_injective (he.symm.trans he')

private lemma normalized_data_mode {n : ℤ} {u f : DiscVector} {p g : DiscScalar}
    (hm : ModeType n u p) (h : normalized f g (u,p)) : ModeType n f g := by
  have he (t : ℝ) : turnV t f = chi n t • f ∧ pull t g = chi n t • g := by
    have hu : turnV t u = chi n t • u :=
      congrArg (fun v : Vel => v.ofLp) (mem_sector.mp (in_sector hm) t)
    have hp := mem_angular.mp (mode_iff.mp hm).2.2.2 t
    have h' := normalized_pull t h
    change normalized _ _ (turnV t u, pull t p) at h'
    rw [hu,hp] at h'
    exact normalized_data_unique h' (normalized_smul _ h)
  refine mode_of_sector (u := toVel f) (mem_sector.mpr fun t => ?_) (fun t => (he t).2)
  exact congrArg toVel (he t).1

/-- The corrected divergence and the momentum of every jet have the
required angular type, including for nonzero right hand sides. -/
lemma principal_mem {n : ℤ} (x : domain n) : principal n x ∈ target n := by
  let q := correction n (shift (prs x))
  let g := du x 0 0 + du x 1 1
  let f := planar (dp x) - (ddu x 0 0 + ddu x 1 1)
  have hm := mode_iff.mp x.property.1
  have hq : ModeType n (vel x) (prs x - q) :=
    mode_iff.mpr ⟨hm.1,hm.2.1,hm.2.2.1,(angular n).sub_mem hm.2.2.2 (corr_mode n _)⟩
  have h : normalized f g (vel x, prs x - q) := by
    refine ⟨total_adjust hm.2.2.2, fun j i => du x i j, dp x, ?_, ?_, rfl⟩
    · intro i
      simpa only [q,sub_zero] using Modal.weak_sub (x.property.2.2.2 i)
        (corr_weak n (shift (prs x)) i)
    · intro j
      refine ⟨fun i => x.property.2.1 i j, fun i k => ddu x i k j,
        fun i k => x.property.2.2.1 i k j, ?_⟩
      simp only [f, Pi.sub_apply, Pi.add_apply, sub_sub_cancel]
  have hh := mode_iff.mp (normalized_data_mode hq h)
  refine ⟨mode_iff.mpr ⟨hh.1,hh.2.1,hh.2.2.1,
    (angular n).add_mem hh.2.2.2 (corr_mode n (prs x))⟩, ?_⟩
  intro i
  have hd := Graph.weak_add (Graph.weak_add (x.property.2.2.1 0 i 0)
    (x.property.2.2.1 1 i 1)) (corr_weak n (prs x) i)
  rw [add_zero] at hd
  exact hd

end Pipeflow.Graph
