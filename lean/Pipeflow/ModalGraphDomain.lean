/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphWeak
import Pipeflow.ModalExistRotation

/-! # Closed angular subspaces on the disc -/

noncomputable section
namespace Pipeflow.Graph
open MeasureTheory Set Complex
open Modal (chi pull pull_ae rotMP)

def angular (n : ℤ) : Submodule ℂ DiscScalar :=
  ⨅ t : ℝ, (pull t - chi n t • ContinuousLinearMap.id ℂ DiscScalar).ker

variable {n : ℤ} {f p q : DiscScalar} {u v : DiscVector}

lemma mem_angular : f ∈ angular n ↔ ∀ t, pull t f = chi n t • f := by
  simp [angular, Submodule.mem_iInf, sub_eq_zero]

lemma closed_angular (n : ℤ) : IsClosed (angular n : Set DiscScalar) := by
  rw [show (angular n : Set DiscScalar) = ⋂ t : ℝ, {g | pull t g = chi n t • g} by
    ext g
    simp [mem_angular]]
  exact isClosed_iInter fun t =>
    isClosed_eq (pull t).continuous (chi n t • ContinuousLinearMap.id ℂ DiscScalar).continuous

lemma angular_iff {φ : DiscPoint → ℂ} (he : ⇑f =ᵐ[discMeasure] φ) :
    Angular n φ ↔ f ∈ angular n := by
  rw [mem_angular]
  constructor
  · intro h t
    apply Lp.ext
    filter_upwards [h t, he, (rotMP t).quasiMeasurePreserving.ae he, pull_ae t f,
      Lp.coeFn_smul (chi n t) f] with x ht hf hr hp hs
    exact hp.trans (hr.trans (ht.trans ((congrArg (chi n t * ·) hf.symm).trans hs.symm)))
  · intro h t
    have hp := pull_ae t f
    rw [h t] at hp
    filter_upwards [hp, he, (rotMP t).quasiMeasurePreserving.ae he,
      Lp.coeFn_smul (chi n t) f] with x ht hf hr hs
    exact hr.symm.trans (ht.symm.trans (hs.trans (congrArg (chi n t * ·) hf)))

lemma scalar_mode : Angular n f ↔ f ∈ angular n := angular_iff (Filter.EventuallyEq.rfl)

lemma mode_iff : ModeType n u p ↔
    u 0 + I • u 1 ∈ angular (n+1) ∧ u 0 - I • u 1 ∈ angular (n-1) ∧
    u 2 ∈ angular n ∧ p ∈ angular n := by
  have hp : ⇑(u 0 + I • u 1) =ᵐ[discMeasure] fun x => u 0 x + I * u 1 x := by
    filter_upwards [Lp.coeFn_add (u 0) (I • u 1), Lp.coeFn_smul I (u 1)]
      with x ha hb using ha.trans (congrArg (u 0 x + ·) hb)
  have hm : ⇑(u 0 - I • u 1) =ᵐ[discMeasure] fun x => u 0 x - I * u 1 x := by
    filter_upwards [Lp.coeFn_sub (u 0) (I • u 1), Lp.coeFn_smul I (u 1)]
      with x ha hb using ha.trans (congrArg (u 0 x - ·) hb)
  rw [ModeType, angular_iff hp, angular_iff hm, scalar_mode, scalar_mode]

lemma mode_zero : ModeType n 0 0 := by simp [mode_iff]

lemma mode_add (h : ModeType n u p) (k : ModeType n v q) : ModeType n (u + v) (p + q) := by
  rw [mode_iff] at *
  simp only [Pi.add_apply, smul_add]
  rw [add_add_add_comm, add_sub_add_comm]
  exact ⟨(angular _).add_mem h.1 k.1, (angular _).add_mem h.2.1 k.2.1,
    (angular _).add_mem h.2.2.1 k.2.2.1, (angular _).add_mem h.2.2.2 k.2.2.2⟩

lemma mode_smul (c : ℂ) (h : ModeType n u p) : ModeType n (c • u) (c • p) := by
  rw [mode_iff] at *
  simp only [Pi.smul_apply, smul_comm I c, ← smul_add, ← smul_sub]
  exact ⟨(angular _).smul_mem c h.1, (angular _).smul_mem c h.2.1,
    (angular _).smul_mem c h.2.2.1, (angular _).smul_mem c h.2.2.2⟩

lemma mode_pressure (c : ℂ) (h : ModeType n u p) : ModeType n u (c • p) := by
  rw [mode_iff] at *
  exact ⟨h.1, h.2.1, h.2.2.1, (angular _).smul_mem c h.2.2.2⟩

lemma closed_mode {E : Type} [TopologicalSpace E] {U : E → DiscVector}
    {P : E → DiscScalar} (hu : Continuous U) (hp : Continuous P) :
    IsClosed {x | ModeType n (U x) (P x)} := by
  simp only [mode_iff, setOf_and]
  have pre {k : ℤ} {F : E → DiscScalar} (hc : Continuous F) : IsClosed {x | F x ∈ angular k} :=
    (closed_angular k).preimage hc
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  all_goals apply pre; fun_prop

/-- Fields with their first and second derivative witnesses from `Eigen`. -/
abbrev Jet := DiscVector × DiscScalar × (Fin 2 → DiscVector) ×
  (Fin 2 → Fin 2 → DiscVector) × (Fin 2 → DiscScalar)

abbrev vel (x : Jet) := x.1
abbrev prs (x : Jet) := x.2.1
abbrev du (x : Jet) := x.2.2.1
abbrev ddu (x : Jet) := x.2.2.2.1
abbrev dp (x : Jet) := x.2.2.2.2

def domain (n : ℤ) : Submodule ℂ Jet where
  carrier := {x | ModeType n (vel x) (prs x) ∧
    (∀ i j, DiscD True i (vel x j) (du x i j)) ∧
    (∀ i k j, DiscD False k (du x i j) (ddu x i k j)) ∧
    (∀ i, DiscD False i (prs x) (dp x i))}
  zero_mem' := ⟨mode_zero, fun _ _ => weak_zero, fun _ _ _ => weak_zero, fun _ => weak_zero⟩
  add_mem' := fun h k => ⟨mode_add h.1 k.1, fun i j => weak_add (h.2.1 i j) (k.2.1 i j),
    fun i l j => weak_add (h.2.2.1 i l j) (k.2.2.1 i l j),
    fun i => weak_add (h.2.2.2 i) (k.2.2.2 i)⟩
  smul_mem' := fun c _ h => ⟨mode_smul c h.1, fun i j => weak_smul c (h.2.1 i j),
    fun i l j => weak_smul c (h.2.2.1 i l j), fun i => weak_smul c (h.2.2.2 i)⟩

lemma domain_closed (n : ℤ) : IsClosed (domain n : Set Jet) := by
  change IsClosed {x : Jet | ModeType n (vel x) (prs x) ∧
    (∀ i j, DiscD True i (vel x j) (du x i j)) ∧
    (∀ i k j, DiscD False k (du x i j) (ddu x i k j)) ∧
    (∀ i, DiscD False i (prs x) (dp x i))}
  simp only [setOf_and, setOf_forall, vel, prs, du, ddu, dp]
  refine (closed_mode (by fun_prop) (by fun_prop)).inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun i => isClosed_iInter fun j => weak_closed (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun j =>
      weak_closed (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => weak_closed (by fun_prop) (by fun_prop)

instance (n : ℤ) : CompleteSpace (domain n) :=
  completeSpace_coe_iff_isComplete.mpr (domain_closed n).isComplete

/-- The Stokes data include the two derivatives of the prescribed divergence. -/
abbrev Data := DiscVector × DiscScalar × (Fin 2 → DiscScalar)

def target (n : ℤ) : Submodule ℂ Data where
  carrier := {y | ModeType n y.1 y.2.1 ∧ ∀ i, DiscD False i y.2.1 (y.2.2 i)}
  zero_mem' := ⟨mode_zero, fun _ => weak_zero⟩
  add_mem' := fun h k => ⟨mode_add h.1 k.1, fun i => weak_add (h.2 i) (k.2 i)⟩
  smul_mem' := fun c _ h => ⟨mode_smul c h.1, fun i => weak_smul c (h.2 i)⟩

lemma target_closed (n : ℤ) : IsClosed (target n : Set Data) := by
  change IsClosed {y : Data | ModeType n y.1 y.2.1 ∧ ∀ i, DiscD False i y.2.1 (y.2.2 i)}
  simp only [setOf_and, setOf_forall]
  exact (closed_mode continuous_fst continuous_snd.fst).inter
    (isClosed_iInter fun i => weak_closed continuous_snd.fst (by fun_prop))

instance (n : ℤ) : CompleteSpace (target n) :=
  completeSpace_coe_iff_isComplete.mpr (target_closed n).isComplete

end Pipeflow.Graph

