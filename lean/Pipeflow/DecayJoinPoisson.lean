/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphSolver
import Pipeflow.ModalExistEigen
import Pipeflow.ModalExistGreen

/-! # The compact inverse of the scalar Dirichlet Laplacian in one angular sector -/

noncomputable section
namespace Pipeflow.DecayWork
open MeasureTheory Complex Modal Graph

lemma scalar_inverse
    (hs : ∀ f : DiscVector, ∀ g : DiscScalar, (∃ d : Grad, ∀ i, DiscD False i g (d i)) →
      total g = 0 → ∃! z, normalized f g z)
    (n : ℤ) (hl : IsCompactOperator (low n)) :
    ∃ K : angular n →L[ℂ] angular n, IsCompactOperator K ∧
      ∀ f, ∃ g h, jet DiscD (K f).val g h (-f.val) := by
  obtain ⟨S,hS⟩ := inverse_on (principal n) (target n) (principal_bijective hs n)
  let B : angular n →L[ℂ] target n := {
    toFun f := ⟨(Graph.axial f,0,0), axial_mode f.property ((angular n).zero_mem),
      fun _ => Graph.weak_zero⟩
    map_add' f g := by apply Subtype.ext; simp [Prod.mk_add_mk]
    map_smul' c f := by apply Subtype.ext; simp [Prod.smul_mk]
    cont := by fun_prop }
  let X := S.comp B
  let P : Data →L[ℂ] DiscScalar := (ContinuousLinearMap.proj 2).comp
    (ContinuousLinearMap.fst ℂ DiscVector (DiscScalar × Grad))
  let L := P.comp ((low n).comp X)
  have hm (f) : L f ∈ angular n := (mode_iff.mp (X f).property.1).2.2.1
  refine ⟨L.codRestrict (angular n) hm,
    ((hl.comp_clm X).clm_comp P).codRestrict hm (closed_angular n), ?_⟩
  intro f
  let x := X f
  have he : principal n x = (B f).val := (hS _ _).mp rfl
  have h₂ : 0 - (ddu x 0 0 2 + ddu x 1 1 2) = f.val :=
    congrArg (fun y : Data => y.1 2) he
  refine ⟨du x 0 2,du x 1 2,x.property.2.1 0 2,x.property.2.1 1 2,
    ddu x 0 0 2,ddu x 0 1 2,ddu x 1 0 2,ddu x 1 1 2,x.property.2.2.1 0 0 2,
    x.property.2.2.1 0 1 2,x.property.2.2.1 1 0 2,x.property.2.2.1 1 1 2,?_⟩
  rw [← h₂, zero_sub, neg_neg]

/-- An eigenvector of the scalar inverse gives a purely axial heat mode.
There is no restriction on its angular order. -/
lemma heat_eigen {R : ℝ} {n : ℤ} {μ : ℂ} {v g h f : DiscScalar}
    (hm : v ∈ angular n) (hv : v ≠ 0) (hj : jet DiscD v g h (-f))
    (he : v = μ • f) (hμ : μ ≠ 0) : Eigen R 0 n (-(μ * R)⁻¹) := by
  obtain ⟨dd,hdd,hl⟩ := unpack_jet hj
  have hd (i : Fin 2) : DiscD True i v (![g,h] i) := by
    fin_cases i
    · exact hj.1
    · exact hj.2.1
  refine ⟨Graph.axial v,0,fun i => Graph.axial (![g,h] i),fun i k => Graph.axial (dd i k),
    0, fun e => hv (congrFun e 2), axial_mode hm ((angular n).zero_mem),
    ?_, ?_, fun _ => Graph.weak_zero, ?_⟩
  · intro i j
    fin_cases j
    · exact Graph.weak_zero
    · exact Graph.weak_zero
    · exact hd i
  · intro i k j
    fin_cases j
    · exact Graph.weak_zero
    · exact Graph.weak_zero
    · exact hdd i k
  have hs : dd 0 0 + dd 1 1 = (-μ⁻¹) • v := by
    rw [← hl,he,smul_smul,neg_mul,inv_mul_cancel₀ hμ,neg_one_smul]
  have ha := Lp.coeFn_add (dd 0 0) (dd 1 1)
  rw [hs] at ha
  filter_upwards [ha, Lp.coeFn_smul (-μ⁻¹) v, Lp.coeFn_zero ℂ 2 discMeasure] with x hx hy hz
  rw [hy, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hx
  change (0 : DiscScalar) x = 0 at hz
  simp at hz
  constructor
  · change (0 : DiscScalar) x + (0 : DiscScalar) x + I * ((0 : ℝ) : ℂ) * v x = 0
    simp [hz]
  intro j
  fin_cases j <;> simp [Graph.axial, hz, ← hx, div_eq_mul_inv]
  ring

end Pipeflow.DecayWork
