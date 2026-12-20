/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.FourierPipeVector
import Pipeflow.FourierPipeClosure

/-! Scalar weak derivatives, and the action of a partial transform on vector fields. -/
noncomputable section
namespace Pipeflow.FourierPipe
open MeasureTheory Modal Complex

variable {P : Pipe}

def ScalarD (w : Prop) (i : Fin 3) (f g : PipeScalar P) : Prop :=
  ∀ φ, Test P φ → (w ∨ tsupport φ ⊆ pipe) →
    (∫ x, φ x * g x ∂P.μ) = -∫ x, partialD i φ x * f x ∂P.μ

lemma integrate_comp (φ : Point → ℂ) (u : Velocity P) (j : Fin 3) :
    (∫ x, φ x * comp j u x ∂P.μ) = ∫ x, φ x * u x j ∂P.μ := by
  apply integral_congr_ae
  filter_upwards [comp_ae j u] with x hx using congrArg (φ x * ·) hx

lemma weak_comp {w : Prop} {i : Fin 3} {u v : Velocity P} (h : WeakD w i u v)
    (j : Fin 3) : ScalarD w i (comp j u) (comp j v) := by
  intro φ ht hw
  rw [integrate_comp, integrate_comp]
  exact h φ ht hw j

variable (S : PipeScalar P →ₗᵢ[ℂ] Lp DiscScalar 2 (axialMeasure P))
  (hx : ∀ (w : Prop) (i : Fin 2) (f g : PipeScalar P), ScalarD w i.castSucc f g →
    ∀ᵐ a ∂axialMeasure P, DiscD w i (S f a) (S g a))
  (hz : ∀ f g : PipeScalar P, ScalarD False 2 f g →
    ∀ᵐ a ∂axialMeasure P, S g a = (I * a) • S f a)

include hx in
lemma transverse {w : Prop} {i : Fin 2} {u v : Velocity P} (h : WeakD w i.castSucc u v) :
    ∀ᵐ a ∂axialMeasure P, ∀ j, DiscD w i (axial S u a j) (axial S v a j) := by
  filter_upwards [axial_comp S u, axial_comp S v,
    ae_all_iff.mpr fun j => hx w i _ _ (weak_comp h j)] with a hu hv ha
  intro j
  rw [hu, hv]
  exact ha j

include hz in
lemma longitudinal {w : Prop} {u v : Velocity P} (h : WeakD w 2 u v) :
    ∀ᵐ a ∂axialMeasure P, axial S v a = (I * a) • axial S u a := by
  have h' : WeakD False 2 u v := fun φ ht hw => h φ ht (.inr (hw.resolve_left id))
  filter_upwards [axial_comp S u, axial_comp S v,
    ae_all_iff.mpr fun j => hz _ _ (weak_comp h' j)] with a hu hv ha
  apply PiLp.ext
  intro j
  rw [PiLp.smul_apply, hu, hv]
  exact ha j

include hx hz in
lemma transform_gradient (g : Velocity P) (hg : Gradient g) :
    ∀ᵐ a ∂axialMeasure P, axial S g a ∈ gradients a := by
  obtain ⟨f,hf⟩ := hg
  have hw (i) : ScalarD False i f (comp i g) := by
    intro φ ht hs
    rw [integrate_comp]
    exact hf φ ht (hs.resolve_left id) i
  filter_upwards [axial_comp S g, hz _ _ (hw 2),
    ae_all_iff.mpr fun i => hx False i _ _ (hw i.castSucc)] with a h he hd
  rw [mem_gradients]
  refine ⟨S f a, fun i => ?_, ?_⟩
  · rw [h]
    exact hd i
  · rw [h, he]

lemma transform_div (d : Fin 3 → Velocity P)
    (hd : comp 0 (d 0) + comp 1 (d 1) + comp 2 (d 2) = 0) :
    ∀ᵐ a ∂axialMeasure P, axial S (d 0) a 0 + axial S (d 1) a 1 + axial S (d 2) a 2 = 0 := by
  let f (i) := S (comp i (d i))
  have he : f 0 + f 1 + f 2 = 0 := by
    unfold f
    rw [← map_add, ← map_add, hd, map_zero]
  filter_upwards [axial_comp S (d 0), axial_comp S (d 1), axial_comp S (d 2),
    Lp.coeFn_add (f 0) (f 1), Lp.coeFn_add (f 0 + f 1) (f 2),
    Lp.coeFn_zero DiscScalar 2 (axialMeasure P)] with a h₀ h₁ h₂ ha hb hc
  rw [h₀,h₁,h₂]
  rw [he] at hb
  simp only [Pi.add_apply, ha, hc, Pi.zero_apply] at hb
  exact hb.symm

end Pipeflow.FourierPipe
