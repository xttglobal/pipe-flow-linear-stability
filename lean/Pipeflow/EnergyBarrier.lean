/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergySolver
import Pipeflow.EnergyWeak
import Pipeflow.EnergySymmetry
import Pipeflow.EnergyNorm

/-! # The shifted inverse bound from the two determinant tests -/

namespace Pipeflow.EnergyProof
open Graph Modal Complex MeasureTheory Set
open scoped InnerProductSpace

theorem barrier
    (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
      ∀ i, DiscD True i u v → ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ)
    (hreg : ∀ (a t : ℝ) (n : ℤ) (y : Graph.domain n), Graph.vel y ≠ 0 →
      (∀ᵐ x ∂discMeasure,
      let u := Graph.vel y
      let W := (x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x
      let F : Fin 3 → ℂ := ![(x 0 : ℂ)*u 2 x, (x 1 : ℂ)*u 2 x, W]
      let G : Fin 3 → ℂ := ![Graph.dp y 0 x, Graph.dp y 1 x, Complex.I * a * Graph.prs y x]
      Graph.du y 0 0 x + Graph.du y 1 1 x + Complex.I * a * u 2 x = 0 ∧
      ∀ j : Fin 3, (t:ℂ) * u j x - F j + G j =
        (Graph.ddu y 0 0 j x + Graph.ddu y 1 1 j x - (a : ℂ)^2 * u j x) / 81) →
    EnergyEigen a n t)
    {n : ℤ} (hn : n ≠ 0) (hl : IsCompactOperator (low n))
    (hb : ∀ y : target n, ∃! x : domain n, principal n x = y)
    (a : ℝ)
    (hexcl : ∀ b ∈ Icc (0:ℝ) |a|, ∀ t, (-1/2000:ℝ) ≤ t → (b = 0 ∨ t = -1/2000) →
       EnergyEigen b (n.natAbs:ℤ) t → False) :
    ∀ (x : domain n) (f : sector n), drive (toVel (vel x)) + (81:ℂ) • (f : Vel) =
        (a : ℂ)^2 • toVel (vel x) - toVel (lap x) + toVel (press a x) →
      du x 0 0 + du x 1 1 = (-(I * a)) • vel x 2 →
      (shift - (-1/2000)) * ‖toVel (vel x)‖^2 ≤ (⟪toVel (vel x),(f : Vel)⟫_ℂ).re := by
  haveI : CompleteSpace (sector n) := completeSpace_coe_iff_isComplete.mpr (sectorClosed n).isComplete
  obtain ⟨X,hX,hpos,hsolve⟩ := solver ibp hn hl hb
  let σ : ℝ → ℝ := if a < 0 then (fun b => -b) else id
  have hc : Continuous σ := by unfold σ; split <;> fun_prop
  have hs : σ |a| = a := by
    unfold σ
    split
    · rename_i h; simp only [abs_of_neg h, neg_neg]
    · rename_i h; exact abs_of_nonneg (le_of_not_gt h)
  have hσ (b : ℝ) (hb : 0 ≤ b) : |σ b| = b := by
    unfold σ
    split <;> simp only [abs_neg, id_eq, abs_of_nonneg hb]
  let F (b : ℝ) := (readVel n).comp (X (σ b))
  have hf : Continuous F := continuous_const.clm_comp (hX.comp hc)
  have ht : (-1/2000:ℝ) < shift := by unfold shift; linarith only [norm_nonneg shearOp]
  have check : ∀ b ∈ Icc (0:ℝ) |a|, ∀ t, (-1/2000:ℝ) ≤ t → t < shift →
      (b = 0 ∨ t = -1/2000) → ∀ f, f ≠ 0 → F b f = (((shift-t)⁻¹:ℝ):ℂ) • f → False := by
    intro b hb t ht hlt hd f hne heig
    let y := X (σ b) f
    obtain ⟨he,hdiv⟩ := (hsolve (σ b) y f).mp rfl
    have hu : vel y ≠ 0 := by
      intro hz
      have hk : F b f = 0 := Subtype.ext (show toVel (vel y) = 0 by rw [hz,map_zero])
      exact hne ((smul_eq_zero.mp (heig.symm.trans hk)).resolve_left
        (ofReal_ne_zero.mpr (inv_ne_zero (sub_pos.mpr hlt).ne')))
    have h := hreg (σ b) t n (Graph.scale (81:ℂ)⁻¹ y) hu
       (weak EnergyProof.shear_ae hdiv (recover (x := y) hlt heig he))
    have h' := energySymmetry h
    rw [hσ b hb.1] at h'
    exact hexcl b hb t ht hd h'
  intro x f he hd
  have h := EnergyNorm.crossing (abs_nonneg a) ht F hf.continuousOn (fun b _ => hpos (σ b))
    (fun b _ => (read_compact hl).comp_clm (X (σ b))) check f
  have hx : F |a| f = readVel n x := by
    change readVel n (X (σ |a|) f) = _
    rw [hs,(hsolve a x f).mpr ⟨he,hd⟩]
  rw [hx] at h
  exact h

end Pipeflow.EnergyProof
