/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphEnergy
import Pipeflow.EnergyCartesian

/-! # Weak Cartesian equations for the energy eigenvector -/

namespace Pipeflow.EnergyProof
open Graph Modal MeasureTheory Complex

private lemma pressure_ae {n : ℤ} (a : ℝ) (z : Graph.domain n) (j : Fin 3) :
    ∀ᵐ x ∂discMeasure, press a (Graph.scale 81 z) j x =
      81 * ![dp z 0 x, dp z 1 x, I * a * prs z x] j := by
  let p := planar ((81 : ℂ) • dp z) j
  let q := Graph.axial ((81 : ℂ) • prs z) j
  have e : press a (Graph.scale 81 z) j = p - (-(I * a)) • q := by
    rw [neg_smul, sub_neg_eq_add]
    rfl
  have g := grad_ae 81 a z j
  push_cast at g
  filter_upwards [g, Lp.coeFn_sub p ((-(I * a)) • q)] with x hx h
  rw [e, h, Pi.sub_apply]
  exact hx

private lemma component (t a : ℝ) (u f p d e : ℂ)
    (h : 81 * f = (↑(81 * t + a^2 : ℝ) : ℂ) * u - (d + e) + 81 * p) :
    (t : ℂ) * u - f + p = (d + e - (a : ℂ)^2 * u) / 81 := by
  push_cast at h
  rw [eq_div_iff (by norm_num : (81 : ℂ) ≠ 0)]
  linear_combination -h

theorem weak {n : ℤ} {a t : ℝ} {y : Graph.domain n} {S : Vel →L[ℂ] Vel}
    (hS : ∀ (u : Vel) (j : Fin 3), ∀ᵐ x ∂discMeasure, S u j x =
      ![(x 0 : ℂ) * u 2 x, (x 1 : ℂ) * u 2 x, (x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x] j)
    (hd : du y 0 0 + du y 1 1 = (-(I * a)) • vel y 2)
    (he : (81 : ℂ) • S (toVel (vel y)) = (↑(81 * t + a^2 : ℝ) : ℂ) • toVel (vel y) -
      toVel (lap y) + toVel (press a y)) :
    ∀ᵐ x ∂discMeasure,
      let y := Graph.scale (81 : ℂ)⁻¹ y
      let u := Graph.vel y
      let W := (x 0 : ℂ) * u 0 x + (x 1 : ℂ) * u 1 x
      let F : Fin 3 → ℂ := ![(x 0 : ℂ) * u 2 x, (x 1 : ℂ) * u 2 x, W]
      let G : Fin 3 → ℂ := ![Graph.dp y 0 x, Graph.dp y 1 x, I * a * Graph.prs y x]
      Graph.du y 0 0 x + Graph.du y 1 1 x + I * a * u 2 x = 0 ∧
      ∀ j : Fin 3, (t : ℂ) * u j x - F j + G j =
        (Graph.ddu y 0 0 j x + Graph.ddu y 1 1 j x - (a : ℂ)^2 * u j x) / 81 := by
  dsimp only
  rw [Filter.eventually_and]
  refine ⟨(Graph.div_iff a y).mp hd, ae_all_iff.mpr ?_⟩
  intro j
  let c : ℂ := ↑(81 * t + a^2 : ℝ)
  let u := vel y j
  let f := S (toVel (vel y)) j
  let d := ddu y 0 0 j
  let e := ddu y 1 1 j
  have hj : (81 : ℂ) • f = c • u - (d + e) + press a y j :=
    congrArg (fun v : Vel => v j) he
  have hp := pressure_ae a (Graph.scale (81 : ℂ)⁻¹ y) j
  rw [Graph.scale_inv _ (by norm_num)] at hp
  filter_upwards [(Graph.scalar_iff _ _).mp hj, Lp.coeFn_smul (81 : ℂ) f,
    Lp.coeFn_add (c • u - (d + e)) (press a y j), Lp.coeFn_sub (c • u) (d + e),
    Lp.coeFn_smul c u, Lp.coeFn_add d e, hS (toVel (vel y)) j, hp]
    with x hx hf ha hs hu hl hF hP
  change f x = _ at hF
  simp only [hf, ha, hs, hu, hl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, hF, hP] at hx
  exact component t a (u x) _ _ (d x) (e x) hx

end Pipeflow.EnergyProof
