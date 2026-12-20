/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistStokes

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

/-- Restrictions of conjugates of smooth compactly supported functions,
with their first derivatives. Conjugation leaves the test space invariant. -/
def smoothJets {m : ℕ} (Ω : Set (Fin m → ℝ)) :
    Set (Scalar Ω × (Fin m → Scalar Ω)) :=
  {y | ∃ φ : (Fin m → ℝ) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (∀ᵐ x ∂volume.restrict Ω, conj (y.1 x) = φ x) ∧
    ∀ i, ∀ᵐ x ∂volume.restrict Ω, conj (y.2 i x) = fderiv ℝ φ x (Pi.single i 1)}

theorem inner_test {u v : DiscScalar} {φ : DiscPoint → ℂ}
    (h : ∀ᵐ x ∂discMeasure, conj (u x) = φ x) : ⟪u, v⟫_ℂ = test φ v := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [RCLike.inner_apply', hx]

/-- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Corollary 9.8, smooth approximation of W¹ᵖ functions on C¹
domains, with p = 2. -/
theorem green
    (density : ∀ {m : ℕ} (Ω : Set (Fin m → ℝ)), IsOpen Ω → cOne Ω →
      ∀ (f : Scalar Ω) (d : Fin m → Scalar Ω),
      (∀ i, partialOn Ω False i f (d i)) → (f, d) ∈ closure (smoothJets Ω))
    {f g h u v : DiscScalar} (hg : DiscD False 0 f g) (hh : DiscD False 1 f h)
    (i : Fin 2) (hu : DiscD True i u v) :
    ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ := by
  have hd : ∀ i, DiscD False i f (![g, h] i) := by
    intro j
    fin_cases j
    · exact hg
    · exact hh
  have hz := density unitDisc discOpen discCOne f ![g, h] hd
  let A : Set (DiscScalar × (Fin 2 → DiscScalar)) :=
    {y | ⟪y.1, v⟫_ℂ = -⟪y.2 i, u⟫_ℂ}
  have hc : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)
  have hA : smoothJets unitDisc ⊆ A := by
    rintro y ⟨φ, hφ, hs, h₀, h₁⟩
    change ⟪y.1, v⟫_ℂ = -⟪y.2 i, u⟫_ℂ
    exact (inner_test h₀).trans ((hu φ hφ hs (.inl trivial)).trans
      (congrArg Neg.neg (inner_test (h₁ i)).symm))
  exact closure_minimal hA hc hz

section
variable (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
  ∀ i, DiscD True i u v → ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ)
include ibp

theorem lap_pair {f g h l u v w : DiscScalar}
    (hj : jet DiscD f g h l) (hv : DiscD True 0 u v) (hw : DiscD True 1 u w) :
    ⟪l, u⟫_ℂ = -(⟪g, v⟫_ℂ + ⟪h, w⟫_ℂ) := by
  obtain ⟨_, _, x, y, z, r, hx, hy, hz, hr, rfl⟩ := hj
  have h₀ : ⟪g, v⟫_ℂ = -⟪x, u⟫_ℂ := ibp hx hy 0 hv
  have h₁ : ⟪h, w⟫_ℂ = -⟪r, u⟫_ℂ := ibp hz hr 1 hw
  rw [inner_add_left, h₀, h₁]
  abel

theorem lap_symm {f g h l u v w k : DiscScalar} (hj : jet DiscD f g h l)
    (hk : jet DiscD u v w k) : ⟪l, u⟫_ℂ = ⟪f, k⟫_ℂ := by
  rw [lap_pair ibp hj hk.1 hk.2.1, ← inner_conj_symm f k,
    lap_pair ibp hk hj.1 hj.2.1, map_neg, map_add, inner_conj_symm, inner_conj_symm]

theorem pressure_pair {p q r : DiscScalar} {a : ℝ} {u : Vel} {g h : DiscScalar}
    (hq : DiscD False 0 p q) (hr : DiscD False 1 p r)
    (hg : DiscD True 0 (u 0) g) (hh : DiscD True 1 (u 1) h)
    (hd : g + h + (I * a) • u 2 = 0) :
    ⟪q, u 0⟫_ℂ + ⟪r, u 1⟫_ℂ + ⟪(I * a) • p, u 2⟫_ℂ = 0 := by
  have h₀ : ⟪p, g⟫_ℂ = -⟪q, u 0⟫_ℂ := ibp hq hr 0 hg
  have h₁ : ⟪p, h⟫_ℂ = -⟪r, u 1⟫_ℂ := ibp hq hr 1 hh
  have he : ⟪p, g + h + (I * a) • u 2⟫_ℂ = 0 := by rw [hd, inner_zero_right]
  rw [inner_add_right, inner_add_right, h₀, h₁, inner_smul_right] at he
  rw [inner_smul_left, map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination -he

theorem stokes_symm {a b : ℝ} {f g u v : Vel} {p q : DiscScalar}
    (hu : stokes DiscD (test (fun _ => 1)) b a f u p)
    (hv : stokes DiscD (test (fun _ => 1)) b a g v q) :
    ⟪u, g⟫_ℂ = ⟪f, v⟫_ℂ := by
  obtain ⟨x, y, l, r, s, hj, hr, hs, _, hd, hf₀, hf₁, hf₂⟩ := hu
  obtain ⟨X, Y, L, R, S, hk, hR, hS, _, hD, hg₀, hg₁, hg₂⟩ := hv
  have hp := pressure_pair ibp (u := v) hr hs (hk 0).1 (hk 1).2.1 hD
  have hq := congrArg (conj : ℂ → ℂ) (pressure_pair ibp (u := u) hR hS
    (hj 0).1 (hj 1).2.1 hd)
  simp only [map_add, inner_conj_symm, map_zero] at hq
  simp only [PiLp.inner_apply, Fin.sum_univ_three, hf₀, hf₁, hf₂, hg₀, hg₁, hg₂,
    inner_add_right, inner_add_left, inner_sub_right, inner_sub_left]
  rw [lap_symm ibp (hj 0) (hk 0), lap_symm ibp (hj 1) (hk 1), lap_symm ibp (hj 2) (hk 2)]
  simp only [inner_smul_left, inner_smul_right, map_add, map_pow, Complex.conj_ofReal] at hp hq ⊢
  linear_combination hq - hp

end

theorem continuous_solution (S : Vel → Vel) (symm : ∀ f g, ⟪S f, g⟫_ℂ = ⟪f, S g⟫_ℂ)
    (K : ℝ) (hk : ∀ f, ‖S f‖ ≤ K * ‖f‖) :
    ∃ T : Vel →L[ℂ] Vel, ∀ f, T f = S f := by
  let T : Vel →ₗ[ℂ] Vel := {
    toFun := S
    map_add' := fun x y => ext_inner_right ℂ fun v => by
      rw [symm, inner_add_left, inner_add_left, symm, symm]
    map_smul' := fun z x => ext_inner_right ℂ fun v => by
      simp only [RingHom.id_apply, symm, inner_smul_left] }
  exact ⟨T.mkContinuous K hk, fun _ => rfl⟩

end Pipeflow.Modal
