/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalExistDomain

noncomputable section
namespace Pipeflow.Modal
open MeasureTheory Complex


/-- Scalar Dirichlet H² field, two first derivatives and Laplacian. -/
def jet {V : Type} [Add V] (δ : Prop → Fin 2 → V → V → Prop) (f g h l : V) : Prop :=
  δ True 0 f g ∧ δ True 1 f h ∧
  ∃ x y z w, δ False 0 g x ∧ δ False 1 g y ∧
    δ False 0 h z ∧ δ False 1 h w ∧ l = x + w

/-- The parameter-dependent Stokes problem with zero divergence and
normalized pressure at zero axial frequency. -/
def stokes {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (δ : Prop → Fin 2 → V → V → Prop) (mean : V → ℂ)
    (b a : ℝ) (f u : PiLp 2 (fun _ : Fin 3 => V)) (p : V) : Prop :=
  ∃ (g h l : Fin 3 → V) (q r : V),
    (∀ i, jet δ (u i) (g i) (h i) (l i)) ∧
    δ False 0 p q ∧ δ False 1 p r ∧
    (a = 0 → mean p = 0) ∧
    g 0 + h 1 + (I * a) • u 2 = 0 ∧
    f 0 = ((b : ℂ) + (a : ℂ)^2) • u 0 - l 0 + q ∧
    f 1 = ((b : ℂ) + (a : ℂ)^2) • u 1 - l 1 + r ∧
    f 2 = ((b : ℂ) + (a : ℂ)^2) • u 2 - l 2 + (I * a) • p

variable {f g h l f' g' h' l' : DiscScalar}

theorem jet_smul (hj : jet DiscD f g h l) (a : ℂ) :
    jet DiscD (a • f) (a • g) (a • h) (a • l) := by
  obtain ⟨d₀, d₁, x, y, z, w, hx, hy, hz, hw, rfl⟩ := hj
  exact ⟨weak_smul d₀ a, weak_smul d₁ a, _, _, _, _, weak_smul hx a,
    weak_smul hy a, weak_smul hz a, weak_smul hw a, smul_add _ _ _⟩

theorem jet_add (hj : jet DiscD f g h l) (hk : jet DiscD f' g' h' l') :
    jet DiscD (f + f') (g + g') (h + h') (l + l') := by
  obtain ⟨d₀, d₁, x, y, z, w, hx, hy, hz, hw, rfl⟩ := hj
  obtain ⟨e₀, e₁, u, v, a, b, hu, hv, ha, hb, rfl⟩ := hk
  exact ⟨weak_add d₀ e₀, weak_add d₁ e₁, _, _, _, _, weak_add hx hu,
    weak_add hy hv, weak_add hz ha, weak_add hw hb, by abel⟩

theorem jet_sub (hj : jet DiscD f g h l) (hk : jet DiscD f' g' h' l') :
    jet DiscD (f - f') (g - g') (h - h') (l - l') := by
  simpa [sub_eq_add_neg] using jet_add hj (jet_smul hk (-1))

theorem jet_pull (hj : jet DiscD f g h l) (t : ℝ) :
    jet DiscD (pull t f) (C t • pull t g + D t • pull t h)
      (C t • pull t h - D t • pull t g) (pull t l) := by
  obtain ⟨d₀, d₁, x, y, z, w, hx, hy, hz, hw, rfl⟩ := hj
  have a := weak_pull_zero hx hy t
  have b := weak_pull_one hx hy t
  have c := weak_pull_zero hz hw t
  have d := weak_pull_one hz hw t
  refine ⟨weak_pull_zero d₀ d₁ t, weak_pull_one d₀ d₁ t, _, _, _, _,
    weak_add (weak_smul a (C t)) (weak_smul c (D t)),
    weak_add (weak_smul b (C t)) (weak_smul d (D t)),
    weak_sub (weak_smul c (C t)) (weak_smul a (D t)),
    weak_sub (weak_smul d (C t)) (weak_smul b (D t)), ?_⟩
  rw [map_add]
  match_scalars <;> first | ring1 | linear_combination -Complex.cos_sq_add_sin_sq (t : ℂ)

variable {a b : ℝ} {F u : Vel} {p : DiscScalar}

theorem stokes_smul (hs : stokes DiscD (test (fun _ => 1)) b a F u p) (z : ℂ) :
    stokes DiscD (test (fun _ => 1)) b a (z • F) (z • u) (z • p) := by
  obtain ⟨g, h, L, q, r, H, hq, hr, hp, hd, e₀, e₁, e₂⟩ := hs
  refine ⟨z • g, z • h, z • L, z • q, z • r, fun i => jet_smul (H i) z,
    weak_smul hq z, weak_smul hr z, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha
    change test (fun _ => 1) (z • p) = 0
    rw [test_smul, show test (fun _ => 1) p = 0 from hp ha, mul_zero]
  · simp only [Pi.smul_apply, PiLp.smul_apply]
    rw [smul_comm (I * a) z, ← smul_add, ← smul_add, hd, smul_zero]
  all_goals
    simp only [Pi.smul_apply, PiLp.smul_apply, e₀, e₁, e₂]
    module

theorem stokes_pull (hs : stokes DiscD (test (fun _ => 1)) b a F u p) (t : ℝ) :
    stokes DiscD (test (fun _ => 1)) b a (act t F) (act t u) (pull t p) := by
  obtain ⟨g, h, L, q, r, H, hq, hr, hp, hd, e₀, e₁, e₂⟩ := hs
  let G (j : Fin 3) := C t • pull t (g j) + D t • pull t (h j)
  let K (j : Fin 3) := C t • pull t (h j) - D t • pull t (g j)
  let rot (f : Fin 3 → DiscScalar) : Fin 3 → DiscScalar :=
    ![C t • f 0 + D t • f 1, C t • f 1 - D t • f 0, f 2]
  refine ⟨rot G, rot K, rot (fun j => pull t (L j)), _, _, ?_,
    weak_pull_zero hq hr t, weak_pull_one hq hr t, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact jet_add (jet_smul (jet_pull (H 0) t) (C t)) (jet_smul (jet_pull (H 1) t) (D t))
    · exact jet_sub (jet_smul (jet_pull (H 1) t) (C t)) (jet_smul (jet_pull (H 0) t) (D t))
    · exact jet_pull (H 2) t
  · intro ha
    change test (fun _ => 1) (pull t p) = 0
    rw [test_pull]
    exact hp ha
  · have hz : pull t (g 0 + h 1 + (I * a) • u 2) = 0 := by rw [hd, map_zero]
    refine Eq.trans ?_ hz
    simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, G, K, act_two, map_add, map_smul]
    match_scalars <;> first | ring1 | linear_combination Complex.cos_sq_add_sin_sq (t : ℂ)
  · change act t F 0 = ((b : ℂ) + (a : ℂ)^2) • act t u 0 - (C t • pull t (L 0) + D t • pull t (L 1)) + _
    rw [act_zero, act_zero, e₀, e₁]
    simp only [map_add, map_sub, map_smul]
    module
  · change act t F 1 = ((b : ℂ) + (a : ℂ)^2) • act t u 1 - (C t • pull t (L 1) - D t • pull t (L 0)) + _
    rw [act_one, act_one, e₀, e₁]
    simp only [map_add, map_sub, map_smul]
    module
  · change act t F 2 = ((b : ℂ) + (a : ℂ)^2) • act t u 2 - pull t (L 2) + _
    rw [act_two, act_two, e₂, map_add, map_sub, map_smul, map_smul]

theorem stokes_sector (n : ℤ) (S : Vel → Vel) (P : Vel → DiscScalar)
    (hs : ∀ f, stokes DiscD (test (fun _ => 1)) b a f (S f) (P f))
    (hu : ∀ f u p, stokes DiscD (test (fun _ => 1)) b a f u p → u = S f ∧ p = P f)
    (f : Vel) (hf : f ∈ sector n) :
    S f ∈ sector n ∧ ∀ t, pull t (P f) = chi n t • P f := by
  have h (t : ℝ) : act t (S f) = chi n t • S f ∧ pull t (P f) = chi n t • P f := by
    have hrot := stokes_pull (hs f) t
    rw [mem_sector.mp hf t] at hrot
    have h₀ := hu _ _ _ hrot
    have h₁ := hu _ _ _ (stokes_smul (hs f) (chi n t))
    exact ⟨h₀.1.trans h₁.1.symm, h₀.2.trans h₁.2.symm⟩
  exact ⟨mem_sector.mpr fun t => (h t).1, fun t => (h t).2⟩

end Pipeflow.Modal
