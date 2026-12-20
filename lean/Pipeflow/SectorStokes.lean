/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.SectorStokesSolver
import Pipeflow.ModalExistence
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Modal existence from the planar Stokes and Poisson problems -/

noncomputable section
namespace Pipeflow
open MeasureTheory Modal
open scoped InnerProductSpace ContDiff

namespace Graph

variable {n : ℤ} {a : ℝ}

lemma stokes_of_graph (x : domain n) {f : Vel}
    (h : principal n x = stokesLower n a (low n x) + (f.ofLp, 0)) :
    Modal.stokes DiscD (Modal.test (fun _ => 1)) 1 a f (toVel (vel x)) (prs x) := by
  obtain ⟨he, hd, ht⟩ := stokes_balance x h
  refine ⟨du x 0, du x 1, lap x, dp x 0, dp x 1, fun j =>
    ⟨x.property.2.1 0 j, x.property.2.1 1 j,
      ddu x 0 0 j, ddu x 0 1 j, ddu x 1 0 j, ddu x 1 1 j,
      x.property.2.2.1 0 0 j, x.property.2.2.1 0 1 j,
      x.property.2.2.1 1 0 j, x.property.2.2.1 1 1 j, rfl⟩,
    x.property.2.2.2 0, x.property.2.2.2 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha
    simpa only [total_eq, Modal.test, one_mul] using ht ha
  · change du x 0 0 + du x 1 1 + (Complex.I * a) • vel x 2 = 0
    rw [hd, neg_smul, neg_add_cancel]
  · have hp : press a x 0 = dp x 0 := by
      change dp x 0 + (Complex.I * a) • (0 : DiscScalar) = _
      rw [smul_zero, add_zero]
    simpa only [Complex.ofReal_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hp]
      using! congrFun he 0
  · have hp : press a x 1 = dp x 1 := by
      change dp x 1 + (Complex.I * a) • (0 : DiscScalar) = _
      rw [smul_zero, add_zero]
    simpa only [Complex.ofReal_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hp]
      using! congrFun he 1
  · have hp : press a x 2 = (Complex.I * a) • prs x := zero_add _
    simpa only [Complex.ofReal_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hp]
      using! congrFun he 2

lemma graph_h2 {r : ℝ} (x : domain n) (hx : ‖x‖ ≤ r) (j : Fin 3) :
    vel x j ∈ h2Ball unitDisc r := by
  have hu := (norm_fst_le (x : Jet)).trans hx
  have h₂ := (norm_snd_le (x : Jet).2).trans ((norm_snd_le (x : Jet)).trans hx)
  have hd := (norm_fst_le (x : Jet).2.2).trans h₂
  have hdd := (norm_fst_le (x : Jet).2.2.2).trans ((norm_snd_le (x : Jet).2.2).trans h₂)
  refine ⟨(norm_le_pi_norm _ j).trans hu, fun i => du x i j, fun i k => ddu x i k j,
    fun i => ⟨weak_interior (x.property.2.1 i j), ?_⟩, fun i k => ⟨x.property.2.2.1 i k j, ?_⟩⟩
  · exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans hd)
  · exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ k).trans
      ((norm_le_pi_norm _ i).trans hdd))

/-- Extend the solution by zero on the orthogonal complement of the sector.
The output remains in the sector, so Green's formula gives symmetry on all forces. -/
lemma stokes_solution
    (ibp : ∀ {f g h u v : DiscScalar}, DiscD False 0 f g → DiscD False 1 f h →
      ∀ i, DiscD True i u v → ⟪f, v⟫_ℂ = -⟪![g, h] i, u⟫_ℂ)
    (a : ℝ) (hl : IsCompactOperator (low n))
    (hb : ∀ y : target n, ∃! x : domain n, principal n x = y) :
    ∃ (S : Vel →L[ℂ] Vel) (K : ℝ), (∀ f g, ⟪S f, g⟫_ℂ = ⟪f, S g⟫_ℂ) ∧
      (∀ f j, S f j ∈ h2Ball unitDisc (K * ‖f‖)) ∧ (∀ f, S f ∈ sector n) ∧
      ∀ f ∈ sector n, ∃ p ∈ angular n,
        Modal.stokes DiscD (Modal.test (fun _ => 1)) 1 a f (S f) p := by
  obtain ⟨U,hU⟩ := stokes_inverse ibp a hl hb
  haveI : CompleteSpace (sector n) := completeSpace_coe_iff_isComplete.mpr (sectorClosed n).isComplete
  let P := (sector n).starProjection
  let F := (toVel.symm.toContinuousLinearMap.comp P).prod (0 : Vel →L[ℂ] (DiscScalar × Grad))
  have hF (f : Vel) : F f ∈ target n :=
    ⟨mode_of_sector (p := 0) ((sector n).starProjection_apply_mem f) (fun _ => by simp),
      fun _ => Graph.weak_zero⟩
  let V := U.comp (F.codRestrict (target n) hF)
  let S := toVel.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℂ DiscVector
    (DiscScalar × Grad)).comp ((low n).comp V))
  have hS (f : Vel) : S f ∈ sector n := in_sector (V f).property.1
  have hsol (f : Vel) : Modal.stokes DiscD (Modal.test (fun _ => 1)) 1 a (P f) (S f)
      (prs (V f)) := stokes_of_graph (V f) (hU ⟨F f,hF f⟩)
  refine ⟨S, ‖V‖, ?_, fun f j => graph_h2 (V f) (V.le_opNorm f) j, hS, ?_⟩
  · intro f g
    have hi (u v : Vel) : ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ :=
      (sector n).inner_starProjection_left_eq_right u v
    have hfix (f : Vel) : P (S f) = S f := Submodule.starProjection_eq_self_iff.mpr (hS f)
    have e := stokes_symm ibp (hsol f) (hsol g)
    rwa [← hi (S f) g, hfix, hi f (S g), hfix] at e
  · intro f hf
    refine ⟨prs (V f), (mode_iff.mp (V f).property.1).2.2.2, ?_⟩
    have e := hsol f
    rwa [show P f = f from Submodule.starProjection_eq_self_iff.mpr hf] at e

/-- A scalar with both weak derivatives zero is constant by uniqueness for
the planar problem with normalized pressure. -/
lemma flat_constant (hu : ∃! z, normalized 0 0 z) {f : DiscScalar}
    (h : DiscD False 0 f 0 ∧ DiscD False 1 f 0) : ∃ c : ℂ, f = c • oneField := by
  let c := total f / total oneField
  have hn : normalized 0 0 (0, f - c • oneField) := by
    refine ⟨?_, 0, 0, fun i => ?_, fun j => ?_, zero_add _⟩
    · change total (f - c • oneField) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ total_ne, sub_self]
    · have hi : DiscD False i f 0 := by fin_cases i <;> [exact h.1; exact h.2]
      simpa only [smul_zero, sub_zero] using! Modal.weak_sub hi (Graph.weak_smul c (weak_one i))
    · refine ⟨fun _ => Graph.weak_zero, 0, fun _ _ => Graph.weak_zero, ?_⟩
      simp
  exact ⟨c, sub_eq_zero.mp (congrArg Prod.snd (hu.unique hn normalized_zero))⟩

/-- The axial force r² times an angular polynomial cannot be a pure pressure
gradient. It vanishes at the centre and is nonzero on the positive radius. -/
lemma sector_range (hu : ∃! z, normalized 0 0 z) (S : Vel →L[ℂ] Vel)
    (hs : ∀ f ∈ sector n, ∃ p ∈ angular n,
      Modal.stokes DiscD (Modal.test (fun _ => 1)) 1 a f (S f) p) :
    ∃ f ∈ sector n, S f ≠ 0 := by
  obtain ⟨F, hF, hf, hn⟩ := angularPoly n
  let G (x : DiscPoint) := ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) * F x
  have hG : Continuous G := by unfold G; fun_prop
  have hg : ∀ t x, G (rotate t x) = chi n t * G x := by
    intro t x
    unfold G
    rw [rotRad, hf, mul_left_comm]
  have hm := axial_sector hG hg
  refine ⟨_, hm, fun hz => ?_⟩
  obtain ⟨p, _, he⟩ := hs _ hm
  rw [hz] at he
  obtain ⟨c,hc⟩ := flat_constant hu (zero_response he)
  have hgc : G =ᵐ[discMeasure] (fun _ => c) := by
    refine (onDisc hG).coeFn_toLp.symm.trans ?_
    rw [hc]
    filter_upwards [Lp.coeFn_smul c oneField, one_ae] with x h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, mul_one]
  have e := Measure.eqOn_open_of_ae_eq hgc Graph.discOpen hG.continuousOn continuousOn_const
  have hz' : c = 0 := by simpa [G] using (e origin_mem).symm
  have hpos := e (by norm_num [unitDisc] : ![(1/2:ℝ), 0] ∈ unitDisc)
  exact hn (1/2) (by norm_num) ((mul_eq_zero.mp (hpos.trans hz')).resolve_left (by norm_num))

end Graph

open Graph

/-- Every axial frequency and angular type has an eigenvalue. The planar
Dirichlet problems use Boyer and Fabrie IV.5.2 and IV.5.8 for Stokes
and Gilbarg and Trudinger 9.15 for Poisson.
For compact embedding, density and the zero trace convention we use Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Theorem 9.16, Corollary 9.8 and Proposition 9.18. For the Hilbert-Schmidt
embedding we use Adams and Fournier, *Sobolev Spaces*, 2nd ed., Theorem 6.61
and Reed and Simon, *Methods of Modern Mathematical Physics I*, Theorem VI.22
(a),(e). For completeness of chains see Gohberg and Kreĭn, Russian edition,
V §8, Theorem 8.2, and the separability argument in KeldyshBook. -/
theorem sectorExistence
    (rellich : ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)), Bornology.IsBounded Ω →
      (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 F ∧ Ω = {x | F x < 1} ∧
        ∀ x, F x = 1 → fderiv ℝ F x ≠ 0) →
      ∃ K : Set (Graph.Field Ω), IsCompact K ∧ ∀ (f : Graph.Field Ω) (g : Fin d → Graph.Field Ω),
        ‖f‖ ≤ 1 → (∀ i, ‖g i‖ ≤ 1) →
        (∀ i (φ : (Fin d → ℝ) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → (∫ x in Ω, φ x * g i x) =
            -∫ x in Ω, fderiv ℝ φ x (Pi.single i 1) * f x) → f ∈ K)
    (hs : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ (f : Fin m → Scalar Ω) (g : Scalar Ω),
      (∃ d : Fin m → Scalar Ω, ∀ i, partialOn Ω False i g (d i)) → (∫ x in Ω, g x) = 0 →
      ∃! z, Graph.stokes Ω f g z)
    (hp : ∀ (m : ℕ), 2 ≤ m → ∀ Ω : Set (Fin m → ℝ), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → cOneOne Ω → ∀ f : Scalar Ω, ∃! u, ∃ d, Graph.laplace Ω u d (-f))
    (density : ∀ {m : ℕ} (Ω : Set (Fin m → ℝ)), IsOpen Ω → cOne Ω →
      ∀ (f : Scalar Ω) (d : Fin m → Scalar Ω),
      (∀ i, partialOn Ω False i f (d i)) → (f, d) ∈ closure (smoothJets Ω))
    (maurin : ∀ {d : ℕ}, 0 < d → d < 4 → ∀ Ω : Set (Fin d → ℝ),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → cone Ω →
      ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (A : X →L[ℂ] Scalar Ω), (∃ K : ℝ, ∀ x, A x ∈ h2Ball Ω (K * ‖x‖)) →
      IsCompactOperator A ∧ ∀ v : ℕ → X, Orthonormal ℂ v → Summable (fun i => ‖A (v i)‖ ^ 2))
    (keldysh : ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [CompleteSpace X] (T H : X →L[ℂ] X), IsCompactOperator T →
      IsCompactOperator H → Function.Injective H →
      (∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ) → finiteOrder H →
      ∀ x, (∀ y ∈ chainVectors T H, ⟪x, y⟫_ℂ = 0) → x = 0) :
    ∀ R : ℝ, 0 < R → ∀ a n, ∃ s, Eigen R a n s := by
  intro R hR a n
  have hnorm := solve_normalized hs hp
  obtain ⟨S,K,hsymm,hball,hm,hsol⟩ := stokes_solution (green density) a
    (low_compact rellich n) (principal_bijective hnorm n)
  obtain ⟨hc,hh⟩ := disc_embedding maurin S K hball
  have hu := hnorm 0 0 ⟨0, fun _ => Graph.weak_zero⟩ (map_zero _)
  obtain ⟨z,u,hmode,hne,he⟩ := pencil keldysh S (force R a) (sector n) (sectorClosed n)
    hsymm hc hh (fun f _ => hm f) (force_sector R a n) (sector_range hu S hsol)
  have hf := (sector n).add_mem (force_sector R a n u hmode) ((sector n).smul_mem z hmode)
  obtain ⟨p,hp',ht⟩ := hsol _ hf
  rw [← he] at ht
  exact ⟨_, eigen_of_stokes hR hmode hne (mem_angular.mp hp') ht⟩

#print axioms sectorExistence

end Pipeflow
