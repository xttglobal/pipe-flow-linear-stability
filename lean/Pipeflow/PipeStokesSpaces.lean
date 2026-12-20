/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.PipeStokesCurl

/-! # Comparing the test spaces with the Sobolev formulations -/

noncomputable section
namespace Pipeflow.Stokes
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

/-- Integrate over a domain in Euclidean space or one fundamental cell
of its lift from the flat quotient by axial translations. -/
def zone (P : Pipe) (Ω : Set Point) : Set Point := match P with
  | .infinite => Ω
  | .periodic L _ => {x ∈ Ω | x 2 ∈ Ico 0 L}

abbrev fields (P : Pipe) (Ω : Set Point) :=
  Lp Vector3 2 (volume.restrict (zone P Ω))

/-- Distributional derivatives, with the wall flag selecting the
distributional derivative of the zero extension. -/
def weak (P : Pipe) (Ω : Set Point) (wall : Prop) (i : Fin 3) (u v : fields P Ω) : Prop :=
  ∀ φ, Test P φ → (wall ∨ tsupport φ ⊆ Ω) → ∀ j : Fin 3,
    (∫ x, φ x * v x j ∂volume.restrict (zone P Ω)) =
      -∫ x, partialD i φ x * u x j ∂volume.restrict (zone P Ω)

/-- L² gradients with H¹ potentials. -/
def potential (P : Pipe) (Ω : Set Point) (g : fields P Ω) : Prop :=
  ∃ p : Lp ℂ 2 (volume.restrict (zone P Ω)), ∀ φ, Test P φ → tsupport φ ⊆ Ω → ∀ i : Fin 3,
    (∫ x, φ x * g x i ∂volume.restrict (zone P Ω)) =
      -∫ x, partialD i φ x * p x ∂volume.restrict (zone P Ω)

/-- For the Helmholtz decomposition on unbounded domains only local
square integrability of the potential is required. -/
def localPotential (Ω : Set Point) (g : fields .infinite Ω) : Prop :=
  ∃ p : Point → ℂ, (∀ K, IsCompact K → K ⊆ Ω → MemLp p 2 (volume.restrict K)) ∧
    ∀ φ, Test .infinite φ → tsupport φ ⊆ Ω → ∀ i : Fin 3,
    (∫ x, φ x * g x i ∂volume.restrict Ω) = -∫ x, partialD i φ x * p x ∂volume.restrict Ω

/-- For the infinite pipe the annihilators of these two gradient
spaces coincide. A local gradient in the difference is orthogonal to
its difference with an axial translate, hence translation invariant. -/
theorem identify (H : Submodule ℂ Line) (hc : IsClosed (H : Set Line))
    (hh : ∀ g, g ∈ Hᗮ ↔ localPotential pipe g) : H = solenoidalSpace .infinite := by
  letI : CompleteSpace H := hc.completeSpace_coe
  have hl : H ≤ solenoidalSpace .infinite := by
    intro u hu g hg
    obtain ⟨p,hp⟩ := hg
    exact (H.mem_orthogonal' g).mp ((hh g).mpr ⟨p, fun K _ hk =>
      (Lp.memLp p).mono_measure (Measure.restrict_mono hk le_rfl),hp⟩) u hu
  refine le_antisymm hl ?_
  intro u hu
  obtain ⟨v,hv,g,hg,rfl⟩ := H.exists_add_mem_mem_orthogonal u
  obtain ⟨p,_,hp⟩ := (hh g).mp hg
  have hs : g ∈ solenoidalSpace .infinite := by
    simpa using (solenoidalSpace .infinite).sub_mem hu (hl hv)
  rw [gradient_difference g hs (global_difference hp), add_zero]
  exact hv

/-- First jets of compactly supported smooth vector fields inside the
domain. We use their conjugates to match the inner product convention. -/
def jets (P : Pipe) (Ω : Set Point) (μ : Measure Point) :
    Set (Lp Vector3 2 μ × (Fin 3 → Lp Vector3 2 μ)) :=
  {y | ∀ j : Fin 3, ∃ φ, Test P φ ∧ tsupport φ ⊆ Ω ∧
    (∀ᵐ x ∂μ, conj (y.1 x j) = φ x) ∧
    ∀ i, ∀ᵐ x ∂μ, conj (y.2 i x j) = partialD i φ x}

/-- The divergence-free test fields used for the Stokes form domain. -/
def divFreeJets (P : Pipe) (Ω : Set Point) (μ : Measure Point) :=
  jets P Ω μ ∩ {y | ∀ᵐ x ∂μ, ∑ i, y.2 i x i = 0}

private lemma components {P : Pipe} (u v : Velocity P) :
    ⟪u,v⟫_ℂ = ∑ j, ∫ x, conj (u x j) * v x j ∂P.μ := by
  have coord (w : Velocity P) (i : Fin 3) : MemLp (fun x => w x i) 2 P.μ :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) i).comp_memLp w
  rw [L2.inner_def, ← integral_finsetSum]
  · simp only [PiLp.inner_apply, RCLike.inner_apply']
  · intro j _
    exact (coord u j).star.integrable_mul (coord v j)

theorem green {P : Pipe} {u : Velocity P} {a b : Fin 3 → Velocity P}
    {db : Fin 3 → Fin 3 → Velocity P}
    (hu : (u,a) ∈ closure (jets P pipe P.μ))
    (hd : ∀ i j, WeakD False j (b i) (db i j)) :
    (∑ i, ⟪a i,b i⟫_ℂ) = -⟪u,∑ i, db i i⟫_ℂ := by
  rw [inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let A : Set (Velocity P × (Fin 3 → Velocity P)) := {y | ⟪y.2 i,b i⟫_ℂ = -⟪y.1,db i i⟫_ℂ}
  have hc : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (t := A) ?_ hc hu
  intro y hy
  change ⟪y.2 i,b i⟫_ℂ = -⟪y.1,db i i⟫_ℂ
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero, components, components, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨φ,hφ,hs,h₀,h₁⟩ := hy j
  refine Eq.trans ?_ ((hd i i φ hφ (.inr hs) j).trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards [h₀] with x hx
    exact congrArg (· * db i i x j) hx
  · apply integral_congr_ae
    filter_upwards [h₁ i] with x hx
    exact congrArg (· * b i x j) hx.symm

end Pipeflow.Stokes
