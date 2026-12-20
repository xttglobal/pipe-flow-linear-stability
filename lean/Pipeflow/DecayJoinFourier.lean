/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.DecayJoinModes
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod

/-! # Transferring the modal estimates and the integrated Cauchy problem -/

noncomputable section
namespace Pipeflow
open MeasureTheory
open scoped NNReal

/-- Axial and angular frequencies for the unitary Fourier transforms.
For a periodic pipe the axial basis vectors have normalization `1 / √L`. -/
def frequencyMeasure : Pipe → Measure (ℝ × ℤ)
  | .infinite => volume.prod Measure.count
  | .periodic L _ => Measure.map (fun j : ℤ × ℤ => (2 * Real.pi * j.1 / L, j.2)) Measure.count

/-- Transfer the estimate with its original constants by the two Parseval identities. -/
theorem transferModeBound {R : ℝ} {P : Pipe} {u g : Velocity P} {z : ℂ}
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hFourier : ∃ U F : ℝ × ℤ → DiscVector,
      Integrable (fun q => discSize (U q) ^ 2) (frequencyMeasure P) ∧
      Integrable (fun q => discSize (F q) ^ 2) (frequencyMeasure P) ∧
      (∫ q, discSize (U q) ^ 2 ∂frequencyMeasure P) = ‖u‖^2 ∧
      (∫ q, discSize (F q) ^ 2 ∂frequencyMeasure P) = ‖z • u - g‖^2 ∧
      ∀ᵐ q ∂frequencyMeasure P, ForcedMode R q.1 q.2 z (U q) (F q))
    (hmode : ∀ a n v f, ForcedMode R a n z v f → D * discSize v ≤ B * discSize f) :
    D * ‖u‖ ≤ B * ‖z • u - g‖ := by
  obtain ⟨U, F, iu, iF, pu, pF, he⟩ := hFourier
  apply (sq_le_sq₀ (mul_nonneg hD (norm_nonneg _)) (mul_nonneg hB (norm_nonneg _))).mp
  rw [mul_pow, mul_pow, ← pu, ← pF, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (iu.const_mul _) (iF.const_mul _)
  filter_upwards [he] with q hq
  rw [← mul_pow, ← mul_pow]
  exact (sq_le_sq₀ (mul_nonneg hD (discSize_nonneg _))
    (mul_nonneg hB (discSize_nonneg _))).mpr (hmode _ _ _ _ hq)

/-- The Hilbert subspace specified by the gradient tests in `Solenoidal`. -/
def solenoidalSpace (P : Pipe) : Submodule ℂ (Velocity P) where
  carrier := {u | Solenoidal u}
  zero_mem' := fun _ _ => inner_zero_right _
  add_mem' := fun {_ _} hu hv g hg => by rw [inner_add_right, hu g hg, hv g hg, zero_add]
  smul_mem' := fun c _ hu g hg => by rw [inner_smul_right, hu g hg, mul_zero]

theorem solenoidalComplete (P : Pipe) : CompleteSpace (solenoidalSpace P) := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  have he : (solenoidalSpace P : Set (Velocity P)) =
      ⋂ g : Velocity P, ⋂ _ : Gradient g, {u | inner ℂ g u = 0} := by
    ext u
    simp [solenoidalSpace, Solenoidal]
  rw [he]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- A continuous path in the Hilbert subspace has the same time
primitive in the ambient space. This identifies both notions of solution. -/
theorem mild_iff_subspace {R : ℝ} {P : Pipe}
    {A : Submodule ℂ (solenoidalSpace P × solenoidalSpace P)}
    (hA : ∀ u g, (u,g) ∈ A ↔ Generator R u.val g.val)
    (x : solenoidalSpace P) (v : ℝ≥0 → solenoidalSpace P) :
    Mild R x.val (fun t => (v t).val) ↔ Continuous v ∧ v 0 = x ∧
      ∀ t : ℝ≥0, ((∫ s in (0 : ℝ)..(t : ℝ), v s.toNNReal), v t - x) ∈ A := by
  letI := solenoidalComplete P
  have hi : ∀ t : ℝ≥0, (∫ s in (0 : ℝ)..(t : ℝ), (v s.toNNReal).val) =
      (∫ s in (0 : ℝ)..(t : ℝ), v s.toNNReal).val :=
    fun _ => (solenoidalSpace P).subtypeₗᵢ.intervalIntegral_comp_comm
      (fun s : ℝ => v s.toNNReal)
  constructor
  · rintro ⟨hc, h₀, _, hg⟩
    refine ⟨hc.subtype_mk _, Subtype.ext h₀, fun t => (hA _ _).mpr ?_⟩
    simpa only [hi t, Submodule.coe_sub] using hg t
  · rintro ⟨hc, h₀, hg⟩
    refine ⟨hc.subtype_val, congrArg Subtype.val h₀, fun t => (v t).property, ?_⟩
    intro t
    rw [hi t]
    exact (hA _ _).mp (hg t)

/-- Return from a semigroup on the closed subspace to existence, uniqueness,
and the norm bound for all solutions in the sense of `Mild`. -/
theorem decayFromOrbit {R C ω : ℝ} {P : Pipe}
    {A : Submodule ℂ (solenoidalSpace P × solenoidalSpace P)}
    (hA : ∀ u g, (u,g) ∈ A ↔ Generator R u.val g.val)
    (T : ℝ≥0 → solenoidalSpace P →L[ℂ] solenoidalSpace P)
    (hsol : ∀ x v, (Continuous v ∧ v 0 = x ∧
      ∀ t : ℝ≥0, ((∫ s in (0 : ℝ)..(t : ℝ), v s.toNNReal), v t - x) ∈ A) ↔
        v = fun t => T t x)
    (hbound : ∀ t, ‖T t‖ ≤ C * Real.exp (ω * (t : ℝ)))
    (u₀ : Velocity P) (hu₀ : Solenoidal u₀) :
    (∃! u, Mild R u₀ u) ∧ ∀ u, Mild R u₀ u → ∀ t : ℝ≥0,
      ‖u t‖ ≤ C * Real.exp (ω * (t : ℝ)) * ‖u₀‖ := by
  let x : solenoidalSpace P := ⟨u₀, hu₀⟩
  let w := fun t => (T t x).val
  have hw : Mild R u₀ w := (mild_iff_subspace hA x (fun t => T t x)).mpr
    ((hsol _ _).mpr rfl)
  have uniq : ∀ u, Mild R u₀ u → u = w := by
    intro u hu
    let v : ℝ≥0 → solenoidalSpace P := fun t => ⟨u t, hu.2.2.1 t⟩
    have hv := (hsol x v).mp ((mild_iff_subspace hA x v).mp hu)
    exact congrArg (fun v : ℝ≥0 → solenoidalSpace P => fun t => (v t).val) hv
  refine ⟨⟨w, hw, uniq⟩, ?_⟩
  intro u hu t
  rw [uniq u hu]
  exact ((T t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg x))


/-- The projection used in the weak graph identity. -/
def helmholtz (P : Pipe) : Velocity P →L[ℂ] solenoidalSpace P := by
  letI := solenoidalComplete P
  exact (solenoidalSpace P).orthogonalProjectionOnto

lemma helmholtz_bound {P : Pipe} (v : Velocity P) : ‖helmholtz P v‖ ≤ ‖v‖ := by
  letI := solenoidalComplete P
  exact (solenoidalSpace P).norm_orthogonalProjectionOnto_apply_le v

private lemma in_pipe_ae (P : Pipe) : ∀ᵐ x ∂P.μ, x ∈ pipe := by
  have hp : IsOpen pipe :=
    isOpen_lt (by fun_prop : Continuous fun x : Point => x 0 ^ 2 + x 1 ^ 2) continuous_const
  have h : P.cell ⊆ pipe := by
    cases P with
    | infinite => exact Set.Subset.rfl
    | periodic _ _ => exact fun _ hx => hx.1
  exact ae_restrict_of_ae_restrict_of_subset h (ae_restrict_mem hp.measurableSet)

private lemma fieldLift (P : Pipe) (F : Point → Vector3 → Vector3) (c : ℝ)
    (hc : Continuous (Function.uncurry F))
    (ha : ∀ x u v, F x (u+v) = F x u + F x v)
    (hs : ∀ x (z : ℂ) u, F x (z • u) = z • F x u)
    (hb : ∀ x ∈ pipe, ∀ v, ‖F x v‖ ≤ c * ‖v‖) :
    ∃ L : Velocity P →L[ℂ] Velocity P, (∀ u, ‖L u‖ ≤ c * ‖u‖) ∧
      ∀ u, ∀ᵐ x ∂P.μ, L u x = F x (u x) := by
  have hm (u : Velocity P) : MemLp (fun x => F x (u x)) 2 P.μ :=
    (Lp.memLp u).of_le_mul (hc.comp_aestronglyMeasurable₂
      measurable_id.aestronglyMeasurable (Lp.aestronglyMeasurable u))
      ((in_pipe_ae P).mono fun x hx => hb x hx (u x))
  let T : Velocity P → Velocity P := fun u => (hm u).toLp _
  have ht (u : Velocity P) : ∀ᵐ x ∂P.μ, T u x = F x (u x) := (hm u).coeFn_toLp
  have hT (u : Velocity P) : ‖T u‖ ≤ c * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht u, in_pipe_ae P] with x hx hp
    rw [hx]
    exact hb _ hp _
  let L : Velocity P →ₗ[ℂ] Velocity P :=
    { toFun := T
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [ht (u+v), ht u, ht v, Lp.coeFn_add u v, Lp.coeFn_add (T u) (T v)]
          with x h1 h2 h3 h4 h5
        simp only [h1, h4, h5, Pi.add_apply, ha, h2, h3]
      map_smul' := by
        intro z u
        change T (z • u) = z • T u
        apply Lp.ext
        filter_upwards [ht (z • u), ht u, Lp.coeFn_smul z u, Lp.coeFn_smul z (T u)]
          with x h1 h2 h3 h4
        simp only [h1, h3, h4, Pi.smul_apply, hs, h2] }
  exact ⟨L.mkContinuous c hT, hT, ht⟩

private def axialVector : Vector3 := EuclideanSpace.single 2 1

private lemma axial_single (z : ℂ) :
    (EuclideanSpace.single 2 z : Vector3) = z • axialVector := by
  unfold axialVector
  ext i
  by_cases h : i = 2 <;> simp [h]

/-- Multiplication by the axial speed has norm at most one.
The bound four for the shear suffices at the large real resolvent point. -/
theorem driftFields (P : Pipe) :
    ∃ V W : Velocity P →L[ℂ] Velocity P,
      (∀ u, ‖V u‖ ≤ ‖u‖) ∧ (∀ u, ‖W u‖ ≤ 4 * ‖u‖) ∧
      (∀ u, ∀ᵐ x ∂P.μ, V u x = (baseFlow x 2) • u x) ∧
      (∀ u, ∀ᵐ x ∂P.μ, W u x =
        EuclideanSpace.single 2 (2 * ((x 0 : ℂ) * u x 0 + (x 1 : ℂ) * u x 1))) := by
  obtain ⟨V,hV,hv⟩ := fieldLift P (fun x v => (baseFlow x 2) • v) 1
    (by simp [baseFlow]; fun_prop)
    (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => smul_comm _ _ _) (by
      intro x hx v
      change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simp only [baseFlow, PiLp.single_eq_same, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩)
  refine ⟨V, ?_⟩
  suffices ∃ W : Velocity P →L[ℂ] Velocity P, (∀ u, ‖W u‖ ≤ 4 * ‖u‖) ∧
      ∀ u, ∀ᵐ x ∂P.μ, W u x =
        EuclideanSpace.single 2 (2 * ((x 0 : ℂ) * u x 0 + (x 1 : ℂ) * u x 1)) by
    obtain ⟨W, hW, hw⟩ := this
    exact ⟨W, by simpa using hV, hW, hv, hw⟩
  apply fieldLift P (fun x v => EuclideanSpace.single 2
    (2 * ((x 0 : ℂ) * v 0 + (x 1 : ℂ) * v 1))) 4
  · simp only [axial_single]
    fun_prop
  · intro x u v
    simp only [axial_single, PiLp.add_apply]
    rw [← add_smul]
    congr 1
    ring
  · intro x z u
    simp only [axial_single, PiLp.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    ring
  · intro x hx v
    change x 0 ^ 2 + x 1 ^ 2 < 1 at hx
    have h0 : |x 0| ≤ 1 := by nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
    have h1 : |x 1| ≤ 1 := by nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
    have hb (i : Fin 3) (hi : |x i| ≤ 1) : ‖(x i : ℂ) * v i‖ ≤ ‖v‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans (PiLp.norm_apply_le v i)
    rw [PiLp.norm_single, norm_mul, Complex.norm_ofNat]
    linarith only [norm_add_le ((x 0 : ℂ) * v 0) ((x 1 : ℂ) * v 1), hb 0 h0, hb 1 h1]

/-- Identify the weak projection in the given graph, including the
Laplacian of the zero-trace velocity and the two lower order terms. -/
theorem generator_projected {R : ℝ} {P : Pipe} (u g : solenoidalSpace P)
    {V W : Velocity P →L[ℂ] Velocity P}
    (hv : ∀ v, ∀ᵐ x ∂P.μ, V v x = (baseFlow x 2) • v x)
    (hw : ∀ v, ∀ᵐ x ∂P.μ, W v x =
      EuclideanSpace.single 2 (2 * ((x 0 : ℂ) * v x 0 + (x 1 : ℂ) * v x 1))) :
    Generator R u.val g.val ↔ ∃ (d : Fin 3 → Velocity P) (dd : Fin 3 → Fin 3 → Velocity P),
      (∀ i, WeakD True i u.val (d i)) ∧ (∀ i j, WeakD False j (d i) (dd i j)) ∧
      g = helmholtz P ((R⁻¹ : ℝ) • (∑ i, dd i i) - V (d 2) + W u.val) := by
  letI := solenoidalComplete P
  unfold Generator
  rw [and_iff_right (show Solenoidal u.val from u.property),
    and_iff_right (show Solenoidal g.val from g.property)]
  refine exists_congr fun d => exists_congr fun dd => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  let L := (R⁻¹ : ℝ) • (∑ i, dd i i)
  have he (v : solenoidalSpace P) :
      inner ℂ v (helmholtz P (L - V (d 2) + W u.val)) =
        ∫ x, inner ℂ (v.val x)
          ((R⁻¹ : ℝ) • (∑ i, dd i i x) - (baseFlow x 2) • d 2 x +
            EuclideanSpace.single 2 (2 * ((x 0 : ℂ) * u.val x 0 + (x 1 : ℂ) * u.val x 1))) ∂P.μ := by
    rw [helmholtz, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (L - V (d 2)) (W u.val), Lp.coeFn_sub L (V (d 2)),
      Lp.coeFn_smul R⁻¹ (∑ i, dd i i), Lp.coeFn_add (dd 0 0 + dd 1 1) (dd 2 2),
      Lp.coeFn_add (dd 0 0) (dd 1 1), hv (d 2), hw u.val] with x ha hb hc hd he hf hg
    simp only [ha, Pi.add_apply, hb, Pi.sub_apply, hf, hg]
    simp only [L, hc, Pi.smul_apply]
    simp only [Fin.sum_univ_three, hd, he, Pi.add_apply]
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro v
    exact (h v.val v.property).trans (he v).symm
  · intro h v hv'
    exact (congrArg (inner ℂ (⟨v,hv'⟩ : solenoidalSpace P)) h).trans (he ⟨v,hv'⟩)

end Pipeflow
