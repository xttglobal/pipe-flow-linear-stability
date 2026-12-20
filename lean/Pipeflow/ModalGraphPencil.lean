/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ModalGraphCircle
import Pipeflow.Statement

/-! # Closed graphs and persistence from fixed-space compact maps -/

namespace Pipeflow
open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Restriction of the singular set to a closed set of admissible parameters. -/
theorem pencilGraph {B : ℝ → ℂ → E →L[ℂ] E} {D : Set ℝ} {P : ℝ → ℂ → Prop}
    (hD : IsClosed D) (hc : Continuous (fun q : ℝ × ℂ => B q.1 q.2))
    (h : ∀ t ∈ D, ∀ z, P t z ↔ ¬ IsUnit (B t z)) :
    IsClosed {q : ℝ × ℂ | q.1 ∈ D ∧ P q.1 q.2} := by
  have he : {q : ℝ × ℂ | q.1 ∈ D ∧ P q.1 q.2} =
      Prod.fst ⁻¹' D ∩ (fun q : ℝ × ℂ => B q.1 q.2) ⁻¹' nonunits (E →L[ℂ] E) := by
    ext q
    exact and_congr_right (fun ht => h _ ht _)
  rw [he]
  exact (hD.preimage continuous_fst).inter (nonunits.isClosed.preimage hc)

/-- One regular value suffices for persistence. The countability hypothesis
is Rudin, *Functional Analysis* (2nd ed.), Theorem 4.25(c). -/
theorem pencilPersist
    (hcount : ∀ T : E →L[ℂ] E, IsCompactOperator T → (spectrum ℂ T).Countable)
    {K L : ℝ → E →L[ℂ] E}
    (hc : Continuous K) (hd : Continuous L) {r : ℝ} {s w : ℂ}
    (hK : IsCompactOperator (K r)) (hL : IsCompactOperator (L r))
    (hw : IsUnit (1 - (K r + w • L r))) (hs : ¬ IsUnit (1 - (K r + s • L r)))
    (hpos : 0 < s.re) :
    ∀ᶠ t in 𝓝 r, ∃ z : ℂ, ¬ IsUnit (1 - (K t + z • L t)) ∧ 0 < z.re := by
  obtain ⟨ρ, hρ, hb⟩ := pencilCircle hcount hK hL hw hpos
  have hp := persistCircle (B := fun t z => 1 - (K t + z • L t))
    (continuous_const.sub ((hc.comp continuous_fst).add
      (continuous_snd.smul (hd.comp continuous_fst))))
    (fun t => (differentiable_const _).sub
      ((differentiable_const _).add (differentiable_id.smul_const _))) hs hρ.1 hb
  filter_upwards [hp] with t ht
  obtain ⟨z, hz, he⟩ := ht
  have hnorm : ‖s - z‖ ≤ ρ := by rw [← dist_eq_norm, dist_comm]; exact hz
  have hlt := (Complex.re_le_norm (s - z)).trans_lt (hnorm.trans_lt hρ.2)
  rw [Complex.sub_re] at hlt
  exact ⟨z, he, by linarith only [hlt]⟩

/-- Three applications of a single pencil at a fixed angular order.
The sole spectral input is the countability claim of Rudin, *Functional
Analysis* (2nd ed.), Theorem 4.25(c). A numerical bound supplies the regular
value. The admissible set may include the zero-frequency pressure gauge. -/
theorem modalPencilGraphs
    (hcount : ∀ T : E →L[ℂ] E, IsCompactOperator T → (spectrum ℂ T).Countable)
    (n : ℤ) (D : Set ℝ)
    (K L : ℝ → ℝ → E →L[ℂ] E)
    (hc : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hd : Continuous (fun p : ℝ × ℝ => L p.1 p.2))
    (hK : ∀ R a, IsCompactOperator (K R a))
    (hL : ∀ R a, IsCompactOperator (L R a))
    (hid : ∀ R : ℝ, 0 < R → ∀ a ∈ D, ∀ z, Eigen R a n z ↔
      ∃ x, x ≠ 0 ∧ (K R a + z • L R a) x = x)
    (hnum : ∀ R : ℝ, 0 < R → ∀ a ∈ D, ∃ w, ¬ Eigen R a n w) :
    (∀ a ∈ D, ∀ r R, 0 < r →
      IsClosed {q : ℝ × ℂ | q.1 ∈ Icc r R ∧ Eigen q.1 a n q.2}) ∧
    (∀ R : ℝ, 0 < R → ∀ A : Set ℝ, IsClosed A → A ⊆ D →
      IsClosed {q : ℝ × ℂ | q.1 ∈ A ∧ Eigen R q.1 n q.2}) ∧
    (∀ r : ℝ, 0 < r → ∀ a ∈ D, ∀ s, Eigen r a n s → 0 < s.re →
      ∀ᶠ t in 𝓝 r, ∃ z : ℂ, Eigen t a n z ∧ 0 < z.re) := by
  have he (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : a ∈ D) (z : ℂ) :
      Eigen R a n z ↔ ¬ IsUnit (1 - (K R a + z • L R a)) :=
    (hid R hR a ha z).trans (compact_fixed_iff ((hK R a).add ((hL R a).smul z)))
  refine ⟨?_, ?_, ?_⟩
  · intro a ha r R hr
    exact pencilGraph (B := fun t z => 1 - (K t a + z • L t a))
      (P := fun t z => Eigen t a n z) isClosed_Icc
      (continuous_const.sub ((hc.comp (continuous_fst.prodMk continuous_const)).add
        (continuous_snd.smul (hd.comp (continuous_fst.prodMk continuous_const)))))
      (fun t ht => he t (hr.trans_le ht.1) a ha)
  · intro R hR A hA ha
    exact pencilGraph (B := fun a z => 1 - (K R a + z • L R a))
      (P := fun a z => Eigen R a n z) hA
      (continuous_const.sub ((hc.comp (continuous_const.prodMk continuous_fst)).add
        (continuous_snd.smul (hd.comp (continuous_const.prodMk continuous_fst)))))
      (fun a ht => he R hR a (ha ht))
  · intro r hr a ha s hs hp
    obtain ⟨w, hw⟩ := hnum r hr a ha
    have hu := mt (he r hr a ha w).mpr hw
    have hf := pencilPersist hcount (K := fun t => K t a) (L := fun t => L t a)
      (hc.comp (continuous_id.prodMk continuous_const))
      (hd.comp (continuous_id.prodMk continuous_const))
      (hK r a) (hL r a) (not_not.mp hu) ((he r hr a ha s).mp hs) hp
    filter_upwards [hf, lt_mem_nhds hr] with t ht hpos
    obtain ⟨z, hz, hzr⟩ := ht
    exact ⟨z, (he t hpos a ha z).mpr hz, hzr⟩

end Pipeflow

