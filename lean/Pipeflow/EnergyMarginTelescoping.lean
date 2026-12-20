/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.EnergyMarginSeries

/-! # The adjoint moment recurrence and finite summation -/

noncomputable section
namespace Pipeflow.EnergyMargin
open Filter Topology
variable {n : ℕ} {a t : ℝ} {X Y Z Q : ℕ → ℂ} {U V W : ℂ}

/-- The four right sides obtained by testing the smooth field against
monomials. X and Y use exponent n+2k, and Z uses n+2k+1. -/
def mx (n k : ℕ) (s : ℂ) (X Z Q : ℕ → ℂ) : ℂ :=
  -4*k*((k:ℂ)+n+1)*X k + 81*s*X (k+1) - 81*Z (k+1) - 2*((k:ℂ)+n+1)*Q k

def my (n k : ℕ) (s : ℂ) (Y Z Q : ℕ → ℂ) : ℂ :=
  -4*((k:ℂ)+1)*((k:ℂ)+n)*Y k + 81*s*Y (k+1) - 81*Z (k+1) - 2*((k:ℂ)+1)*Q k

def mz (n k : ℕ) (s : ℂ) (a : ℝ) (X Y Z Q : ℕ → ℂ) : ℂ :=
  -8*k*((k:ℂ)+n)*Z (k-1) + 162*s*Z k - 81*(X (k+1)+Y (k+1)) - 2*Complex.I*a*Q k

def md (n k : ℕ) (a : ℝ) (X Y Z : ℕ → ℂ) : ℂ :=
  k*X k + ((k:ℂ)+n)*Y k + Complex.I*a*Z k

def remainder (k : ℕ) (s : ℂ) (a : ℝ) (X Y Z : ℕ → ℂ) (p : Row) : ℂ :=
  81*((s*p.a-p.c)*X (k+1) + (s*p.next-p.c)*Y (k+1) +
    (2*s*p.c-(p.prev+p.b)+2*Complex.I*a*p.d)*Z k - (p.a+p.next)*Z (k+1))

def pair (U V W : ℂ) (p : Row) : ℂ := p.a*U+p.next*V+p.c*W

private lemma first_pair (hn : 1 ≤ n) (v : Fin 3 → ℂ)
    (hxy : V = 81*(sigma a t*Y 0-Z 0))
    (hx : U = mx n 0 (sigma a t) X Z Q) (hy : V = my n 0 (sigma a t) Y Z Q)
    (hz : W = mz n 0 (sigma a t) a X Y Z Q) (hd : md n 0 a X Y Z = 0) :
    let p := start n a t v
    p.b*V + pair U V W p = remainder 0 (sigma a t) a X Y Z p := by
  let p := start n a t v
  obtain ⟨e₁,e₂⟩ := initial (a := a) (t := t) hn v
  have hprev : p.prev = 0 := rfl
  change p.b*V + pair U V W p = remainder 0 (sigma a t) a X Y Z p
  unfold pair remainder
  simp only [mx,my,mz,md] at hx hy hz hd
  simp only [Nat.cast_zero] at hx hy hz hd
  linear_combination p.b*hxy + p.a*hx + p.next*hy + p.c*hz -
    2*Q 0*e₁ - Y 0*e₂ - 162*p.d*hd + 81*Z 0*hprev

private lemma next_pair (k : ℕ) (p : Row)
    (hx : U = mx n (k+1) (sigma a t) X Z Q) (hy : V = my n (k+1) (sigma a t) Y Z Q)
    (hz : W = mz n (k+1) (sigma a t) a X Y Z Q) (hd : md n (k+1) a X Y Z = 0) :
    let q := step n a t (k+1) p
    remainder k (sigma a t) a X Y Z p + pair U V W q =
      remainder (k+1) (sigma a t) a X Y Z q := by
  let q := step n a t (k+1) p
  obtain ⟨e₁,e₂,e₃,e₄⟩ := recurrence (n := n) (a := a) (t := t) (k := k+1) (by omega) p
  have hprev : q.prev = p.a := rfl
  have hb : q.b = p.next := rfl
  change _ + pair U V W q = remainder (k+1) (sigma a t) a X Y Z q
  unfold pair remainder
  simp only [mx,my,mz,md] at hx hy hz hd
  rw [Nat.add_sub_cancel] at hz
  linear_combination q.a*hx + q.next*hy + q.c*hz - 2*Q (k+1)*e₁ -
    X (k+1)*e₂ - Y (k+1)*e₃ - Z k*e₄ - 162*q.d*hd +
    81*Z (k+1)*hprev + 81*Z (k+1)*hb

/-- Every interior term cancels before taking any infinite sum. -/
lemma finite_pair (hn : 1 ≤ n) (v : Fin 3 → ℂ)
    (hxy : V = 81*(sigma a t*Y 0-Z 0))
    (hx : ∀ k, U = mx n k (sigma a t) X Z Q) (hy : ∀ k, V = my n k (sigma a t) Y Z Q)
    (hz : ∀ k, W = mz n k (sigma a t) a X Y Z Q) (hd : ∀ k, md n k a X Y Z = 0)
    (k : ℕ) :
    let f := row n a t v
    (f 0).b*V + ∑ i ∈ Finset.range (k+1), pair U V W (f i) =
      remainder k (sigma a t) a X Y Z (f k) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one]
    exact first_pair hn v hxy (hx 0) (hy 0) (hz 0) (hd 0)
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ,← add_assoc,ih]
    exact next_pair k _ (hx _) (hy _) (hz _) (hd _)

private lemma tends_product {f g : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0))
    (hg : ∃ C : ℝ, ∀ k, ‖g k‖ ≤ C) : Tendsto (fun k => f k*g k) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hg
  refine squeeze_zero_norm (a := fun k => ‖f k‖*C) ?_ ?_
  · intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
  · simpa using hf.norm.mul_const C

private lemma next_bound {f : ℕ → ℂ} (h : ∃ C : ℝ, ∀ k, ‖f k‖ ≤ C) :
    ∃ C : ℝ, ∀ k : ℕ, ‖f (k+1)‖ ≤ C := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun k => hC (k+1)⟩

private lemma tends_remainder (v : Fin 3 → ℂ)
    (hX : ∃ C : ℝ, ∀ k, ‖X k‖ ≤ C) (hY : ∃ C : ℝ, ∀ k, ‖Y k‖ ≤ C)
    (hZ : ∃ C : ℝ, ∀ k, ‖Z k‖ ≤ C)
    (ha : Summable (fun k => (row n a t v k).a)) (hb : Summable (fun k => (row n a t v k).next))
    (hc : Summable (fun k => (row n a t v k).c)) (hd : Summable (fun k => (row n a t v k).d)) :
    Tendsto (fun k => remainder (k+1) (sigma a t) a X Y Z (row n a t v (k+1))) atTop (𝓝 0) := by
  let f := row n a t v
  have hA := ha.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hB := hb.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hC := hc.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hD := hd.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have h₁ : Tendsto (fun k => sigma a t*(f (k+1)).a-(f (k+1)).c) atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero,Function.comp_def] using (hA.const_mul (sigma a t)).sub hC
  have h₂ : Tendsto (fun k => sigma a t*(f (k+1)).next-(f (k+1)).c) atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero,Function.comp_def] using (hB.const_mul (sigma a t)).sub hC
  have h₃ : Tendsto (fun k => 2*sigma a t*(f (k+1)).c-((f k).a+(f k).next) +
      2*Complex.I*a*(f (k+1)).d) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,sub_zero,Function.comp_def] using
      ((hC.const_mul (2*sigma a t)).sub (ha.tendsto_atTop_zero.add hb.tendsto_atTop_zero)).add
        (hD.const_mul (2*Complex.I*a))
  have h₄ : Tendsto (fun k => (f (k+1)).a+(f (k+1)).next) atTop (𝓝 0) := by
    simpa only [add_zero,Function.comp_def] using hA.add hB
  have H := ((((tends_product h₁ (next_bound (next_bound hX))).add
    (tends_product h₂ (next_bound (next_bound hY)))).add
    (tends_product h₃ (next_bound hZ))).sub
    (tends_product h₄ (next_bound (next_bound hZ)))).const_mul (81:ℂ)
  simp only [add_zero,sub_zero,mul_zero] at H
  exact H

/-- The traction pairs to zero with each column of the wall matrix. -/
lemma wall_pair (hn : 1 ≤ n) (v : Fin 3 → ℂ)
    (hxy : V = 81*(sigma a t*Y 0-Z 0))
    (hx : ∀ k, U = mx n k (sigma a t) X Z Q) (hy : ∀ k, V = my n k (sigma a t) Y Z Q)
    (hz : ∀ k, W = mz n k (sigma a t) a X Y Z Q) (hdiv : ∀ k, md n k a X Y Z = 0)
    (hX : ∃ C : ℝ, ∀ k, ‖X k‖ ≤ C) (hY : ∃ C : ℝ, ∀ k, ‖Y k‖ ≤ C)
    (hZ : ∃ C : ℝ, ∀ k, ‖Z k‖ ≤ C)
    (ha : Summable (fun k => (row n a t v k).a)) (hb : Summable (fun k => (row n a t v k).next))
    (hc : Summable (fun k => (row n a t v k).c)) (hd : Summable (fun k => (row n a t v k).d)) :
    let f := row n a t v
    U*(∑' k, (f k).a) + V*((f 0).b+∑' k, (f k).next) + W*(∑' k, (f k).c) = 0 := by
  let f := row n a t v
  have hL := (((ha.hasSum.mul_right U).add (hb.hasSum.mul_right V)).add
    (hc.hasSum.mul_right W)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  have hR := tends_remainder v hX hY hZ ha hb hc hd
  have hT : Tendsto (fun k => (f 0).b*V + ∑ i ∈ Finset.range (k+2), pair U V W (f i))
      atTop (𝓝 0) := by
    refine hR.congr ?_
    intro k
    exact (finite_pair hn v hxy hx hy hz hdiv (k+1)).symm
  have he := tendsto_nhds_unique (hL.const_add ((f 0).b*V)) hT
  change (f 0).b*V + ((∑' k, (f k).a)*U + (∑' k, (f k).next)*V + (∑' k, (f k).c)*W) = 0 at he
  dsimp only
  unfold f at he
  linear_combination he

end Pipeflow.EnergyMargin
