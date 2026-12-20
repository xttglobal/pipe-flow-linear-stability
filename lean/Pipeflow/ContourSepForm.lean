/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pipeflow.ContinuedSix
import Pipeflow.ContourAlgebra
import Mathlib.Tactic.Linarith

/-! # The two segments and the separating form of Section 7

Both triples below act on (Z/h,T/h). Thus o includes a factor 1/Ds and q includes
1/Ds². In these coordinates both expressions for the leading term of o use
1/√N, and both leading diagonal terms use 1/|N|. The squared fast denominator
on the second segment uses k² G = n² + l² t.
-/
noncomputable section
namespace Pipeflow.Contour
open ComplexConjugate

def kSq (n : ℕ) (l : ℝ) : ℝ := (n:ℝ)^2 + l^2
def join (n : ℕ) (l : ℝ) : ℝ := if 3 ≤ kSq n l then 1/2 else 3/8
def eta (n : ℕ) (l : ℝ) : ℝ := if 3 ≤ kSq n l then 9/25 else 3/5
def tau (n : ℕ) (l : ℝ) : ℝ := if 3 ≤ kSq n l then 33/20 else 11/20

def path (n : ℕ) (l t : ℝ) : ℂ :=
  t + Complex.I * (min (eta n l * t) (9/25*(1-t)) : ℝ)

def mSq (n : ℕ) (l t : ℝ) : ℝ := (n:ℝ)^2 + l^2*t
def weight (n : ℕ) (l t : ℝ) : ℝ := min 1 (mSq n l t / 49)
def lambda (κ c y : ℝ) : ℝ := y * Real.sqrt (κ * (y + |c|))

/-- Exact binary64 entries of `contour/low/coeff.hpp`, array `negcoef`. -/
def negcoef : List ℝ := [
  6629703975455833/4503599627370496, 6020772269839069/4503599627370496,
  7990466602865829/72057594037927936, -1533239234139217/1125899906842624,
  -308496574474879/9007199254740992, 8700233904139419/18014398509481984,
  -1714970738102685/9007199254740992, -5828063241783885/4503599627370496]

/-- Exact binary64 entries of `contour/low/coeff.hpp`, array `poscoef`. -/
def poscoef : List ℝ := [
  3343753838336567/1125899906842624, 717344607646641/1125899906842624,
  3747535321927537/9007199254740992, 8831046496855/1099511627776,
  2028781560137861/4503599627370496, 5445527489435035/4503599627370496,
  5615470821373861/2251799813685248, 2272640220960905/1125899906842624,
  8777425601752549/9007199254740992, 8217538096077849/9007199254740992,
  7450079683577643/4503599627370496, 3533209015660975/4503599627370496,
  3730736895317445/4503599627370496, -7884541939630075/72057594037927936,
  -5507497020307653/4503599627370496, 3568021840780549/4503599627370496,
  -8658665679578789/4503599627370496, -2519403703543603/2251799813685248,
  8988464280291131/18014398509481984, -1133060630250143/2251799813685248,
  -4694822467548647/9007199254740992, -8494149185190945/144115188075855872,
  -6895911749429703/18014398509481984, -7665261673773405/4503599627370496,
  -2540165297825781/4503599627370496, 6681990767129605/4503599627370496,
  1711435412395199/2251799813685248, -5786585089215803/36028797018963968,
  2282671989130873/2251799813685248, 2905902623564539/4503599627370496,
  5112126009020797/36028797018963968, 8172412027811597/18014398509481984,
  1122702351107191/4503599627370496, -2093813538757091/18014398509481984,
  -5428098558877111/72057594037927936, 5711735263408905/9007199254740992,
  2373757291594441/18014398509481984, -170084069427181/562949953421312,
  -6170922281415601/9007199254740992, 4891179411302001/9007199254740992,
  -5008047821632265/4503599627370496, -7185673349454721/9007199254740992,
  -5883322409211721/18014398509481984, -727646591794251/4503599627370496,
  7835903063654473/36028797018963968, -512734817576131/4503599627370496,
  -5281911714972665/9007199254740992, -4023876195062991/2251799813685248]

def bern (m j : ℕ) (z : ℝ) : ℝ := Nat.choose m j * z^j * (1-z)^(m-j)

def correction (j : ℕ) (c y z : ℝ) : ℝ :=
  let r : ℕ := if 0 ≤ c then 3 else 0
  let s : ℕ := if 0 ≤ c then 3 else 2
  let data := if 0 ≤ c then poscoef else negcoef
  ∑ a ∈ Finset.range (r+1), ∑ b ∈ Finset.range s,
    data[((j*(r+1)+a)*s+b)]?.getD 0 * bern r a (y^2 / (y^2+c^2)) * bern s (b+1) z

/-- The common quadratic expression. The inverse square root and the fast
prefactor are arguments so that this part is polynomial in its inputs. -/
def evaluate (κ f D p : ℝ) (o : ℂ) (e : ℝ) (ρ R C μ : ℂ) (u : SixState) : ℝ :=
  let S := -R*(2-ρ)
  let A := u 0 - R*u 2
  let B := u 1 - S*u 2
  let A₁ := u 3 - R*u 5
  let B₁ := u 4 - S*u 5
  let z := (u 2 - C*(B+ρ*A))*Real.sqrt κ
  let w := (u 5 - C*(B₁+ρ*A₁))*Real.sqrt κ
  let f₀ := A+A₁*μ
  let f₂ := A-A₁*μ
  let f₁ := B+B₁*μ-ρ*f₂/4
  let f₃ := B-B₁*μ-ρ*f₀/4
  D*(16*‖f₀‖^2+‖f₁‖^2-(1+9*f)*(16*‖f₂‖^2+‖f₃‖^2)) +
    (p*‖z‖^2 + 2*(conj z*o*w).re + e*‖w‖^2)

def form (n : ℕ) (l κ c t Dsq p : ℝ) (o : ℂ) (e : ℝ) (u : SixState) : ℝ :=
  let x := path n l t
  let N := waveN n l x
  let m := x * waveV κ c x
  let M := N + m
  let b := 4*Complex.I*κ*x*((n:ℂ)^2/N)
  evaluate κ (weight n l t) (100/Dsq) p o e (m/M) (b/M) (x/M) (Complex.sqrt M)⁻¹ u

def off (n : ℕ) (l t τ : ℝ) : ℂ :=
  let N := waveN n l (path n l t)
  13/10 * ((Complex.sqrt N)⁻¹ +
    Complex.I * (τ * (1-weight n l t) : ℝ) / (Real.sqrt (mSq n l t) * N))

def diag (n : ℕ) (l t : ℝ) : ℝ :=
  -3/4 * weight n l t / ‖waveN n l (path n l t)‖

def first (n : ℕ) (l κ c : ℝ) (q : ℂ → SixState) (t : ℝ) : ℝ :=
  form n l κ c t (64*mSq n l t) (-3/4 * weight n l t)
    (off n l t (tau n l)) (diag n l t) (q (path n l t))

def second (n : ℕ) (l κ c : ℝ) (q : ℂ → SixState) (t : ℝ) : ℝ :=
  let j := join n l
  let y := 1-t
  let y₀ := 1-j
  let v := (lambda κ c y)⁻¹
  let dv := v - (lambda κ c y₀)⁻¹
  let K := kSq n l
  let Dsq := mSq n l t * ((y+|c|)/(y₀+|c|)) * (2/5+38/5*(Real.sqrt (y/y₀))^3)^2
  let Q := form n l κ c t Dsq
  let u := q (path n l t)
  if 3 ≤ K then
    Q (-3/4*weight n l t + 13/2*(1/y-2)/K -
        (if 10000 ≤ K then 4*(1-2*y)*(1/128-v) else 0))
      (off n l t (33/10*y))
      (diag n l t*(7/20+13/10*y) + 3/4*dv/K) u
  else
    let z := 1-y/y₀
    let C := fun i => correction i c y z
    Q ((-3/4*y₀*weight n l j+C 0/K)/y)
      (off n l j (tau n l) + (C 1 + Complex.I*C 2)/(K:ℂ))
      (diag n l j + (-3/200*z+y/Real.sqrt K*C 3+3/4*dv)/K) u

end Pipeflow.Contour
