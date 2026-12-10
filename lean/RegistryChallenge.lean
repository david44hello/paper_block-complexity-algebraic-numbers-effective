/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Data.Finite.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic

/-! # Standalone Palomar challenge statements for BlockComplexity (16 unconditional targets) -/

@[expose] public section
noncomputable section

namespace BlockComplexity
universe u
variable {A : Type u}
noncomputable def complexity (w : ℕ → A) (n : ℕ) := Nat.card (Set.range (fun i : ℕ => fun j : Fin n => w (i+j)))

/-- The word following the preperiod agrees with the periodic block up to s+t. -/
def Stammers (w : ℕ → A) (r s t : ℕ) : Prop :=
  0 < s ∧ ∀ k < s+t, w (r+k)=w (r+k%s)
end BlockComplexity

namespace BlockComplexity
open Real Finset
variable {b : ℕ}
def prefixValue (w : ℕ → Fin b) : ℕ → ℕ
  | 0 => 0
  | k+1 => b*prefixValue w k+(w k).val

def periodicWord (w : ℕ → Fin b) (r s k : ℕ) := if k<r then w k else w (r+(k-r)%s)

/-- The full signed numerator before common factors are cancelled. -/
def numerator (a : ℤ) (w : ℕ → Fin b) (r s : ℕ) : ℤ :=
  a*(b^r*(b^s-1):ℕ) + (prefixValue w (r+s):ℤ)-prefixValue w r
def digits (x : ℝ) (b : ℕ) [NeZero b] := Real.digits (Int.fract x) b
end BlockComplexity

namespace BlockComplexity
open Polynomial Finset
def weight (f : ℤ[X]) := ∑ k ∈ range (f.natDegree+1), (f.coeff k).natAbs
end BlockComplexity

namespace BlockComplexity
open Finset Polynomial
theorem complexity_certificate (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2 ≤ f.natDegree) (x : ℝ) (root : f.aeval x=0) (b n : ℕ) [NeZero b] (hb : 1<b) :
    ∃ r s : ℕ, r+s≤complexity (digits x b) n ∧ Stammers (digits x b) r s n ∧
      ∃ p : ℤ, ∃ q : ℕ, 0<q ∧ IsCoprime p (q:ℤ) ∧ q ∣ b^r*(b^s-1) ∧ q<b^(r+s) ∧
        |x-(p:ℝ)/q| ≤ ((b:ℝ)^(r+s+n))⁻¹ ∧
        (q:ℚ)*(∏ l ∈ b.primeFactors,padicNorm l (q:ℚ)) ≤ (b^s-1:ℕ) ∧
        (b:ℝ)^(r+s+n) ≤ f.natDegree*(2*(weight f:ℝ))^f.natDegree*(q:ℝ)^f.natDegree := by
  sorry
end BlockComplexity

namespace BlockComplexity
open Real Finset
variable {b : ℕ}
theorem periodic_approximation (a : ℤ) (w : ℕ → Fin b) (hb : 1<b) {r s t : ℕ}
    (st : Stammers w r s t) :
    let D := b^r*(b^s-1)
    let B := numerator a w r s
    0<D ∧ (B:ℝ)/D = a+Real.ofDigits (periodicWord w r s) ∧
      |(a+Real.ofDigits w)-(B:ℝ)/D| ≤ ((b:ℝ)^(r+s+t))⁻¹ := by
  sorry
end BlockComplexity

namespace BlockComplexity
open Polynomial Finset
theorem rational_separation (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2 ≤ f.natDegree) (x : ℝ) (root : f.aeval x=0) (p : ℤ) (q : ℕ) (hq : 0<q) :
    1 ≤ f.natDegree * (2*(weight f:ℝ))^f.natDegree * (q:ℝ)^f.natDegree * |x-p/q| := by
  sorry
end BlockComplexity

namespace BlockComplexity
open Polynomial
theorem period_hyperplane_exclusion (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2≤f.natDegree) (x : ℝ) (root : f.aeval x=0) (b : ℕ) [NeZero b] (hb : 1<b)
    {r s t : ℕ} (st : Stammers (digits x b) r s t) (a c z : ℤ) {Z : ℝ}
    (nonzero : a≠0 ∨ c≠0 ∨ z≠0) (ha : |(a:ℝ)|≤Z) (hc : |(c:ℝ)|≤Z) (hz : |(z:ℝ)|≤Z)
    (plane : a*(b:ℤ)^(r+s)+c*(b:ℤ)^r+z*numerator ⌊x⌋ (digits x b) r s=0) :
    (b:ℝ)^s ≤ 4*(f.natDegree:ℝ)*(2*(weight f:ℝ))^f.natDegree*Z^(f.natDegree+1) := by
  sorry
end BlockComplexity

namespace BlockComplexity
open NumberField Height Module Finset Ideal
universe u v
variable {K : Type u} [Field K] [NumberField K] {ι : Type v} [Fintype ι]
theorem common_height_box (y : ι → K) (j : ι) (unit : y j=1) :
    ∃ m : ℕ, 0<m ∧ ∃ a : ι → 𝓞 K,
      (∀ i, (a i:K)=(m:K)*y i) ∧ ∀ i (w : InfinitePlace K), w (a i:K) ≤ mulHeight y := by
  sorry
end BlockComplexity

namespace BlockComplexity
open NumberField Height Module Finset
universe u v
variable {K : Type u} [Field K] [NumberField K] {ι : Type v} [Fintype ι]
theorem trace_descent (y : ι → K) (hn : y≠0) :
    ∃ z : ι → ℤ, univ.gcd z=1 ∧ z≠0 ∧
      (∀ i, |(z i:ℝ)| ≤ finrank ℚ K * mulHeight y) ∧
      ∀ x : ι → ℚ, (∑ i, x i • y i)=0 → (∑ i, x i*(z i:ℚ))=0 := by
  sorry
end BlockComplexity

namespace BlockComplexity
universe u
variable {A : Type u} [Finite A]
theorem morse_hedlund (w : ℕ → A) (n : ℕ) (low : complexity w n ≤ n) :
    ∃ r s, 0<s ∧ r+s ≤ complexity w n ∧ ∀ k, w (r+k)=w (r+k%s) := by
  sorry
end BlockComplexity

namespace BlockComplexity
theorem rational_of_low_complexity (x : ℝ) (b n : ℕ) [NeZero b] (hb : 1<b)
    (low : complexity (digits x b) n ≤ n) :
    ∃ r s : ℕ, 0<s ∧ r+s≤complexity (digits x b) n ∧
      x=(numerator ⌊x⌋ (digits x b) r s:ℝ)/(b^r*(b^s-1):ℕ) := by
  sorry
end BlockComplexity

namespace BlockComplexity
theorem irrational_complexity (x : ℝ) (hx : Irrational x) (b n : ℕ) [NeZero b] (hb : 1<b) :
    n+1 ≤ complexity (digits x b) n := by
  sorry
end BlockComplexity

namespace BlockComplexity
namespace CF
open Matrix
def step (a : ℕ+) : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;1,(a:ℕ)]
def wordMatrix (w : List ℕ+) := (w.map step).prod
def value : List ℕ+ → ℝ → ℝ
  | [],t => t
  | a::w,t => ((a:ℝ)+value w t)⁻¹

theorem palindrome_simultaneous (w : List ℕ+) (pal : w.reverse=w) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    let M := wordMatrix w
    let x := value w t
    M 1 0=M 0 1 ∧ |M 0 0*M 1 1-(M 0 1)^2|=1 ∧ 0<M 1 1 ∧
      |(M 1 1:ℝ)*x-M 0 1| ≤ (M 1 1:ℝ)⁻¹ ∧ |(M 1 1:ℝ)*x^2-M 0 0| ≤ 3/(M 1 1:ℝ) := by
  sorry
theorem periodic_quadratic_prefix (w u v : List ℕ+) (hu : u≠[])
    (repeatPrefix : ∃ k rem, v++rem = (List.replicate k u).flatten) {t : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) :
    ∃ β ∈ Set.Icc (0:ℝ) 1, ∃ A B C : ℤ, (A≠0 ∨ B≠0 ∨ C≠0) ∧
      (A:ℝ)*β^2+B*β+C=0 ∧
      (∀ c ∈ ({A,B,C}:Finset ℤ), |c| ≤ 4*wordMatrix w 1 1*wordMatrix (w++u) 1 1) ∧
      |value (w++u++v) t-β| ≤ ((wordMatrix (w++u++v) 1 1:ℝ)^2)⁻¹ := by
  sorry
def gaussTail (x : ℝ) := Int.fract x⁻¹

/-- The positive-natural conversion supplies a total definition outside the regular
continued-fraction domain. In (0,1) the digit is the floor of 1/x. -/
def partialQuotient (x : ℝ) : ℕ+ := Nat.toPNat' ⌊x⁻¹⌋₊

def partialWord (x : ℝ) (n : ℕ) : List ℕ+ :=
  Nat.rec (motive := fun _ => ℝ → List ℕ+) (fun _ => [])
    (fun _ next y => partialQuotient y :: next (gaussTail y)) n x
theorem actual_palindrome (x : ℝ) (irr : Irrational x) (hx : x∈Set.Ioo (0:ℝ) 1) (n : ℕ)
    (pal : (partialWord x n).reverse=partialWord x n) :
    let M := wordMatrix (partialWord x n)
    M 1 0=M 0 1 ∧ |M 0 0*M 1 1-(M 0 1)^2|=1 ∧ 0<M 1 1 ∧
      |(M 1 1:ℝ)*x-M 0 1| ≤ (M 1 1:ℝ)⁻¹ ∧ |(M 1 1:ℝ)*x^2-M 0 0| ≤ 3/(M 1 1:ℝ) := by
  sorry

end CF
end BlockComplexity

namespace BlockComplexity
theorem uniform_complexity_transfer {J : Type*} (p : J → ℕ → ℕ) (K B : ℝ) (hK : 1 ≤ K)
    (threshold : ∀ j (C : ℝ), 1≤C → ∀ n : ℕ, K*C^6*(1+Real.log C)^7+B ≤ Real.log n →
      C*n < p j n) (n : ℕ)
    (cutoff : max (Real.exp 7) (max ((1290240*K)^2) (2*B)) ≤ Real.log n) :
    ∀ j, (2*K)^(-(1/6:ℝ))*(n:ℝ)*(Real.log n)^(1/6:ℝ)/(Real.log (Real.log n))^(7/6:ℝ) < p j n := by
  sorry
end BlockComplexity

namespace BlockComplexity
open Finset
theorem primitive_stammer_point (x : ℝ) (b : ℕ) [NeZero b] (hb : 1<b)
    {r s t : ℕ} (st : Stammers (digits x b) r s t) :
    ∃ q : ℕ, ∃ P : ℤ, 0<q ∧ q ∣ b^r ∧ IsCoprime (q:ℤ) P ∧
      (P:ℝ)/(q*(b^s-1:ℕ)) = (numerator ⌊x⌋ (digits x b) r s:ℝ)/(b^r*(b^s-1):ℕ) ∧
      (let X := ((q*b^s:ℕ):ℝ)
       let Y := (q:ℝ)
       let Z := (P:ℝ)
       X*Y*|x*(X-Y)-Z| *
          ((∏ l ∈ b.primeFactors, padicNorm l ((q*b^s:ℕ):ℚ)*padicNorm l (q:ℚ)*padicNorm l (P:ℚ):ℚ):ℝ)
          ≤ ((b:ℝ)^t)⁻¹) := by
  sorry
end BlockComplexity

namespace BlockComplexity
open Polynomial Finset
theorem polynomial_separation (f g : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (hg : g≠0) (deg : g.natDegree < f.natDegree) (z : ℂ) (root : f.aeval z=0) :
    1 ≤ (weight f:ℝ)^g.natDegree * (weight g:ℝ)^(f.natDegree-1) * ‖g.aeval z‖ := by
  sorry
end BlockComplexity

namespace BlockComplexity
namespace CF
open Polynomial Finset
theorem algebraic_stammer_denominator (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 3≤f.natDegree) (x : ℝ) (root : f.aeval x=0) (xi : Irrational x)
    (hx : x∈Set.Ioo (0:ℝ) 1) (w u v : List ℕ+) (hu : u≠[])
    (repeatPrefix : ∃ k rem, v++rem=(List.replicate k u).flatten)
    (prefix_eq : partialWord x (w++u++v).length=w++u++v) :
    (wordMatrix (w++u++v) 1 1:ℝ)^2 ≤ (weight f:ℝ)^2 *
      (12*(wordMatrix w 1 1:ℝ)*wordMatrix (w++u) 1 1)^f.natDegree := by
  sorry

end CF
end BlockComplexity
