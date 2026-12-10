/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.Cylinders
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
/-! # The actual regular continued-fraction digits of an irrational in (0,1) -/
@[expose] public section
noncomputable section
namespace BlockComplexity.CF

def gaussTail (x : ℝ) := Int.fract x⁻¹

/-- The positive-natural conversion supplies a total definition outside the regular
continued-fraction domain. In (0,1) the digit is the floor of 1/x. -/
def partialQuotient (x : ℝ) : ℕ+ := Nat.toPNat' ⌊x⁻¹⌋₊

def partialWord (x : ℝ) (n : ℕ) : List ℕ+ :=
  Nat.rec (motive := fun _ => ℝ → List ℕ+) (fun _ => [])
    (fun _ next y => partialQuotient y :: next (gaussTail y)) n x

theorem gauss_cylinder (x : ℝ) (irr : Irrational x) (hx : x∈Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, Irrational t ∧ value (partialWord x n) t=x := by
  induction n generalizing x with
  | zero => exact ⟨x,hx,irr,rfl⟩
  | succ n ih =>
    have hi : Irrational (gaussTail x) := irr.inv.sub_intCast _
    have ti : gaussTail x∈Set.Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne (Int.fract_nonneg _) hi.ne_zero.symm,Int.fract_lt_one _⟩
    obtain ⟨t,ht,hI,he⟩ := ih _ hi ti
    refine ⟨t,ht,hI,?_⟩
    change ((partialQuotient x:ℝ)+value (partialWord (gaussTail x) n) t)⁻¹=x
    rw [he]
    have inv1 : 1≤x⁻¹ := one_le_inv₀ hx.1 |>.mpr hx.2.le
    have pos : 1≤⌊x⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast inv1)
    have e : (partialQuotient x:ℝ)=(⌊x⁻¹⌋:ℤ) := by
      change (((Nat.toPNat' ⌊x⁻¹⌋₊ : ℕ)):ℝ)=_
      rw [PNat.toPNat'_coe pos,← Int.natCast_floor_eq_floor (by positivity : 0≤x⁻¹)]
      norm_cast
    rw [e,gaussTail,Int.floor_add_fract,inv_inv]

/-- Palindromic prefixes extracted by the floor algorithm yield the
simultaneous approximations to x and x² used by the paper. -/
theorem actual_palindrome (x : ℝ) (irr : Irrational x) (hx : x∈Set.Ioo (0:ℝ) 1) (n : ℕ)
    (pal : (partialWord x n).reverse=partialWord x n) :
    let M := wordMatrix (partialWord x n)
    M 1 0=M 0 1 ∧ |M 0 0*M 1 1-(M 0 1)^2|=1 ∧ 0<M 1 1 ∧
      |(M 1 1:ℝ)*x-M 0 1| ≤ (M 1 1:ℝ)⁻¹ ∧ |(M 1 1:ℝ)*x^2-M 0 0| ≤ 3/(M 1 1:ℝ) := by
  obtain ⟨t,ht,_,e⟩ := gauss_cylinder x irr hx n
  simpa only [e] using palindrome_simultaneous _ pal ⟨ht.1.le,ht.2.le⟩
end BlockComplexity.CF
