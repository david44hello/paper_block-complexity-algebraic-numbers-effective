/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.Hedlund
public import BlockComplexity.Radix
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace BlockComplexity

/-- If p(n) is at most n, the real is rational, with a denominator dividing a
periodic denominator of total preperiod and period at most p(n). -/
theorem rational_of_low_complexity (x : ℝ) (b n : ℕ) [NeZero b] (hb : 1<b)
    (low : complexity (digits x b) n ≤ n) :
    ∃ r s : ℕ, 0<s ∧ r+s≤complexity (digits x b) n ∧
      x=(numerator ⌊x⌋ (digits x b) r s:ℝ)/(b^r*(b^s-1):ℕ) := by
  let w := digits x b
  obtain ⟨r,s,hs,le,period⟩ := morse_hedlund w n low
  have same : periodicWord w r s = w := by
    funext i
    by_cases h : i<r
    · simp [periodicWord,h]
    · simpa only [periodicWord,if_neg h,Nat.add_sub_of_le (le_of_not_gt h)] using (period (i-r)).symm
  obtain ⟨_,value,_⟩ := periodic_approximation ⌊x⌋ w hb (t := 0) ⟨hs,fun k _ => period k⟩
  refine ⟨r,s,hs,le,?_⟩
  simpa only [same,w,real_from_digits x b hb] using value.symm

theorem irrational_complexity (x : ℝ) (hx : Irrational x) (b n : ℕ) [NeZero b] (hb : 1<b) :
    n+1 ≤ complexity (digits x b) n := by
  by_contra! h
  obtain ⟨r,s,_,_,e⟩ := rational_of_low_complexity x b n hb (by omega)
  apply hx
  refine ⟨(numerator ⌊x⌋ (digits x b) r s:ℚ)/(b^r*(b^s-1):ℕ),?_⟩
  simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using e.symm

end BlockComplexity
