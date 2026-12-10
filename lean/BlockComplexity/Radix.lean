/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import BlockComplexity.Words
public import Mathlib.Analysis.Real.OfDigits
import Mathlib.Tactic

/-! # The periodic rational determined by a stammering radix prefix -/

@[expose] public section
noncomputable section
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

private theorem prefix_eq {w v : ℕ → Fin b} {k : ℕ} (h : ∀ j<k, w j=v j) :
    prefixValue w k=prefixValue v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prefixValue,ih (fun j hj => h j (by omega)),h k (by omega)]

theorem integral_part_tail (w : ℕ → Fin b) (hb : 1<b) (k : ℕ) :
    (b:ℝ)^k * Real.ofDigits w = prefixValue w k + Real.ofDigits (fun i => w (i+k)) := by
  have pos : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
  have one (v : ℕ → Fin b) : (b:ℝ)*Real.ofDigits v = (v 0).val+Real.ofDigits (fun i => v (i+1)) := by
    have e := Real.ofDigits_eq_sum_add_ofDigits v 1
    simp only [sum_range_one,Real.ofDigitsTerm,zero_add,pow_one] at e
    rw [e]; field_simp
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih,mul_add,one]
    simp [prefixValue,add_assoc,add_comm,add_left_comm]

/-- The exact denominator and the sharp distance from a stammering prefix
to its periodic continuation, including a period consisting of maximal digits. -/
theorem periodic_approximation (a : ℤ) (w : ℕ → Fin b) (hb : 1<b) {r s t : ℕ}
    (st : Stammers w r s t) :
    let D := b^r*(b^s-1)
    let B := numerator a w r s
    0<D ∧ (B:ℝ)/D = a+Real.ofDigits (periodicWord w r s) ∧
      |(a+Real.ofDigits w)-(B:ℝ)/D| ≤ ((b:ℝ)^(r+s+t))⁻¹ := by
  classical
  let v := periodicWord w r s
  let D := b^r*(b^s-1)
  have hpow : 1 < b^s := Nat.one_lt_pow st.1.ne' hb
  have dpos : 0<D := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have agree (k) (hk : k<r+s+t) : w k=v k := by
    by_cases kr : k<r
    · simp [v,periodicWord,kr]
    · have e := st.2 (k-r) (by omega)
      simpa only [v,periodicWord,if_neg kr,Nat.add_sub_of_le (le_of_not_gt kr)] using e
  have shift : (fun i => v (i+(r+s)))=(fun i => v (i+r)) := by
    funext i; dsimp [v,periodicWord]
    rw [if_neg (by omega),if_neg (by omega),show i+(r+s)-r=i+s by omega,
      Nat.add_mod_right,Nat.add_sub_cancel]
  have e := integral_part_tail v hb (r+s)
  rw [shift,← prefix_eq (fun j (hj : j<r+s) => agree j (by omega))] at e
  have e' := integral_part_tail v hb r
  rw [← prefix_eq (fun j (hj : j<r) => agree j (by omega))] at e'
  have realD : (D:ℝ)=(b:ℝ)^r*((b:ℝ)^s-1) := by
    simp [D,Nat.cast_sub hpow.le]
  have beta : (numerator a w r s:ℝ)/D=a+Real.ofDigits v := by
    apply (div_eq_iff (by exact_mod_cast dpos.ne' : (D:ℝ)≠0)).mpr
    unfold numerator
    push_cast [Nat.cast_sub hpow.le]
    rw [realD,pow_add] at *
    linear_combination e'-e
  refine ⟨dpos,beta,?_⟩
  rw [beta,add_sub_add_left_eq_sub]
  exact Real.abs_ofDigits_sub_ofDigits_le agree

/-- Canonical fractional digits of an arbitrary real, with no sign restriction. -/
def digits (x : ℝ) (b : ℕ) [NeZero b] := Real.digits (Int.fract x) b

theorem real_from_digits (x : ℝ) (b : ℕ) [NeZero b] (hb : 1<b) :
    (⌊x⌋:ℝ)+Real.ofDigits (digits x b)=x := by
  rw [digits,Real.ofDigits_digits hb ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,Int.floor_add_fract]

/-- Low complexity of the actual digits yields an approximation with an
explicit integer numerator and a preperiod-period sum at most p(n). -/
theorem low_complexity_approximation (x : ℝ) (b n : ℕ) [NeZero b] (hb : 1<b) :
    ∃ r s : ℕ, r+s ≤ complexity (digits x b) n ∧ Stammers (digits x b) r s n ∧
      |x-(numerator ⌊x⌋ (digits x b) r s:ℝ)/(b^r*(b^s-1):ℕ)| ≤ ((b:ℝ)^(r+s+n))⁻¹ := by
  obtain ⟨r,s,le,st⟩ := complexity_stammer (digits x b) n
  exact ⟨r,s,le,st, by simpa only [real_from_digits x b hb] using (periodic_approximation ⌊x⌋ _ hb st).2.2⟩

end BlockComplexity
