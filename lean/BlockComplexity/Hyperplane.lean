/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import BlockComplexity.Certificates
import Mathlib.Tactic
/-! # Long periods exclude bounded rational hyperplanes unconditionally -/
@[expose] public section
noncomputable section
namespace BlockComplexity
open Polynomial

private theorem signed_separation (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2≤f.natDegree) (x : ℝ) (root : f.aeval x=0) (a z : ℤ) (nz : z≠0) :
    1 ≤ f.natDegree*(2*(weight f:ℝ))^f.natDegree*|(z:ℝ)|^f.natDegree*|x+(a:ℝ)/z| := by
  have h := Int.natAbs_pos.mpr nz
  have cast : (z.natAbs:ℝ) = |(z:ℝ)| := by simp
  rcases lt_or_gt_of_ne nz with neg | pos
  · have sn : (z:ℝ)<0 := by exact_mod_cast neg
    simpa only [cast,abs_of_neg sn,div_neg,sub_neg_eq_add] using rational_separation f irr deg x root a z.natAbs h
  · have sp : 0<(z:ℝ) := by exact_mod_cast pos
    simpa only [cast,abs_of_pos sp,Int.cast_neg,neg_div,sub_neg_eq_add] using rational_separation f irr deg x root (-a) z.natAbs h

/-- Every nonzero integral hyperplane through the paper's three-coordinate
point forces the period power to be small in terms of the coefficient bound.
The displayed constant is four. -/
theorem period_hyperplane_exclusion (f : ℤ[X]) (irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (deg : 2≤f.natDegree) (x : ℝ) (root : f.aeval x=0) (b : ℕ) [NeZero b] (hb : 1<b)
    {r s t : ℕ} (st : Stammers (digits x b) r s t) (a c z : ℤ) {Z : ℝ}
    (nonzero : a≠0 ∨ c≠0 ∨ z≠0) (ha : |(a:ℝ)|≤Z) (hc : |(c:ℝ)|≤Z) (hz : |(z:ℝ)|≤Z)
    (plane : a*(b:ℤ)^(r+s)+c*(b:ℤ)^r+z*numerator ⌊x⌋ (digits x b) r s=0) :
    (b:ℝ)^s ≤ 4*(f.natDegree:ℝ)*(2*(weight f:ℝ))^f.natDegree*Z^(f.natDegree+1) := by
  let B := numerator ⌊x⌋ (digits x b) r s
  let T := (b:ℝ)^s
  let R := (b:ℝ)^r
  let β := (B:ℝ)/(R*(T-1))
  let A := (f.natDegree:ℝ)*(2*(weight f:ℝ))^f.natDegree
  have br : 1<(b:ℝ) := by exact_mod_cast hb
  have tr : 1<T := one_lt_pow₀ br st.1.ne'
  have rr : 0<R := by dsimp [R]; positivity
  have eq : (a:ℝ)*(R*T)+c*R+z*B=0 := by dsimp [R,T,B]; rw [← pow_add]; exact_mod_cast plane
  have hZ : 1≤Z := by
    rcases nonzero with na | nc | nz
    · exact (show (1:ℝ)≤|(a:ℝ)| by exact_mod_cast Int.one_le_abs na).trans ha
    · exact (show (1:ℝ)≤|(c:ℝ)| by exact_mod_cast Int.one_le_abs nc).trans hc
    · exact (show (1:ℝ)≤|(z:ℝ)| by exact_mod_cast Int.one_le_abs nz).trans hz
  have fpos : f≠0 := by intro e; simp [e] at deg
  have wa : (1:ℝ)≤weight f := by exact_mod_cast (root_bound fpos root).1
  have hA : 1≤A := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1≤f.natDegree)) (one_le_pow₀ (by linarith))
  have prod : 1≤A*Z^f.natDegree := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hZ)
  have rhs : 4*A*Z^f.natDegree*Z = 4*(f.natDegree:ℝ)*(2*(weight f:ℝ))^f.natDegree*Z^(f.natDegree+1) := by dsimp [A]; ring
  rw [← rhs]
  by_cases zz : z=0
  · rw [zz,Int.cast_zero,zero_mul,add_zero] at eq
    have e : (a:ℝ)*T = -c := by apply mul_right_cancel₀ rr.ne'; linear_combination eq
    have an : a≠0 := by
      intro az
      rw [az,Int.cast_zero,zero_mul] at e
      have cz : c=0 := by exact_mod_cast (neg_eq_zero.mp e.symm)
      simp [az,cz,zz] at nonzero
    have pos : (1:ℝ)≤|(a:ℝ)| := by exact_mod_cast Int.one_le_abs an
    have same := congrArg abs e
    rw [abs_mul,abs_neg,abs_of_pos (lt_trans zero_lt_one tr)] at same
    have le := (le_mul_of_one_le_left (by linarith : 0≤T) pos).trans (same.trans_le hc)
    change T ≤ _
    nlinarith [mul_le_mul_of_nonneg_right prod (by linarith : 0≤Z)]
  · have zp : (z:ℝ)≠0 := by exact_mod_cast zz
    have z1 : (1:ℝ)≤|(z:ℝ)| := by exact_mod_cast Int.one_le_abs zz
    have identity : (T-1)*(β+a/z) = -((a+c:ℤ):ℝ)/z := by
      dsimp [β]; push_cast; field_simp [rr.ne',zp,sub_ne_zero.mpr tr.ne']; linear_combination eq
    have err : |x-β| ≤ ((b:ℝ)^(r+s+t))⁻¹ := by
      have h := (periodic_approximation ⌊x⌋ (digits x b) hb st).2.2
      simpa [β,R,T,B,Nat.cast_sub (Nat.one_lt_pow st.1.ne' hb).le,real_from_digits x b hb] using h
    have tl : T ≤ (b:ℝ)^(r+s+t) := pow_le_pow_right₀ br.le (by omega)
    have scaled : (T-1)*|x-β| ≤ 1 := calc
      _ ≤ (b:ℝ)^(r+s+t)*((b:ℝ)^(r+s+t))⁻¹ := mul_le_mul (by linarith) err (abs_nonneg _) (by positivity)
      _ = _ := mul_inv_cancel₀ (by positivity)
    have shift : (T-1)*|β+a/z| ≤ 2*Z := by
      have h := congrArg abs identity
      rw [abs_mul,abs_of_pos (by linarith : 0<T-1),abs_div,abs_neg,Int.cast_add] at h
      rw [h]; exact (div_le_self (abs_nonneg _) z1).trans ((abs_add_le ..).trans (by linarith))
    have delta : (T-1)*|x+a/z| ≤ 1+2*Z := by
      have ab : |x+a/z| ≤ |x-β|+|β+a/z| := by simpa only [show x-β+(β+(a:ℝ)/z)=x+a/z by ring] using abs_add_le (x-β) (β+a/z)
      nlinarith [mul_le_mul_of_nonneg_left ab (by linarith : 0≤T-1)]
    have lower : 1 ≤ A*Z^f.natDegree*|x+a/z| :=
      (signed_separation f irr deg x root a z zz).trans (by dsimp [A]; gcongr)
    change T ≤ _
    nlinarith [mul_le_mul_of_nonneg_left delta (show 0 ≤ A*Z^f.natDegree by positivity),
      mul_le_mul_of_nonneg_left lower (show 0≤T-1 by linarith),
      mul_le_mul_of_nonneg_left hZ (show 0≤A*Z^f.natDegree by positivity)]
end BlockComplexity
