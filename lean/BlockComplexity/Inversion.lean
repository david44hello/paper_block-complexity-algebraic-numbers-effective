/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
Explicit logarithmic threshold inversion.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic
@[expose] public section
namespace BlockComplexity

lemma real_log_rpow_ineq {K Y c C : ℝ}
    (hK : K > 0)
    (hY : Y ≥ Real.exp 7)
    (hc : c = (2 * K) ^ (-(1 / 6 : ℝ)))
    (hc1 : c ≤ 1)
    (hC : C = c * Y ^ (1 / 6 : ℝ) / (Real.log Y) ^ (7 / 6 : ℝ))
    (hC1 : C ≥ 1) :
    K * C ^ 6 * (1 + Real.log C) ^ 7 ≤ Y / 2 := by
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 7) hY
  have hlogY_ge : 7 ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos 7) hY
    rwa [Real.log_exp] at h
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hlogY_ge1 : 1 ≤ Real.log Y := by linarith
  have hlogY_rpow_ge1 : 1 ≤ (Real.log Y) ^ (7 / 6 : ℝ) :=
    Real.one_le_rpow hlogY_ge1 (by norm_num)
  have hY_rpow_pos : 0 < Y ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hY_pos (1 / 6 : ℝ)
  have h2K_pos : 0 < 2 * K := by linarith
  have hc_pos : 0 < c := by
    rw [hc]
    exact Real.rpow_pos_of_pos h2K_pos (-(1 / 6 : ℝ))
  have hC_pos : 0 < C := by linarith
  have hC_le : C ≤ Y ^ (1 / 6 : ℝ) := by
    rw [hC]
    calc c * Y ^ (1 / 6 : ℝ) / (Real.log Y) ^ (7 / 6 : ℝ)
        ≤ c * Y ^ (1 / 6 : ℝ) :=
          div_le_self (mul_nonneg hc_pos.le hY_rpow_pos.le) hlogY_rpow_ge1
      _ ≤ 1 * Y ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right hc1 hY_rpow_pos.le
      _ = Y ^ (1 / 6 : ℝ) := one_mul _
  have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC1
  have h1logC_nonneg : 0 ≤ 1 + Real.log C := by linarith
  have hlogC_le : Real.log C ≤ (1 / 6 : ℝ) * Real.log Y := by
    calc Real.log C
        ≤ Real.log (Y ^ (1 / 6 : ℝ)) := Real.log_le_log hC_pos hC_le
      _ = (1 / 6 : ℝ) * Real.log Y := Real.log_rpow hY_pos (1 / 6 : ℝ)
  have h1logC_le : 1 + Real.log C ≤ Real.log Y := by linarith
  have hpow7 : (1 + Real.log C) ^ 7 ≤ (Real.log Y) ^ 7 :=
    pow_le_pow_left₀ h1logC_nonneg h1logC_le 7
  have hc6 : c ^ 6 = (2 * K)⁻¹ := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul h2K_pos.le]
    have h_exp : -(1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = -1 := by norm_num
    rw [h_exp, Real.rpow_neg_one]
  have hY6 : (Y ^ (1 / 6 : ℝ)) ^ 6 = Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]
    have h_exp : (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 := by norm_num
    rw [h_exp, Real.rpow_one]
  have hlogY6 : ((Real.log Y) ^ (7 / 6 : ℝ)) ^ 6 = (Real.log Y) ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogY_pos.le]
    have h_exp : (7 / 6 : ℝ) * ((6 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
    rw [h_exp, Real.rpow_natCast]
  have h_eq : K * C ^ 6 * (Real.log Y) ^ 7 = Y / 2 := by
    rw [hC, div_pow, mul_pow, hc6, hY6, hlogY6]
    have hlogY7_ne : (Real.log Y) ^ 7 ≠ 0 := pow_ne_zero 7 hlogY_pos.ne'
    have hK_ne : K ≠ 0 := hK.ne'
    rw [mul_assoc, div_mul_cancel₀ _ hlogY7_ne, mul_inv_rev, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hK_ne, one_mul, mul_comm, ← div_eq_mul_inv]
  calc K * C ^ 6 * (1 + Real.log C) ^ 7
      ≤ K * C ^ 6 * (Real.log Y) ^ 7 :=
        mul_le_mul_of_nonneg_left hpow7 (mul_nonneg hK.le (pow_nonneg hC_pos.le 6))
    _ = Y / 2 := h_eq

/-- An explicit sufficient cutoff for the hypothesis (1 ≤ C) of the inversion lemma. -/
lemma uniform_complexity_one_le {K Y c C : ℝ}
    (hK : 0 < K) (hY : Real.exp 7 ≤ Y) (hcut : (1290240 * K) ^ 2 ≤ Y)
    (hc : c = (2 * K) ^ (-(1 / 6 : ℝ)))
    (hC : C = c * Y ^ (1 / 6 : ℝ) / (Real.log Y) ^ (7 / 6 : ℝ)) :
    1 ≤ C := by
  have hYpos := lt_of_lt_of_le (Real.exp_pos 7) hY
  have hlog : 7 ≤ Real.log Y := by
    simpa using Real.log_le_log (Real.exp_pos 7) hY
  have hlogpos : 0 < Real.log Y := by linarith
  let E := Real.exp (Real.log Y / 2)
  have hEpos : 0 < E := Real.exp_pos _
  have hE2 : E ^ 2 = Y := by
    dsimp [E]
    rw [pow_two, ← Real.exp_add, add_halves, Real.exp_log hYpos]
  have hlarge : 1290240 * K ≤ E :=
    (sq_le_sq₀ (by positivity) hEpos.le).mp (hcut.trans_eq hE2.symm)
  -- The seventh Taylor term of the exponential bounds the seventh power of log Y.
  have ht := Real.pow_div_factorial_le_exp (x := Real.log Y / 2) (by positivity) 7
  norm_num [Nat.factorial] at ht
  have ht' : Real.log Y ^ 7 ≤ 645120 * E := by
    dsimp [E]
    linarith only [ht]
  have hbase : (2 * K) * (Real.log Y) ^ 7 ≤ Y := calc
    (2 * K) * (Real.log Y) ^ 7 ≤ (2 * K) * (645120 * E) :=
      mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = (1290240 * K) * E := by ring
    _ ≤ E * E := mul_le_mul_of_nonneg_right hlarge hEpos.le
    _ = Y := by simpa only [pow_two] using hE2
  have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ (2 * K) * (Real.log Y) ^ 7)
    hbase (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hlogpos.le 7] at hroot
  norm_num at hroot
  have hK2 : 0 < 2 * K := by positivity
  have hKroot := Real.rpow_pos_of_pos hK2 (1 / 6 : ℝ)
  rw [hC, hc, Real.rpow_neg hK2.le]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _)).2
  rw [one_mul]
  calc
    (Real.log Y) ^ (7 / 6 : ℝ)
        = ((2 * K) ^ (1 / 6 : ℝ))⁻¹ *
            ((2 * K) ^ (1 / 6 : ℝ) * (Real.log Y) ^ (7 / 6 : ℝ)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hKroot.ne', one_mul]
    _ ≤ ((2 * K) ^ (1 / 6 : ℝ))⁻¹ * Y ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left hroot (inv_nonneg.mpr hKroot.le)

/-- Convert the sixth-power times logarithm threshold into a bound valid
at every sufficiently large n, with a common cutoff for an entire family. -/
theorem uniform_complexity_transfer {J : Type*} (p : J → ℕ → ℕ) (K B : ℝ) (hK : 1 ≤ K)
    (threshold : ∀ j (C : ℝ), 1≤C → ∀ n : ℕ, K*C^6*(1+Real.log C)^7+B ≤ Real.log n →
      C*n < p j n) (n : ℕ)
    (cutoff : max (Real.exp 7) (max ((1290240*K)^2) (2*B)) ≤ Real.log n) :
    ∀ j, (2*K)^(-(1/6:ℝ))*(n:ℝ)*(Real.log n)^(1/6:ℝ)/(Real.log (Real.log n))^(7/6:ℝ) < p j n := by
  let Y := Real.log n
  let c := (2*K)^(-(1/6:ℝ))
  let C := c*Y^(1/6:ℝ)/(Real.log Y)^(7/6:ℝ)
  have ky : 0<K := by linarith
  have hy : Real.exp 7 ≤ Y := (le_max_left ..).trans cutoff
  have second : max ((1290240*K)^2) (2*B) ≤ Y := (le_max_right ..).trans cutoff
  have one : 1 ≤ C := uniform_complexity_one_le ky hy ((le_max_left ..).trans second) rfl rfl
  have small : c≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have inv := real_log_rpow_ineq ky hy (c := c) (C := C) rfl small rfl one
  have big : 2*B≤Y := (le_max_right ..).trans second
  intro j
  have h := threshold j C one n (by change _ ≤ Y; linarith)
  change c*n*Y^(1/6:ℝ)/(Real.log Y)^(7/6:ℝ) < _
  convert h using 1 <;> dsimp [C] <;> ring

end BlockComplexity
